import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s23117 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95666438012974) (lf 90117) (lf 90117)) (node (lf 15637881001) (lf 8043618184630142189620) (lf 15637881001) (lf 15637881001)) (node (lf 51132458639373) (lf 9150621011627589025888) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718415) (lf 7010555469509138186272) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624270987) (lf 139646433132549) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 1144014369366638646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632900) (lf 6493947545257412608012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523849849) (lf 8560118009296671146032) (lf 8523849849) (lf 8523849849))) (node (node (lf 2214797335) (lf 7895990184446622285868) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550600218) (lf 981896874993287244) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123160135155916) (lf 792711606051405838) (lf 123160135155916) (lf 123160135155916)) (lf 3522863)) (node (node (lf 12819030159) (lf 8486322024702932336686) (lf 12819030159) (lf 12819030159)) (node (lf 499745) (lf 1144031961552699476) (lf 499745) (lf 499745)) (node (lf 62129454243913) (lf 990873288190951444) (lf 62129454243913) (lf 62129454243913)) (lf 3309929))) (node (node (node (lf 1335443) (lf 1144013270325116980) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 1144013269855010868) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 1117019159479058534) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 7674692299359418548256) (lf 679987) (lf 679987))) (node (node (lf 13892706443) (lf 1144034160575987717) (lf 13892706443) (lf 13892706443)) (node (lf 97318457409680) (lf 1116992771199991862) (lf 97318457409680) (lf 97318457409680)) (node (lf 1777753) (lf 8560009903114404757516) (lf 1777753) (lf 1777753)) (node (lf 991345) (lf 8117504237917893689392) (lf 991345) (lf 991345))) (node (node (lf 12416458905) (lf 8264979109117012951084) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504365) (lf 1026932872743518284) (lf 33539064504365) (lf 33539064504365)) (node (lf 12913288357932668993614) (lf 6936669407425293664276) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3440955)) (node (node (lf 11476983971) (lf 927837186387722286) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1135033558256894036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1007725) (lf 7969849206241004863510) (lf 1007725) (lf 1007725)) (lf 3252619))) (node (node (node (lf 581639) (lf 102262098051077) (lf 581639) (lf 581639)) (node (lf 130304812916909) (lf 1026919678603984948) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967695) (lf 828747000475746330) (lf 131405666967695) (lf 131405666967695)) (node (lf 2089191) (lf 8117540257918819696672) (lf 2089191) (lf 2089191))) (node (node (lf 11879456911) (lf 125351842578439) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447589) (lf 1116994970223018042) (lf 103916265447589) (lf 103916265447589)) (node (lf 1117012018962432152) (lf 7010609501709550452748) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3326217) (lf 972878680890736696) (lf 3326217) (lf 3326217))) (node (node (lf 2214813709) (lf 1144008871808499756) (lf 2214813709) (lf 2214813709)) (node (lf 103916332548268) (lf 1117005965339295822) (lf 103916332548268) (lf 103916332548268)) (node (lf 123709890896033) (lf 8560009907512451268628) (lf 123709890896033) (lf 123709890896033)) (lf 3490127)) (node (node (lf 1368103) (lf 9298122879135705120814) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 9298167937122211463254) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 6789194537325686030362) (lf 1663147) (lf 1663147)) (lf 3506559))) (node (node (node (lf 1646725) (lf 1144026464464650316) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169870) (lf 9297996782744185028662) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418129) (lf 639588119208902668) (lf 62127843418129) (lf 62127843418129)) (node (lf 1024123) (lf 8117396146029278461990) (lf 1024123) (lf 1024123))) (node (node (lf 5704458261) (lf 138547391594608) (lf 5704458261) (lf 5704458261)) (node (lf 855785096552431766) (lf 1035930176393625658) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6510321755) (lf 936825694615896076) (lf 6510321755) (lf 6510321755)) (node (lf 3227941) (lf 8560280156475442823248) (lf 3227941) (lf 3227941))) (node (node (lf 6241296397) (lf 9150611975841031946284) (lf 6241296397) (lf 6241296397)) (node (lf 12819325111) (lf 1026933972255146062) (lf 12819325111) (lf 12819325111)) (node (lf 130307766132933) (lf 828743701605318676) (lf 130307766132933) (lf 130307766132933)) (lf 3440987)) (node (node (lf 7046766631) (lf 1135002771931398190) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 1026940569324912730) (lf 5302231115) (lf 5302231115)) (node (lf 16980484301) (lf 8560226083593100328986) (lf 16980484301) (lf 16980484301)) (lf 1035922479140667397)))) (node (node (node (node (lf 286731) (lf 1144009971790233646) (lf 286731) (lf 286731)) (node (lf 3959791659) (lf 9371783757939645825076) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939107644646129676) (lf 1144037459111051360) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856716849) (lf 8117360113933724549152) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5167751181) (lf 117656804786262) (lf 5167751181) (lf 5167751181)) (node (lf 8781505959233624260750) (lf 9298122883533751631926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400518164) (lf 7674539165976971395084) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523817073) (lf 846773493277622320) (lf 8523817073) (lf 8523817073))) (node (node (lf 3825410069) (lf 9150368781461153497132) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559963) (lf 1144026463994544204) (lf 105016045559963) (lf 105016045559963)) (node (lf 138553499295948) (lf 7674674275065304383502) (lf 138553499295948) (lf 138553499295948)) (lf 3424565)) (node (node (lf 104464343318670) (lf 9371765740242601426990) (lf 104464343318670) (lf 104464343318670)) (node (lf 401441) (lf 119854284357716) (lf 401441) (lf 401441)) (node (lf 62129454227497) (lf 7969714098252183502870) (lf 62129454227497) (lf 62129454227497)) (lf 3506539))) (node (node (node (lf 106501) (lf 981884780365135877) (lf 106501) (lf 106501)) (node (lf 24741897609229) (lf 9150548929844295155764) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 9372063008604333998182) (lf 1695823) (lf 1695823)) (node (lf 8121131093) (lf 7674701306558673305632) (lf 8121131093) (lf 8121131093))) (node (node (lf 1140973581) (lf 1035951066443415557) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 9372062982216054931510) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 7010555458514021908492) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293443) (lf 972874282844225584) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 8043699245025388494892) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 9371981929517390020684) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018385) (lf 7969687075554907602964) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 927837188266770478) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 139646433362004) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 936831192174034966) (lf 909387) (lf 909387)) (lf 3219847))) (node (node (node (lf 1630343) (lf 1144016568860000314) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 1116991671688364084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 936862535504150670) (lf 990888681689284656) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1892535) (lf 8560280130087163756576) (lf 1892535) (lf 1892535))) (node (node (lf 14026940557) (lf 1144039658604183652) (lf 14026940557) (lf 14026940557)) (node (lf 846777897163456660) (lf 963872582355566650) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 52233044189211) (lf 8117414146134136815628) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162391) (lf 7969849227131725791292) (lf 3162391) (lf 3162391))) (node (node (lf 4093861909) (lf 9150548925446248644652) (lf 4093861909) (lf 4093861909)) (node (lf 1564735) (lf 963883577471844430) (lf 1564735) (lf 1564735)) (node (lf 123709823778976) (lf 6936768486617095995412) (lf 123709823778976) (lf 123709823778976)) (lf 3424597)) (node (node (lf 96218610196643) (lf 9150566940944269787182) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047159881) (lf 1035945569556414550) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 7674638252865355120666) (lf 8389533805) (lf 8389533805)) (lf 810742494416699397))) (node (node (node (lf 1384601) (lf 1035941173053407310) (lf 1384601) (lf 1384601)) (node (lf 97318524510351) (lf 918834387058524214) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085573265) (lf 6789068428839538032652) (lf 123709085573265) (lf 123709085573265)) (node (lf 2072701) (lf 7969849215037097885734) (lf 2072701) (lf 2072701))) (node (node (lf 810731505810817156) (lf 139647037456496) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8120639541) (lf 1135009369001164858) (lf 8120639541) (lf 8120639541)) (node (lf 6241869901) (lf 8560280119092047478796) (lf 6241869901) (lf 6241869901)) (lf 3260711)) (node (node (lf 10478164998020239933452) (lf 1116987273641852972) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 12819292335) (lf 1117005965339525198) (lf 12819292335) (lf 12819292335)) (node (lf 129757741613220) (lf 846758100114833428) (lf 129757741613220) (lf 129757741613220)) (lf 3277151)) (node (node (lf 3825606697) (lf 9372080992216517935150) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 9298194960918998990938) (lf 13893214411) (lf 13893214411)) (node (lf 7584211047) (lf 6493992592248802672672) (lf 7584211047) (lf 7584211047)) (lf 94567060602924)))) (node (node (node (node (lf 1204357) (lf 98961684070405) (lf 1204357) (lf 1204357)) (node (lf 3959775267) (lf 9371864822732938641460) (lf 3959775267) (lf 3959775267)) (node (lf 121510062301381) (lf 9150621013826612281444) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 7010591498306157215776) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 918828891648401540) (lf 1035947767908483077) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7583703087) (lf 9150566945342316298294) (lf 7583703087) (lf 7583703087)) (node (lf 48934106488855) (lf 6493974566855176880140) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040481) (lf 7969849220534656024624) (lf 1040481) (lf 1040481))) (node (node (lf 5973155865) (lf 810742498443296812) (lf 5973155865) (lf 5973155865)) (node (lf 855787295844155546) (lf 9371909871923351961676) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690001999) (lf 936826794127523854) (lf 53332690001999) (lf 53332690001999)) (lf 3359031)) (node (node (lf 270361) (lf 837765195719196718) (lf 270361) (lf 270361)) (node (lf 13624713411) (lf 123152819290196) (lf 13624713411) (lf 13624713411)) (node (lf 136904835899561) (lf 747680007824130070) (lf 136904835899561) (lf 136904835899561)) (lf 3441009))) (node (node (node (lf 1155205) (lf 100064484524086) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 981883682330198068) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 43435743043599) (lf 1144052852273938544) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389566517) (lf 8560145022098342395936) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214731789) (lf 1135030260460388448) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 9150503897146556252218) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709622509769) (lf 792710506539778060) (lf 123709622509769) (lf 123709622509769)) (node (lf 3514795) (lf 7231970454783723536440) (lf 3514795) (lf 3514795))) (node (node (lf 10404369013426299748362) (lf 927836086876094508) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 4094074925) (lf 9298276018015710412876) (lf 4094074925) (lf 4094074925)) (node (lf 6510338081) (lf 6493974571253223391252) (lf 6510338081) (lf 6510338081)) (lf 3342661)) (node (node (lf 99517413531813) (lf 963865983540953134) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 8265123247394833252438) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007659) (lf 6493974574551758274586) (lf 1007659) (lf 1007659)) (lf 3473789))) (node (node (node (lf 79791760605869320014184452) (lf 1035940071326973957) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488437388) (lf 9372062981116543303732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071970524325265550) (lf 972878681226281016) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121032761) (lf 8117360116132747804708) (lf 8121032761) (lf 8121032761))) (node (node (lf 7674638256168252850316) (lf 126451354222599) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103366241058964) (lf 981886980865081402) (lf 103366241058964) (lf 103366241058964)) (node (lf 104576584816600607743361050) (lf 8117423153333391573004) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162395) (lf 972880879913992252) (lf 3162395) (lf 3162395))) (node (node (lf 6241624091) (lf 981879284283686956) (lf 6241624091) (lf 6241624091)) (node (lf 4228309039) (lf 8265123242996786741326) (lf 4228309039) (lf 4228309039)) (node (lf 843875) (lf 8117360107336654782484) (lf 843875) (lf 843875)) (lf 3424599)) (node (node (lf 6715398561535624495238) (lf 9150593962542034059310) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012103) (lf 1135024762163953750) (lf 15638012103) (lf 15638012103)) (node (lf 7315693645) (lf 6936804518712649908250) (lf 7315693645) (lf 7315693645)) (lf 927836090298646572))) (node (node (node (lf 1006739467) (lf 1117005966346223694) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 927841586313281590) (lf 131403519221903) (lf 131403519221903)) (node (lf 1008921229322190992) (lf 7969660049559096819724) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16980476092) (lf 936839988267057190) (lf 16980476092) (lf 16980476092))) (node (node (lf 10256632912558071889926) (lf 1144050653250650117) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 833265998702641304) (lf 9372080998813587701818) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389402717) (lf 6493974567954688507918) (lf 8389402717) (lf 8389402717)) (lf 3440941)) (node (node (lf 10805797007) (lf 9372062976718496792620) (lf 10805797007) (lf 10805797007)) (node (lf 4228325409) (lf 9372062995410194464846) (lf 4228325409) (lf 4228325409)) (node (lf 128108608413863) (lf 855765299369590804) (lf 128108608413863) (lf 128108608413863)) (lf 3424613)) (node (node (lf 11879653543) (lf 7896026217641687826484) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 1144034160576168026) (lf 13893197963) (lf 13893197963)) (node (lf 8523735143) (lf 8560027928508030550048) (lf 8523735143) (lf 8523735143)) (lf 1144008872278605868)))) (node (node (node (node (lf 1597575) (lf 98963563118597) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 963869282075836468) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 1144039658134306916) (lf 121509793800333) (lf 121509793800333)) (node (lf 958547) (lf 8117396142730743578656) (lf 958547) (lf 958547))) (node (node (lf 81605370723237347941498886) (lf 119855828041818) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524526737) (lf 9150593966940080570422) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311441649815) (lf 7674566187574735667212) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389533793) (lf 8117450194722365145136) (lf 8389533793) (lf 8389533793))) (node (node (lf 14563877015) (lf 8486322023603420708908) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 9371927886321861476428) (lf 4094124085) (lf 4094124085)) (node (lf 69825364451415) (lf 7969669061156398088212) (lf 69825364451415) (lf 69825364451415)) (lf 3522871)) (node (node (lf 15100813457) (lf 918829989012013102) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 1117018059967332436) (lf 55531042086981) (lf 55531042086981)) (node (lf 9150634525732254580904) (lf 8117360108436166410262) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424627))) (node (node (node (lf 1105927) (lf 918836583665713157) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 1008905280094470196) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300615) (lf 972854491970469900) (lf 114912858300615) (lf 114912858300615)) (node (lf 2089209) (lf 7969930276531855818784) (lf 2089209) (lf 2089209))) (node (node (lf 5436088337) (lf 1144037459715145824) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 9150512904345811009594) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136904298930329) (lf 7231952416195958210572) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211529) (lf 7969849224932702535736) (lf 3211529) (lf 3211529))) (node (node (lf 14698111115) (lf 963864884029325356) (lf 14698111115) (lf 14698111115)) (node (lf 103916399665325) (lf 981897974504915022) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510288929) (lf 7674566191972782178324) (lf 6510288929) (lf 6510288929)) (lf 3490125)) (node (node (lf 8412490009117514285188) (lf 1144009971320127534) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489704943750) (lf 9298140915524447191126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941707) (lf 7674566195271317061658) (lf 1941707) (lf 1941707)) (lf 3383707))) (node (node (node (lf 1646727) (lf 112159246647372) (lf 1646727) (lf 1646727)) (node (lf 34637904994319) (lf 8043618185729653817398) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434569) (lf 104460249186366) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712016057) (lf 7010555472807673069606) (lf 16712016057) (lf 16712016057))) (node (node (lf 10134659219) (lf 1144040757645852677) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 9150593969139103825978) (lf 34638307581975) (lf 34638307581975)) (node (lf 14765744282) (lf 882782499087351820) (lf 14765744282) (lf 14765744282)) (node (lf 3490077) (lf 972881979425620030) (lf 3490077) (lf 3490077))) (node (node (lf 4093911053) (lf 1008900882047959084) (lf 4093911053) (lf 4093911053)) (node (lf 69823216705591) (lf 9371927887421373104206) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280644) (lf 7010591491709087449108) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277145)) (node (node (lf 1384489) (lf 1035923579323858990) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 9372081014206750490710) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 7305766421785276301338) (lf 7315497005) (lf 7315497005)) (lf 1008900883457245228))) (node (node (node (lf 11476770955) (lf 7516880901) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 981884780365381686) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107603027) (lf 6493929530858903093260) (lf 6107603027) (lf 6107603027)) (node (lf 2089087) (lf 7231952435987167510576) (lf 2089087) (lf 2089087))) (node (node (lf 14429642899) (lf 1144052852743716988) (lf 14429642899) (lf 14429642899)) (node (lf 1116994424494424216) (lf 927853680941187148) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709890977997) (lf 8117315068041846112270) (lf 123709890977997) (lf 123709890977997)) (lf 3359023)) (node (node (lf 12819112079) (lf 810743597954924590) (lf 12819112079) (lf 12819112079)) (node (lf 516129) (lf 1035945568885194836) (lf 516129) (lf 516129)) (node (lf 62129454243941) (lf 8117504222524730900500) (lf 62129454243941) (lf 62129454243941)) (lf 3424615)) (node (node (lf 12416524453) (lf 819754095744565300) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 1026943867859796064) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 747685505382268960) (lf 8523735087) (lf 8523735087)) (lf 95666437783598))))) (node (node (node (node (node (lf 155653) (lf 95666572230702) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 8264979113515059462196) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 9371981940512506298464) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718383) (lf 7305703374689027883040) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476885643) (lf 139646903238740) (lf 11476885643) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 8043744286519220420662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762089264516544363790356) (lf 6789095450437302304780) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523849841) (lf 7010609521500759752752) (lf 8523849841) (lf 8523849841))) (node (node (lf 3825410071) (lf 8043564137036567134252) (lf 3825410071) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 112157702914124) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 138553499295962) (lf 8560081961807954444302) (lf 138553499295962) (lf 138553499295962)) (lf 3244337)) (node (node (lf 855771900466610318) (lf 819750797209681966) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 3825606689) (lf 1008926169741606996) (lf 3825606689) (lf 3825606689)) (node (lf 62129454243881) (lf 8560280123490093989908) (lf 62129454243881) (lf 62129454243881)) (lf 3359083))) (node (node (node (lf 1597587) (lf 1144013270459334708) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 8043744285419708792884) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 1135033558256975974) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13651140117477859147826) (lf 7969840204539308245024) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 13892968591) (lf 1144034161046044762) (lf 13892968591) (lf 13892968591)) (node (lf 97318457376912) (lf 1135007169977909302) (lf 97318457376912) (lf 97318457376912)) (node (lf 53332287348821) (lf 6494001588452941152268) (lf 53332287348821) (lf 53332287348821)) (node (lf 991329) (lf 936845485825196080) (lf 991329) (lf 991329))) (node (node (lf 14563942553) (lf 837764096207568940) (lf 14563942553) (lf 14563942553)) (node (lf 4094124085) (lf 9371972922318135263308) (lf 4094124085) (lf 4094124085)) (node (lf 1843297) (lf 7010456383720266088468) (lf 1843297) (lf 1843297)) (lf 3473723)) (node (node (lf 1351717) (lf 7896134300734210031662) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 1144040757645852756) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893003) (lf 855766398881218582) (lf 893003) (lf 893003)) (lf 3408249))) (node (node (node (lf 1171591) (lf 102263507779642) (lf 1171591) (lf 1171591)) (node (lf 103915460010125) (lf 9371972909123995729972) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 828750299010629664) (lf 113813078204559) (lf 113813078204559)) (node (lf 2089175) (lf 972865486751203360) (lf 2089175) (lf 2089175))) (node (node (lf 14026940559) (lf 1117018059967332357) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447573) (lf 1144016568389894202) (lf 103916265447573) (lf 103916265447573)) (node (lf 9150593986187843141784) (lf 7231970430594467725324) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3162383) (lf 990893079400251448) (lf 3162383) (lf 3162383))) (node (node (lf 4093911067) (lf 8043744281021662281772) (lf 4093911067) (lf 4093911067)) (node (lf 138551150198964) (lf 1144027563506171982) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709622460577) (lf 6493992585651732906004) (lf 123709622460577) (lf 123709622460577)) (lf 3178833)) (node (node (lf 56628540203047) (lf 9371909855430677545006) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 9371954913417183887446) (lf 5973286981) (lf 5973286981)) (node (lf 130857723052202) (lf 6936768489915630878746) (lf 130857723052202) (lf 130857723052202)) (lf 3539327))) (node (node (node (lf 1253521) (lf 1144026463994478599) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122137102) (lf 9371783759039157452854) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553901350691461298454544) (lf 5682263784414951669772) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1040507) (lf 8560118003799113007142) (lf 1040507) (lf 1040507))) (node (node (lf 5704687637) (lf 138547525812336) (lf 5704687637) (lf 5704687637)) (node (lf 1515577) (lf 9150620990736868098106) (lf 1515577) (lf 1515577)) (node (lf 51133398294605) (lf 8560226075896518934540) (lf 51133398294605) (lf 51133398294605)) (node (lf 3309861) (lf 1044949469739335760) (lf 3309861) (lf 3309861))) (node (node (lf 6241624085) (lf 9371972904725949218860) (lf 6241624085) (lf 6241624085)) (node (lf 12819325103) (lf 9371972923417646891086) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132901) (lf 7010609506107596963860) (lf 130307766132901) (lf 130307766132901)) (lf 3473755)) (node (node (lf 3288670245) (lf 1144009971320356910) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 9371972930014716657754) (lf 6107537483) (lf 6107537483)) (node (lf 16980484269) (lf 972862188216320026) (lf 16980484269) (lf 16980484269)) (lf 94565516541957)))) (node (node (node (node (lf 286739) (lf 819754097153851444) (lf 286739) (lf 286739)) (node (lf 3020251147) (lf 8265060178308352278580) (lf 3020251147) (lf 3020251147)) (node (lf 100344827939109294114897932) (lf 9298276029010826690656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722695761) (lf 792721501656055840) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 774698310208405636) (lf 1117010364392734806) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 9371909859828724056118) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 7969687071156861091852) (lf 1761367) (lf 1761367)) (node (lf 1040505) (lf 7231979457584931782704) (lf 1040505) (lf 1040505))) (node (node (lf 5972893717) (lf 9297942734051098345516) (lf 5972893717) (lf 5972893717)) (node (lf 103916399583387) (lf 963882477960216652) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034775) (lf 7969849201842958352398) (lf 53332690034775) (lf 53332690034775)) (lf 3473717)) (node (node (lf 104464343285902) (lf 7896044228741662457902) (lf 104464343285902) (lf 104464343285902)) (node (lf 11806195463340117327904) (lf 1117012562409111636) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 66528037642281) (lf 720658410059857942) (lf 66528037642281) (lf 66528037642281)) (lf 3539307))) (node (node (node (lf 172037) (lf 981884783385329718) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 9298122882434240004148) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784583) (lf 9372081023002843512934) (lf 52232238784583) (lf 52232238784583)) (node (lf 8121131061) (lf 7969849211738563002400) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214731791) (lf 123152819290117) (lf 2214731791) (lf 2214731791)) (node (lf 3959873587) (lf 9372080996614564446262) (lf 3959873587) (lf 3959873587)) (node (lf 103971162662587912732344344) (lf 7231916387398939181068) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3416479) (lf 990888681353740336) (lf 3416479) (lf 3416479))) (node (node (lf 3959644179) (lf 918828889500385324) (lf 3959644179) (lf 3959644179)) (node (lf 499765) (lf 1117004865827897420) (lf 499765) (lf 499765)) (node (lf 6510338137) (lf 8117261028144852451348) (lf 6510338137) (lf 6510338137)) (lf 3408193)) (node (node (lf 88255274414891845003001860) (lf 9150512897748741242926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 113812943986883) (lf 1135043453861691476) (lf 113812943986883) (lf 113812943986883)) (node (lf 909355) (lf 972859989193064470) (lf 909355) (lf 909355)) (lf 3375485))) (node (node (node (lf 204805) (lf 112155823800325) (lf 204805) (lf 204805)) (node (lf 8707655931444491223180) (lf 1135006070466281524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781587041621250719886) (lf 846777891659677752) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1761463) (lf 1044923081460269088) (lf 1761463) (lf 1761463))) (node (node (lf 11879587985) (lf 1144039658738401380) (lf 11879587985) (lf 11879587985)) (node (lf 103366442524836) (lf 9150548933142830039098) (lf 103366442524836) (lf 103366442524836)) (node (lf 104576584825608357357961290) (lf 846753702068322316) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227927) (lf 855787289602146364) (lf 3227927) (lf 3227927))) (node (node (lf 6241345557) (lf 9298122878036193493036) (lf 6241345557) (lf 6241345557)) (node (lf 4228341815) (lf 9150548944137946316878) (lf 4228341815) (lf 4228341815)) (node (lf 123709555343520) (lf 7010555462912068419604) (lf 123709555343520) (lf 123709555343520)) (lf 3473749)) (node (node (lf 100617059377319) (lf 9298140893534214635566) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490512069) (lf 9298194958719975735382) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 8117360110635189665818) (lf 7584194637) (lf 7584194637)) (lf 837764092583575557))) (node (node (node (lf 1646745) (lf 113258624057422) (lf 1646745) (lf 1646745)) (node (lf 97318524477583) (lf 9150503894947532996662) (lf 97318524477583) (lf 97318524477583)) (node (lf 1008921229322191048) (lf 6936642381429482881036) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 114852565098911132447113276) (lf 8117423167627042734118) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 98966046916740) (lf 1135043453861691397) (lf 98966046916740) (lf 98966046916740)) (node (lf 94300641405253634983526424) (lf 1144016568390123578) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8389369947) (lf 6789068429939049660430) (lf 8389369947) (lf 8389369947)) (lf 3309863)) (node (node (lf 10478164998019837231116) (lf 1135001672419770412) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 17114325167) (lf 1135020364117442638) (lf 17114325167) (lf 17114325167)) (node (lf 13208364209916567371846) (lf 7674701299961603538964) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3318163)) (node (node (lf 7046832169) (lf 7527091336166825705524) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 9371981937213971415130) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 6789140497428692369440) (lf 8523751535) (lf 8523751535)) (lf 1116987273641295877)))) (node (node (node (node (lf 1138823) (lf 981883680853491717) (lf 1138823) (lf 1138823)) (node (lf 3959775243) (lf 927840486801653812) (lf 3959775243) (lf 3959775243)) (node (lf 130306155323589) (lf 9298194966416557129828) (lf 130306155323589) (lf 130306155323589)) (node (lf 7583965233) (lf 7231952427191074488352) (lf 7583965233) (lf 7583965233))) (node (node (lf 1171471) (lf 119854284357637) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 9298140897932261146678) (lf 7583703085) (lf 7583703085)) (node (lf 52232641372183) (lf 6789122472035066576908) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389599345) (lf 8117423173124600873008) (lf 8389599345) (lf 8389599345))) (node (node (lf 10268893333) (lf 9371756731943835041836) (lf 10268893333) (lf 10268893333)) (node (lf 103366643761306) (lf 981896876469731404) (lf 103366643761306) (lf 103366643761306)) (node (lf 69825498701911) (lf 972855591146553358) (lf 69825498701911) (lf 69825498701911)) (lf 3408183)) (node (node (lf 270353) (lf 9150422825756193669166) (lf 270353) (lf 270353)) (node (lf 13624729795) (lf 1117015860944044116) (lf 13624729795) (lf 13624729795)) (node (lf 1117020816129425608) (lf 7010555464011580047382) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3482023))) (node (node (node (lf 1220741) (lf 100063074762759) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 9150566944242804670516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232104501263) (lf 9372081032898448162936) (lf 52232104501263) (lf 52232104501263)) (node (lf 7852564565) (lf 7674728328156437577760) (lf 7852564565) (lf 7852564565))) (node (node (lf 3288473613) (lf 1144037459110920197) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 9371864826031473524794) (lf 33538930286613) (lf 33538930286613)) (node (lf 136904298930391) (lf 8560081960708442816524) (lf 136904298930391) (lf 136904298930391)) (node (lf 3547567) (lf 7969840217733447778360) (lf 3547567) (lf 3547567))) (node (node (lf 12550627475) (lf 927836088755142700) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 9372062994310682837068) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321753) (lf 6789122476433113088020) (lf 6510321753) (lf 6510321753)) (lf 3375437)) (node (node (lf 125906229469349) (lf 981880382318870574) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 8486484176279750525014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 6789122479731647971354) (lf 614443) (lf 614443)) (lf 3506557))) (node (node (node (lf 1187975) (lf 112157702848517) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 9372080995515052818484) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 972878682836893752) (lf 1712209) (lf 1712209)) (node (lf 8120901689) (lf 8560081973902582349860) (lf 8120901689) (lf 8120901689))) (node (node (lf 1543675923) (lf 126452897808486) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 9150566947541339553850) (lf 1499191) (lf 1499191)) (node (lf 104576584825607806998102042) (lf 855760901323079692) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3375389) (lf 891817186132803646) (lf 3375389) (lf 3375389))) (node (node (lf 2214764557) (lf 9150566939844758159404) (lf 2214764557) (lf 2214764557)) (node (lf 8523341879) (lf 981897975981359182) (lf 8523341879) (lf 8523341879)) (node (lf 811075) (lf 792714904586289172) (lf 811075) (lf 811075)) (lf 3473751)) (node (node (lf 8486285992611741450374) (lf 9298167915131978907694) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 1144031961552912470) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 8117396139432208695322) (lf 7315693613) (lf 7315693613)) (lf 94563637493765))) (node (node (node (lf 1812062219) (lf 1135020364855738446) (lf 1812062219) (lf 1812062219)) (node (lf 105015105904807) (lf 9150512902146787754038) (lf 105015105904807) (lf 105015105904807)) (node (lf 1008921229322158224) (lf 8117234002149041668108) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16980345020) (lf 972868785286086694) (lf 16980345020) (lf 16980345020))) (node (node (lf 10256777027746147745798) (lf 1144050653720461432) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1116994424628740264) (lf 927853679062138956) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 6241820749) (lf 6789122473134578204686) (lf 6241820749) (lf 6241820749)) (lf 3457325)) (node (node (lf 12819112091) (lf 9372080991117006307372) (lf 12819112091) (lf 12819112091)) (node (lf 516153) (lf 9372081009808703979598) (lf 516153) (lf 516153)) (node (lf 131407143297191) (lf 8560145015501272629268) (lf 131407143297191) (lf 131407143297191)) (lf 3457381)) (node (node (lf 12416524455) (lf 8043600170231632674868) (lf 12416524455) (lf 12416524455)) (node (lf 14698504387) (lf 9298276025712291807322) (lf 14698504387) (lf 14698504387)) (node (lf 7449927759) (lf 6494001599448057430048) (lf 7449927759) (lf 7449927759)) (lf 918829990421299246)))) (node (node (node (node (lf 1204363) (lf 98964972896308) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 981883680853753908) (lf 11745452195) (lf 11745452195)) (node (lf 130306960629901) (lf 9298276031209849946212) (lf 130306960629901) (lf 130306960629901)) (node (lf 958515) (lf 828750298675085344) (lf 958515) (lf 958515))) (node (node (lf 9961593105863934074886) (lf 1117012562409111557) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 797232803100295312) (lf 9298167919530025418806) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384919) (lf 7969714092754625363980) (lf 14564384919) (lf 14564384919)) (node (lf 1024113) (lf 8560172052492199690288) (lf 1024113) (lf 1024113))) (node (node (lf 10805780629) (lf 819749697698054188) (lf 10805780629) (lf 10805780629)) (node (lf 4094124077) (lf 1008918474234003532) (lf 4094124077) (lf 4094124077)) (node (lf 69825364451407) (lf 5903651739295679725588) (lf 69825364451407) (lf 69825364451407)) (lf 3309881)) (node (node (lf 123156108083344) (lf 9150503890549486485550) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926090784102505085681668) (lf 1144039658134208596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1117020816129196200) (lf 792716004097916950) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3473779))) (node (node (node (lf 122887) (lf 927843786880041018) (lf 122887) (lf 122887)) (node (lf 103915728511141) (lf 9150593965840568942644) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300559) (lf 792714904921833492) (lf 114912858300559) (lf 114912858300559)) (node (lf 2040039) (lf 8117504229121800667168) (lf 2040039) (lf 2040039))) (node (node (lf 5436219409) (lf 1035953265466703877) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 9371873833230728282170) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117015867454570696) (lf 7969822179145682452492) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3227913) (lf 855785090578890808) (lf 3227913) (lf 3227913))) (node (node (lf 14698373275) (lf 981879282807242796) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021045) (lf 1026933971449708622) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510223393) (lf 7969714097152671875092) (lf 6510223393) (lf 6510223393)) (lf 3539277)) (node (node (lf 8412526037914533249156) (lf 8043744282121173909550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528773) (lf 9371927891819419615318) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 7969714100451206758426) (lf 1941675) (lf 1941675)) (lf 3408255))) (node (node (node (lf 1187973) (lf 1117004865827602437) (lf 1187973) (lf 1187973)) (node (lf 34637770711055) (lf 8264979114614571089974) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192783) (lf 5903597691702104670220) (lf 62128917192783) (lf 62128917192783)) (node (lf 16711884985) (lf 7674638259462424887334) (lf 16711884985) (lf 16711884985))) (node (node (lf 10403094675) (lf 136348368306288) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579666835947558) (lf 9371954898024021098554) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 120960977551514) (lf 7674737324360576057356) (lf 120960977551514) (lf 120960977551514)) (node (lf 3522845) (lf 936857580453101638) (lf 3522845) (lf 3522845))) (node (node (lf 6241394701) (lf 9150593961442522431532) (lf 6241394701) (lf 6241394701)) (node (lf 69823216705583) (lf 1008919573745631310) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 7674674278363839266836) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293529)) (node (node (lf 2751782949) (lf 9298194936729743179822) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 1008926170815397978) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 8117423161029972967450) (lf 16980484325) (lf 16980484325)) (lf 1026915279751708677))) (node (node (node (lf 13624254603) (lf 8926396500) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 100063075008566) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107619411) (lf 7674521151578461880332) (lf 6107619411) (lf 6107619411)) (node (lf 8523604031) (lf 7674674293757002055728) (lf 8523604031) (lf 8523604031))) (node (node (lf 7896026202252887867526) (lf 1144052852273938439) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 9150512914241415659596) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 6789194530728616263694) (lf 139103322218715) (lf 139103322218715)) (lf 3408175)) (node (node (lf 10403111055) (lf 9371756733043346669614) (lf 10403111055) (lf 10403111055)) (node (lf 4094107697) (lf 117655261069396) (lf 4094107697) (lf 4094107697)) (node (lf 66527500755045) (lf 936830092662407188) (lf 66527500755045) (lf 66527500755045)) (lf 3457383)) (node (node (lf 15637749925) (lf 9297978767246163886132) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140421) (lf 9150612004428334268512) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449731119) (lf 8560036935707285307424) (lf 7449731119) (lf 7449731119)) (lf 963865986829303854))))) (node (node (node (node (node (lf 286725) (lf 1116988374025961518) (lf 286725) (lf 286725)) (node (lf 3154485291) (lf 837768494254080052) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 1117015860944175200) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040714415) (lf 7674638256163890004000) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 1035945568885194757) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651726) (lf 963870383332311094) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726248130400632852) (lf 6936669403027247153164) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523849825) (lf 7674692308155511570480) (lf 8523849825) (lf 8523849825))) (node (node (lf 5972893719) (lf 8264925065921484406828) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 1117004865827668044) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1135030266232520908) (lf 7010591488410552565774) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3309873)) (node (node (lf 87971266216078) (lf 9150404811357684154414) (lf 87971266216078) (lf 87971266216078)) (node (lf 466993) (lf 1026940568519524436) (lf 466993) (lf 466993)) (node (lf 66528037642341) (lf 7010456384819777716246) (lf 66528037642341) (lf 66528037642341)) (lf 3391851))) (node (node (node (lf 1597603) (lf 927841587856785462) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 8265105214304626065460) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1144040757645934694) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389599349) (lf 8117414157129253093408) (lf 8389599349) (lf 8389599349))) (node (node (lf 7600842263877932630150) (lf 1026943869269082208) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318323159184) (lf 1144014369366868022) (lf 97318323159184) (lf 97318323159184)) (node (lf 66526426882133) (lf 6789194529629104635916) (lf 66526426882133) (lf 66526426882133)) (node (lf 925793) (lf 8560226095687728234544) (lf 925793) (lf 925793))) (node (node (lf 14564139161) (lf 9150422824656682041388) (lf 14564139161) (lf 14564139161)) (node (lf 4094124077) (lf 1035940071998275660) (lf 4094124077) (lf 4094124077)) (node (lf 53332690051153) (lf 7231817312605183361044) (lf 53332690051153) (lf 53332690051153)) (lf 3506491)) (node (node (lf 29140078370853) (lf 8043708253324154880046) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026932878649892996) (lf 136347495825492) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 892971) (lf 882787996645490710) (lf 892971) (lf 892971)) (lf 3449251))) (node (node (node (lf 1237127) (lf 102262098051079) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 1035926877858742324) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 828759095103651888) (lf 131405532684431) (lf 131405532684431)) (node (lf 2089143) (lf 8560262115688654241824) (lf 2089143) (lf 2089143))) (node (node (lf 10805715085) (lf 1117018060839911524) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 8043744288718243676218) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454455960) (lf 7674692288364302270476) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3244303) (lf 1044936275599802424) (lf 3244303) (lf 3244303))) (node (node (lf 6241394715) (lf 8265105209906579554348) (lf 6241394715) (lf 6241394715)) (node (lf 138551150198956) (lf 8043744299713359953998) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709823844560) (lf 6936714443421567451156) (lf 123709823844560) (lf 123709823844560)) (lf 3244369)) (node (node (lf 88858040197222780681601030) (lf 8265123225404600696878) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352521) (lf 1026938370301657174) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 7010555466210603302938) (lf 1941613) (lf 1941613)) (lf 8926396423))) (node (node (node (lf 1384593) (lf 1144026464598868044) (lf 1384593) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 7896125297933001785398) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085573325) (lf 5903624713299868942348) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007707) (lf 846767995719483430) (lf 1007707) (lf 1007707))) (node (node (lf 810731505810817156) (lf 139646903238768) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655861) (lf 9371981919621785370682) (lf 3825655861) (lf 3825655861)) (node (lf 68725718605909) (lf 972854491634925580) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162407) (lf 990910671586295896) (lf 3162407) (lf 3162407))) (node (node (lf 6241624077) (lf 1035922479812231212) (lf 6241624077) (lf 6241624077)) (node (lf 140200551866543) (lf 1035941171509903438) (lf 140200551866543) (lf 140200551866543)) (node (lf 129757943210180) (lf 7674692292762348781588) (lf 129757943210180) (lf 129757943210180)) (lf 3490139)) (node (node (lf 3825541157) (lf 9298276001523035996206) (lf 3825541157) (lf 3825541157)) (node (lf 6107553867) (lf 1035947768579670106) (lf 6107553867) (lf 6107553867)) (node (lf 15906480301) (lf 990876586725834778) (lf 15906480301) (lf 15906480301)) (lf 94566926385196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837768490630152197) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 918833287546896436) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301387) (lf 9372063005305799114848) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584161873) (lf 8560081971703559094304) (lf 7584161873) (lf 7584161873))) (node (node (lf 918813498284261508) (lf 1135024762902249558) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719405) (lf 8486484158687564480566) (lf 3288719405) (lf 3288719405)) (node (lf 52232775721031) (lf 8117261023746805940236) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523751521) (lf 7305766433879904206896) (lf 8523751521) (lf 8523751521))) (node (node (lf 3825475609) (lf 9371729710346070769708) (lf 3825475609) (lf 3825475609)) (node (lf 104466222637226) (lf 9150548943038434689100) (lf 104466222637226) (lf 104466222637226)) (node (lf 53332690034767) (lf 8117423154432903200782) (lf 53332690034767) (lf 53332690034767)) (lf 3506485)) (node (node (lf 104463940632718) (lf 8043618181331607306286) (lf 104463940632718) (lf 104463940632718)) (node (lf 4765294659) (lf 1135026961187029076) (lf 4765294659) (lf 4765294659)) (node (lf 108807751488355205353373736) (lf 738672808569372694) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3285391))) (node (node (node (lf 303109) (lf 1026920777309929477) (lf 303109) (lf 303109)) (node (lf 59926403915789) (lf 9371909858729212428340) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523106831) (lf 1135043453861691504) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566565) (lf 8117423164328507850784) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473615) (lf 123154228707424) (lf 3288473615) (lf 3288473615)) (node (lf 3959840787) (lf 8043699252721969889338) (lf 3959840787) (lf 3959840787)) (node (lf 103972048137830297584074776) (lf 7674638245168773726220) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3449251) (lf 8560280138883256778800) (lf 3449251) (lf 3449251))) (node (node (lf 3959644171) (lf 9150503889449974857772) (lf 3959644171) (lf 3959644171)) (node (lf 499757) (lf 1135019264605814860) (lf 499757) (lf 499757)) (node (lf 53332690018337) (lf 693635712783958036) (lf 53332690018337) (lf 53332690018337)) (lf 3440961)) (node (node (lf 99517145063587) (lf 9298086850338686091310) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023060679) (lf 1144050653250650196) (lf 127008023060679) (lf 127008023060679)) (node (lf 811083) (lf 1044917583902130198) (lf 811083) (lf 811083)) (lf 3416479))) (node (node (node (lf 335877) (lf 981896874993221637) (lf 335877) (lf 335877)) (node (lf 8707709976289488486540) (lf 1144013269855240244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071971074416656526) (lf 846777893270290488) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2039929) (lf 6789194542823244169252) (lf 2039929) (lf 2039929))) (node (node (lf 14027071633) (lf 126451354222597) (lf 14027071633) (lf 14027071633)) (node (lf 103366442524820) (lf 9371909862027747311674) (lf 103366442524820) (lf 103366442524820)) (node (lf 104576584825608357357961242) (lf 7674701295563557027852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277079) (lf 7969930291925018607676) (lf 3277079) (lf 3277079))) (node (node (lf 4093861901) (lf 9371909854331165917228) (lf 4093861901) (lf 4093861901)) (node (lf 4228341807) (lf 9298122896727891165262) (lf 4228341807) (lf 4228341807)) (node (lf 1013430876934635680) (lf 7231916391796985692180) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3490133)) (node (node (lf 100617059360931) (lf 9371927869829187059758) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027399367) (lf 9371981935014948159574) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 792718203121172506) (lf 7584194605) (lf 7584194605)) (lf 918828887084204037))) (node (node (node (lf 1646761) (lf 113257214492679) (lf 1646761) (lf 1646761)) (node (lf 105015240155279) (lf 9371864823832450269238) (lf 105015240155279) (lf 105015240155279)) (node (lf 8265082710607389065360) (lf 7010429357724455305228) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 139104127525053) (lf 855775194974240806) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 98966248267908) (lf 1135043454465704056) (lf 98966248267908) (lf 98966248267908)) (node (lf 136901614280873) (lf 9298276008120105762874) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510321749) (lf 6124994650483552600078) (lf 6510321749) (lf 6510321749)) (lf 3375405)) (node (node (lf 10478164998020239884300) (lf 1144008871808729132) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 1144019321196298414) (lf 1144027563506401358) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 13208364209916567371814) (lf 7969849205141493235732) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3514795)) (node (node (lf 7046897705) (lf 7600878312461798129716) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 1117012562409291866) (lf 13893198019) (lf 13893198019)) (node (lf 7584211023) (lf 7674584212968361459744) (lf 7584211023) (lf 7584211023)) (lf 1116987274514333740)))) (node (node (node (node (lf 1204359) (lf 1008905281503756340) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 9150512901047276126260) (lf 11745468587) (lf 11745468587)) (node (lf 130306960662733) (lf 9371981942711529554020) (lf 130306960662733) (lf 130306960662733)) (node (lf 111225344864161882050265136) (lf 7674674284960909033504) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9961448974183116652550) (lf 119855693824090) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91882494582086001678942224) (lf 9371927874227233570870) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12617996333166656897094) (lf 6936696424625011425292) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 8389599329) (lf 855780692532379696) (lf 8389599329) (lf 8389599329))) (node (node (lf 10805780631) (lf 7896026213243641315372) (lf 10805780631) (lf 10805780631)) (node (lf 104466155389082) (lf 9150566957436944203852) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825498701903) (lf 5903633724897170210836) (lf 69825498701903) (lf 69825498701903)) (lf 3424567)) (node (node (lf 794657) (lf 9371783754641110941742) (lf 794657) (lf 794657)) (node (lf 1613893) (lf 1144037459110920276) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425576) (lf 7231916392896497319958) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359091))) (node (node (node (lf 1351813) (lf 100064618741814) (lf 1351813) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 9371927873127721943092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929465414) (lf 792710506875322380) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852564533) (lf 882793494203629600) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957261) (lf 1144037459580928096) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 927843783457488954) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509721) (lf 6936804511016068513804) (lf 123709622509721) (lf 123709622509721)) (node (lf 3383707) (lf 8117414170323392626744) (lf 3383707) (lf 3383707))) (node (node (lf 14698111123) (lf 9150512896649229615148) (lf 14698111123) (lf 14698111123)) (node (lf 8389107765) (lf 9372081008709192351820) (lf 8389107765) (lf 8389107765)) (node (lf 6510321697) (lf 6936696429023057936404) (lf 6510321697) (lf 6510321697)) (lf 3440973)) (node (node (lf 125906229502117) (lf 95665028497454) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 981902374027870294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 6936696432321592819738) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539325))) (node (node (node (lf 1253511) (lf 112159112429644) (lf 1253511) (lf 1253511)) (node (lf 34637904994343) (lf 837769591886659638) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412365) (lf 990893079735795768) (lf 53331750412365) (lf 53331750412365)) (node (lf 13872496542763149099064) (lf 8560118002699601379364) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1812127763) (lf 1117019159478976517) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 9371927876426256826426) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733373595) (lf 8560145011103226118156) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440925) (lf 7969930293024530235454) (lf 3440925) (lf 3440925))) (node (node (lf 4093911061) (lf 9371927868729675431980) (lf 4093911061) (lf 4093911061)) (node (lf 8523341871) (lf 9150566958536455831630) (lf 8523341871) (lf 8523341871)) (node (lf 811043) (lf 8560081965106489327636) (lf 811043) (lf 811043)) (lf 3490135)) (node (node (lf 8486322021408760414342) (lf 9371954891426951331886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270277) (lf 9298276023513268551766) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 7674692296060883664922) (lf 8389501005) (lf 8389501005)) (lf 963864887317676076))) (node (node (node (lf 9597722763) (lf 119852807913477) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 9371873831031705026614) (lf 96218744414351) (lf 96218744414351)) (node (lf 1008921229187940496) (lf 666609716973174796) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104060407996) (lf 6936804530807277813808) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 12282175639) (lf 1144050653854679160) (lf 12282175639) (lf 12282175639)) (node (lf 1116994424628740248) (lf 7896134317226884448332) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8389369941) (lf 7969714093854136991758) (lf 8389369941) (lf 8389369941)) (lf 3506477)) (node (node (lf 10805764239) (lf 6715425586424339398702) (lf 10805764239) (lf 10805764239)) (node (lf 4228259873) (lf 981902372551442516) (lf 4228259873) (lf 4228259873)) (node (lf 15503777959) (lf 882786897133862932) (lf 15503777959) (lf 15503777959)) (lf 3506533)) (node (node (lf 15637749927) (lf 8264961099116549947444) (lf 15637749927) (lf 15637749927)) (node (lf 14698504331) (lf 9372063002007264231514) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 6789149504627947126816) (lf 7449927727) (lf 7449927727)) (lf 927837189810274350)))) (node (node (node (node (lf 1335435) (lf 1116991672560844852) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 98963563380788) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 9372063007504822370404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 8560118000500578123808) (lf 811091) (lf 811091))) (node (node (lf 11745239183) (lf 1117012563281772634) (lf 11745239183) (lf 11745239183)) (node (lf 97318457409704) (lf 9371954895824997842998) (lf 97318457409704) (lf 97318457409704)) (node (lf 14430036119) (lf 8117288045344570212364) (lf 14430036119) (lf 14430036119)) (node (lf 1024097) (lf 891809489551409200) (lf 1024097) (lf 1024097))) (node (node (lf 12416393365) (lf 9371765739143089799212) (lf 12416393365) (lf 12416393365)) (node (lf 499771) (lf 9150593979034708475980) (lf 499771) (lf 499771)) (node (lf 69825364418639) (lf 6493947549655459119124) (lf 69825364418639) (lf 69825364418639)) (lf 3359035)) (node (node (lf 2617548835) (lf 9298077843139431333934) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 126451354222676) (lf 125907840311491) (lf 125907840311491)) (node (lf 1117020815994978472) (lf 828744801116946454) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3506547))) (node (node (node (lf 188423) (lf 102260219002885) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 9298167918430513791028) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967751) (lf 828743701940862996) (lf 131405666967751) (lf 131405666967751)) (node (lf 2040023) (lf 936836689732173856) (lf 2040023) (lf 2040023))) (node (node (lf 9731956877) (lf 125351842578437) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 963872580610719802) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1008925627905540248) (lf 8117396131735627300876) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260681) (lf 7674737348549831868472) (lf 3260681) (lf 3260681))) (node (node (lf 981886983751221386) (lf 94565516869676) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100906021037) (lf 1035941170838667342) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890961617) (lf 8117288049742616723476) (lf 123709890961617) (lf 123709890961617)) (lf 3440975)) (node (node (lf 8412526040113556504708) (lf 8265105211006091182126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416071) (lf 1008923971792142422) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 8117288053041151606810) (lf 1958091) (lf 1958091)) (lf 3441023))) (node (node (node (lf 1253509) (lf 1117004866700378188) (lf 1253509) (lf 1253509)) (node (lf 91276186993368266130636814) (lf 837769593765707830) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843434513) (lf 6493893502061884063756) (lf 62127843434513) (lf 62127843434513)) (node (lf 136904835801273) (lf 8117360117232259432486) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403111059) (lf 136348502524016) (lf 10403111059) (lf 10403111059)) (node (lf 11437260579666835947542) (lf 1026922977138868282) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14698496154) (lf 7969930265536739541004) (lf 14698496154) (lf 14698496154)) (node (lf 3178789) (lf 972886377472131142) (lf 3178789) (lf 3178789))) (node (node (lf 6241624097) (lf 9371954890327439704108) (lf 6241624097) (lf 6241624097)) (node (lf 69823216672815) (lf 9150593980134220103758) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598382910851810972958756) (lf 7969822183543728963604) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3359067)) (node (node (lf 3288670247) (lf 9371981913024715604014) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 9150593986731289870426) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 855768597904474138) (lf 15906676941) (lf 15906676941)) (lf 1026915281966759980))) (node (node (node (lf 10403045515) (lf 136347495596037) (lf 10403045515) (lf 10403045515)) (node (lf 131404458745999) (lf 1116992771199762486) (lf 131404458745999) (lf 131404458745999)) (node (lf 48933972369477) (lf 675616916227932172) (lf 48933972369477) (lf 48933972369477)) (node (lf 14093884496544365527102) (lf 7969822198936891752496) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1253401) (lf 1144052852877934716) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 9371873843126332932172) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053766861) (lf 7969786151448175050766) (lf 139103053766861) (lf 139103053766861)) (lf 3440943)) (node (node (lf 12819062935) (lf 6863008546213539004462) (lf 12819062935) (lf 12819062935)) (node (lf 499769) (lf 1117010363385823316) (lf 499769) (lf 499769)) (node (lf 57731273498697) (lf 8560226080294565445652) (lf 57731273498697) (lf 57731273498697)) (lf 3506535)) (node (node (lf 12416589993) (lf 9371765743541136310324) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 9371972933313251541088) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 6789194540624220913696) (lf 16040911055) (lf 16040911055)) (lf 981880385204600878))))) (node (node (node (node (node (lf 155659) (lf 1144009971319816197) (lf 155659) (lf 155659)) (node (lf 3020251171) (lf 9150422829054728552500) (lf 3020251171) (lf 3020251171)) (node (lf 100344827939109294114947084) (lf 1135030259722092640) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712428351662) (lf 7969786161343779700768) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1155085) (lf 1035945571099918422) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 9150548930943806783542) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726246480931749908) (lf 7010456379322219577356) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1040509) (lf 7969840213335401267248) (lf 1040509) (lf 1040509))) (node (node (lf 2214797333) (lf 783720900679024684) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559979) (lf 1135019264605585484) (lf 105016045559979) (lf 105016045559979)) (node (lf 138553297944780) (lf 7305739393590442262542) (lf 138553297944780) (lf 138553297944780)) (lf 3375413)) (node (node (lf 104464343318678) (lf 9297978763947629002798) (lf 104464343318678) (lf 104464343318678)) (node (lf 466977) (lf 1035947767908483156) (lf 466977) (lf 466977)) (node (lf 62129454227529) (lf 6789122477532624715798) (lf 62129454227529) (lf 62129454227529)) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 963870384875814966) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 963869283820683316) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 9298276032309361573990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121131109) (lf 846764697184600096) (lf 8121131109) (lf 8121131109))) (node (node (lf 1187857) (lf 1026943869403299936) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 9298276005921082507318) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 6936768482219049484300) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 8117540266714912718896) (lf 3227907) (lf 3227907))) (node (node (lf 7969822190145161576596) (lf 9371783753541599313964) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107771) (lf 9150621000632472748108) (lf 8389107771) (lf 8389107771)) (node (lf 6510338141) (lf 7674539170375017906196) (lf 6510338141) (lf 6510338141)) (lf 3522875)) (node (node (lf 55528894341157) (lf 8486430111093989425198) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 138546787516500) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 891795195900248086) (lf 909411) (lf 909411)) (lf 3187075))) (node (node (node (lf 1368199) (lf 1116994970222804997) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 9371981916323250487348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071971074416656582) (lf 846773493613166640) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1892567) (lf 990879885260718112) (lf 1892567) (lf 1892567))) (node (node (lf 11879456909) (lf 1144039658134208517) (lf 11879456909) (lf 11879456909)) (node (lf 103915996881045) (lf 8265105217603160948794) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 7969840193544191967244) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 7674701321951836094524) (lf 3260687) (lf 3260687))) (node (node (lf 1812111373) (lf 963864885774172204) (lf 1812111373) (lf 1812111373)) (node (lf 138551150149804) (lf 8265105228598277226574) (lf 138551150149804) (lf 138551150149804)) (node (lf 123709823844512) (lf 6789194534027151147028) (lf 123709823844512) (lf 123709823844512)) (lf 3375445)) (node (node (lf 88859811084653856798556166) (lf 981880383795314734) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 9371972927815693402198) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 7231916395095520575514) (lf 7584194661) (lf 7584194661)) (lf 783720902222528556))) (node (node (node (lf 1646737) (lf 1035941170838618117) (lf 1646737) (lf 1646737)) (node (lf 105015240155307) (lf 8265060179407863906358) (lf 105015240155307) (lf 105015240155307)) (node (lf 123709085573321) (lf 6493920523659648335884) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007675) (lf 7674701309857208188966) (lf 1007675) (lf 1007675))) (node (node (lf 83572884127876) (lf 139646433361927) (lf 83572884127876) (lf 83572884127876)) (node (lf 8120639543) (lf 1116994970223247418) (lf 8120639543) (lf 8120639543)) (node (lf 6241869909) (lf 990868890144440332) (lf 6241869909) (lf 6241869909)) (node (lf 3227943) (lf 1044953867785846872) (lf 3227943) (lf 3227943))) (node (node (lf 10478164998020239933460) (lf 9371981911925203976236) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 17114325179) (lf 9150621001731984375886) (lf 17114325179) (lf 17114325179)) (node (lf 129757943210148) (lf 8117414150532183326740) (lf 129757943210148) (lf 129757943210148)) (lf 3539291)) (node (node (lf 7046766629) (lf 9372062977818008420398) (lf 7046766629) (lf 7046766629)) (node (lf 6107521091) (lf 9150621008329054142554) (lf 6107521091) (lf 6107521091)) (node (lf 1957999) (lf 6125057710773940551712) (lf 1957999) (lf 1957999)) (lf 94565516541959)))) (node (node (node (node (lf 1138821) (lf 918833285130780677) (lf 1138821) (lf 1138821)) (node (lf 3154468875) (lf 9150503893848021368884) (lf 3154468875) (lf 3154468875)) (node (lf 121509793849485) (lf 9372081019704308629600) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584161841) (lf 6936804522011184791584) (lf 7584161841) (lf 7584161841))) (node (node (lf 918828891447050372) (lf 1026940568519524357) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695688749) (lf 981884781841825846) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775720983) (lf 693631314737446924) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040497) (lf 7674701315354766327856) (lf 1040497) (lf 1040497))) (node (node (lf 5972959257) (lf 8043591158634331406380) (lf 5972959257) (lf 5972959257)) (node (lf 104466222637210) (lf 9298122895628379537484) (lf 104466222637210) (lf 104466222637210)) (node (lf 69825498701915) (lf 855762000834707470) (lf 69825498701915) (lf 69825498701915)) (lf 3522869)) (node (node (lf 1318945) (lf 8264979110216524578862) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1144034160575987796) (lf 13356277955) (lf 13356277955)) (node (lf 136904835916005) (lf 6936723451720333836310) (lf 136904835916005) (lf 136904835916005)) (lf 3375473))) (node (node (node (lf 565253) (lf 1035927976698888197) (lf 565253) (lf 565253)) (node (lf 90671650296583557193433100) (lf 8265123228703135580212) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232238784527) (lf 1144050653250650224) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389566549) (lf 855771896439357472) (lf 8389566549) (lf 8389566549))) (node (node (lf 5435957263) (lf 123154362925152) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 918836586081779770) (lf 1482805) (lf 1482805)) (node (lf 103972048137830297449857048) (lf 8117360102938608271372) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3482023) (lf 1044931877553291312) (lf 3482023) (lf 3482023))) (node (node (lf 6107389979) (lf 9371864818334892130348) (lf 6107389979) (lf 6107389979)) (node (lf 1024061) (lf 1144026463994773580) (lf 1024061) (lf 1024061)) (node (lf 6510338129) (lf 6051252713483388846100) (lf 6510338129) (lf 6510338129)) (lf 3547567)) (node (node (lf 125906229436579) (lf 9371873826633658515502) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 1144052852273938516) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 6051252716781923729434) (lf 811051) (lf 811051)) (lf 3441021))) (node (node (node (lf 598021) (lf 1026932871938015237) (lf 598021) (lf 598021)) (node (lf 8707709974640019669132) (lf 9298276004821570879540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416623758) (lf 855785090914435128) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121032793) (lf 6936768495413189017636) (lf 8121032793) (lf 8121032793))) (node (node (lf 14027202705) (lf 126452763590758) (lf 14027202705) (lf 14027202705)) (node (lf 101167217803412) (lf 8265123232001670463546) (lf 101167217803412) (lf 101167217803412)) (node (lf 104576584825608357357895706) (lf 7969849200743446724620) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293463) (lf 936852082894962748) (lf 3293463) (lf 3293463))) (node (node (lf 6241345549) (lf 8265123224305089069100) (lf 6241345549) (lf 6241345549)) (node (lf 8523341883) (lf 9371909873022863589454) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 7674638249566820237332) (lf 827491) (lf 827491)) (lf 3539285)) (node (node (lf 127005338427555) (lf 1008901981559586862) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 1117010363386036310) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 8560081968405024210970) (lf 8389501029) (lf 8389501029)) (lf 918828887084204039))) (node (node (node (lf 7379454317793767374980) (lf 113258758275150) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131404458762415) (lf 927841584434233398) (lf 131404458762415) (lf 131404458762415)) (node (lf 941365585509941392) (lf 7674512144379207122956) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980476124) (lf 891803991993270310) (lf 16980476124) (lf 16980476124))) (node (node (lf 1237015) (lf 1135043454599921784) (lf 1237015) (lf 1237015)) (node (lf 136901614280857) (lf 9372062984415078187066) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510321741) (lf 675618015739559950) (lf 6510321741) (lf 6510321741)) (lf 3391789)) (node (node (lf 10805797015) (lf 9298276000423524368428) (lf 10805797015) (lf 10805797015)) (node (lf 4228325425) (lf 9298276019115222040654) (lf 4228325425) (lf 4228325425)) (node (lf 13208364209366475784230) (lf 8117423157731438084116) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3375461)) (node (node (lf 11342766245) (lf 819754093865517108) (lf 11342766245) (lf 11342766245)) (node (lf 14698537163) (lf 1135026961187209306) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 7969732118148251156512) (lf 7584210991) (lf 7584210991)) (lf 1135001673023848492)))) (node (node (node (node (lf 1335431) (lf 1035926877187244037) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 9371873829932193398836) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 1117018059967430756) (lf 121510062301325) (lf 121510062301325)) (node (lf 958563) (lf 7969822190140798730272) (lf 958563) (lf 958563))) (node (node (lf 9961593089371192508422) (lf 119854284357639) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318524526761) (lf 1008906379606097974) (lf 97318524526761) (lf 97318524526761)) (node (lf 12617996332616565440534) (lf 7010483400919983849484) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1024121) (lf 7674728336952530599984) (lf 1024121) (lf 1024121))) (node (node (lf 12416393367) (lf 8264961094718503436332) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 9298140910026889052236) (lf 1548349) (lf 1548349)) (node (lf 52232909938767) (lf 6789077440436839301140) (lf 52232909938767) (lf 52232909938767)) (lf 3473719)) (node (node (lf 15100813465) (lf 8043699246124900122670) (lf 15100813465) (lf 15100813465)) (node (lf 46734412128323) (lf 1035953265466703956) (lf 46734412128323) (lf 46734412128323)) (node (lf 1049465172316979368) (lf 7674638250666331865110) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391859))) (node (node (node (lf 1613957) (lf 1116992772072472630) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307602444) (lf 8412724202890844700724) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644899552838074382) (lf 828739303894351884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852433461) (lf 891800693458386976) (lf 7852433461) (lf 7852433461))) (node (node (lf 3288604689) (lf 1144037459110920199) (lf 3288604689) (lf 3288604689)) (node (lf 33538661720085) (lf 927843785336537146) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930377) (lf 7010591487311040937996) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 7674701319752812838968) (lf 3178761) (lf 3178761))) (node (node (lf 12550627467) (lf 9371873825534146887724) (lf 12550627467) (lf 12550627467)) (node (lf 8389107757) (lf 963883575726997582) (lf 8389107757) (lf 8389107757)) (node (lf 6510288977) (lf 7010483405318030360596) (lf 6510288977) (lf 6510288977)) (lf 3457357)) (node (node (lf 6641602578041397330052) (lf 1135002771931168814) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489772093574) (lf 9150566962934502342742) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 7010483408616565243930) (lf 1958125) (lf 1958125)) (lf 3359103))) (node (node (node (lf 1384583) (lf 112157702848519) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 7896044233139708969014) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434573) (lf 990893081346408504) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712016089) (lf 6789194543922755797030) (lf 16712016089) (lf 16712016089))) (node (node (lf 3422773267) (lf 1135033558256893957) (lf 3422773267) (lf 3422773267)) (node (lf 31339772698647) (lf 1008908578629353530) (lf 31339772698647) (lf 31339772698647)) (node (lf 14765744330) (lf 8117450174931155845132) (lf 14765744330) (lf 14765744330)) (node (lf 3473693) (lf 936853182406590526) (lf 3473693) (lf 3473693))) (node (node (lf 6241394709) (lf 8486511174787770613804) (lf 6241394709) (lf 6241394709)) (node (lf 34638576148527) (lf 9298140911126400680014) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731139018789) (lf 6936804515414115024916) (lf 57731139018789) (lf 57731139018789)) (lf 3178841)) (node (node (lf 8486322024707362447494) (lf 9371972905825460846638) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638012101) (lf 9372062999808240975958) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 8117414153830718210074) (lf 8389500973) (lf 8389500973)) (lf 981879282806915077))) (node (node (node (lf 10403029131) (lf 126450682986501) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904783) (lf 963870381587464246) (lf 105015105904783) (lf 105015105904783)) (node (lf 5839167571) (lf 8559955859918876213260) (lf 5839167571) (lf 5839167571)) (node (lf 139104060407996) (lf 7010591507102250238000) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 14429659287) (lf 1144052852273938437) (lf 14429659287) (lf 14429659287)) (node (lf 1116994424628641944) (lf 8043708269816829296716) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8389369933) (lf 720654012013346830) (lf 8389369933) (lf 8389369933)) (lf 3522861)) (node (node (lf 12819112087) (lf 8043591159733843034158) (lf 12819112087) (lf 12819112087)) (node (lf 516145) (lf 1008923970718318676) (lf 516145) (lf 516145)) (node (lf 1908841) (lf 8560172037099036901396) (lf 1908841) (lf 1908841)) (lf 3408231)) (node (node (lf 11879653541) (lf 8486322028001467220020) (lf 11879653541) (lf 11879653541)) (node (lf 8043708269824413548682) (lf 9372081016405773746266) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735119) (lf 7969741125347505913888) (lf 8523735119) (lf 8523735119)) (lf 95663149137925)))) (node (node (node (node (lf 1597579) (lf 1144013269854748677) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 1116991671688134708) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 9372081021903331885156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 7010609512704666730528) (lf 811059) (lf 811059))) (node (node (lf 13892722831) (lf 1117012563415990362) (lf 13892722831) (lf 13892722831)) (node (lf 797232803100295312) (lf 1026920778115612726) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761685827734) (lf 720652912501719052) (lf 118761685827734) (lf 118761685827734)) (node (lf 8121098337) (lf 8560181059691454447664) (lf 8121098337) (lf 8121098337))) (node (node (lf 14563877013) (lf 8043618180232095678508) (lf 14563877013) (lf 14563877013)) (node (lf 8389107771) (lf 9371954907919625748556) (lf 8389107771) (lf 8389107771)) (node (lf 12913288357932669026382) (lf 6789095454835348815892) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3391803)) (node (node (lf 11208532131) (lf 9371864819434403758126) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 1117019159478976596) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893027) (lf 7010609507207108591638) (lf 893027) (lf 893027)) (lf 3539315))) (node (node (node (lf 319495) (lf 981886979388424197) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 9371954894725486215220) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858267791) (lf 846758100450377748) (lf 114912858267791) (lf 114912858267791)) (node (lf 2039991) (lf 8560226086891635212320) (lf 2039991) (lf 2039991))) (node (node (lf 10805715087) (lf 125353251962980) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593222676) (lf 102262098264122) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1117015867454570648) (lf 828739303558807564) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3293449) (lf 936849883871707192) (lf 3293449) (lf 3293449))) (node (node (lf 2214813717) (lf 1116987273641623596) (lf 2214813717) (lf 2214813717)) (node (lf 139100905971885) (lf 113257214541902) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709890961569) (lf 720657310548230164) (lf 123709890961569) (lf 123709890961569)) (lf 3457359)) (node (node (lf 8412526040113757855876) (lf 963865985285799982) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286983) (lf 9150593984532266614870) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 720660609083113498) (lf 1958059) (lf 1958059)) (lf 3473791))) (node (node (node (lf 1384581) (lf 1117004866834595916) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 9150422830154240180278) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 6789041407241773760524) (lf 62128917192781) (lf 62128917192781)) (node (lf 136904768684216) (lf 8560081975002093977638) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1220629) (lf 138546787516421) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 9371972912422530613306) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 8117504218126684389388) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 972891875030270032) (lf 3195173) (lf 3195173))) (node (node (lf 4093812749) (lf 1026915280557473836) (lf 4093812749) (lf 4093812749)) (node (lf 105015911309487) (lf 9371954909019137376334) (lf 105015911309487) (lf 105015911309487)) (node (lf 107598678076771388835266596) (lf 8117396136133673811988) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391835)) (node (node (lf 3825541159) (lf 1116988373153480750) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 9371954915616207143002) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 936833391197290522) (lf 15906676909) (lf 15906676909)) (lf 1026915279751708679))) (node (node (node (lf 11476787339) (lf 136348368306260) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 1135007169977679926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 5903651734897633214476) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114710206) (lf 828759094768107568) (lf 17114710206) (lf 17114710206))) (node (node (lf 1677910037) (lf 6715398563727063498796) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 963882476215369804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218701) (lf 8117360104038119899150) (lf 139103322218701) (lf 139103322218701)) (lf 3457327)) (node (node (lf 12819062927) (lf 8043600166933097791534) (lf 12819062927) (lf 12819062927)) (node (lf 499761) (lf 1135024762163740756) (lf 499761) (lf 499761)) (node (lf 66528037642343) (lf 972858889681436692) (lf 66528037642343) (lf 66528037642343)) (lf 3539303)) (node (node (lf 15637815465) (lf 7896044232040197341236) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140365) (lf 1035951067114553440) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 6936768493214165762080) (lf 16040911023) (lf 16040911023)) (lf 1035923578652311557))))))
set_option maxRecDepth 524288 in
private def p23117 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1241dc43b380920eca1d8c04907610ede02483b69dd7012477541d7808e075a0dcc03503713bfe27e8efe811f00c4047408d80620232075c03301d5039e01980e6814b010c0524f1180663c4207dc04501f50246018809081d300cc07440ed806603b20dbc035036d06fe01a81be837700d40dd41bd806a06f21d0c03707410e7e01b839e874700dc1d143a5806e0e927eac6611fa91d1605d83bd877a1d127eec0810b85242e7ee82910526242a7eec9e1051a25aa766cecd1c4214dc7114ecd8a7614e47664fdb9fb6383c1c28dfe9fb70e1c1c48e749fb30e4c1d94fd78ba6069c1184fd58cca198c5fb4fd38092127a7e8c3850712386a7d2c1790a9538b61c38389194a05046e04d6f803e0fc47d24cd199a235bc0a98e2c9f5b048c0cd4b8d896e3eb2583cb8d160e139c58b4c8d827e054c64644b98972152a7e7cfcf02ae056c63a4fcf9b02054c6734fcd992e34dc0b08e2c9da7343c76b842d1da52e3627984e917191c762a885f5038615b235ac6b50e393d6e7ad825e8de71e4c3794fcb806600d41684fc99b6234c40a38c909de308347c74e31841a3bc211cc2390b8535ce23d851909991cfe3c9873e99ab35cc66a81531c613f1e6428c95028e36d2642c13f02a632127e1c1a71f853f167c98fbc9f87174c2a7863506520a9c172855b0ee70ae43b987930e153f06104831b1f1d3efe3b887a50de13ede1468fb69f7b0a9c17282da9f771bfc3914f139e26188a37cc7b90df13ee602d805f05353ede102825e8ef31de43d2873c9f6b1e4c3b94fb38be215aa35dc7a10d7601423a2c4630e8a01427d8c7710f4a1eba7d7c7570d931e9c3644fad897201ba7d5c77b0ec51e5e3d687970c453ea6021804908a12ec606980f2968f2d1c285850d0a1e2d3a5a3cb4716be145c5e14b478a32146c5a34b5196a214745d84fa7977614445ac45158a2614545a24fa5876a11427d1c34f069a27a27d0c34b15552ee615482ab13f51c563d2871496af18d43ccc7a50f32188a361c7a70d852d365ab8b4d17712d5e28c851d16ad29861a7835314c13e7e3bd87229f3b0d5c5554753892a1d4c2b548a786b20d6c4c348a5819a01ba36fc74709091af645288a700dd1ae602881a90dbe1ae2257c4af00a21af43ac47458d761e843a246e18f421b82465c8c9119601ba3b2c51908f613343b2876d0e4a1f0418085ab0cf92d3628d8b4c9f370c042698f998e4e1cbc3b347518f4a1d423a0c76d0e813e5e067806e9e3f199c09784e91e3d3e5639787269f271c5c3bdc7930ef53d3633383591e993e4614682609f1f199c1a58f4c9f1b11ec28584ca9f17033c23a806d05493d4e2a88f529f130ea42b54f0589de17640448f049f0f02241cc84089f0b0fa420e46d18f4e1b427c1c6bd00a11c6e3b5871a9f03366c1c28d9c9eff0d9433f46b58d6a1bb23c3c7870b693df627d86729ef7180433f4f7989f6135a7bbc32d1d113dd610e85c29ee708741b283148ebb028c22644bf843a0d9418644bb8f721d72150c4bb00d612fa14ec2a100ca0a727b8c3670cfd07260e482889edf0fc41f680268adf15442b74f2d87d23cb27b6c1f503de159a3c1c6b50f0616d23c2c5b504be1e143d686fa9ed71ce43b686f48d631ac43b2475f8f5a1d7a238c4710ebd3da619e85e304913d9e2f186749ecb3d643de47378f261cda7b1c4ff1dfd3d862e6845707c23d7e04484069e5b17947964f5d88f2138c265471f8bb6159a380c0a3043a0d8c14246af843a0a12355c13b09b910c62a8871f0e461aac35786fb0eee1e1c132856f086216d2359c6b30e013cfe3318f3e86f70dec16d4f5b8dfa3d663d287789eaf083412f4f55840a0a3c12f4f53875215ba3a9c77b0f261d4a79fc20506aa0a3433e8f3f04bd3d462da87630f261e1a7a7c36106193d3615582fc9e97083415583049e9311dc24a4f478996101c7a2c75d0f721cca7a1c6130c1a3aba7a0c75d0f721eaa37fc7930dfd3cfe37f87930f7d3cf60e885ff03a93cee02381d10bfe3c8235ec78d0d793ce601a81ef033e06ea79bc0cb033510f61e6843d08dd3cd6019811d00dd3c962b883d11e493cce2b985c29e63067c0dc4f2f80920e4c1f483b0842f011c10a821703a53cb610c85c29e5717f41f485c29bcf07740f18de69be33cac6fd81db1be13cae0f081e71bcd3c960238f2481cb036c0724f2981b604740724f2780ce01940298f2583aa00941da4f2380920f440374e3f8c1e184c71f47a9847e0a92045c03101151b7e3d486de9e4307bc023819f03a93c7e181862109a13c760d383310d593c6e2ed86709e330f6c0374f178b3e19ac3d58f158d6a1c743ca82fd0b5e188a2cfc59f0b4a188c17e8f138f321e943904f1181b203aa356c4f3073218cc044854f0abe1dc43568f0f8de21cd477985b308113c3603184bc9e1718142284f09826a04e40134f078f721c72238c6ab0f7511ae235806708e13c1622a83e1080d3bce2ec8ef29e07038c2424f018eba11e41cc86b50e8e1202136c18704da061277fc5e10ce93bf61ce80269df70fbc26b4ef98d22309277bc7bb1deb1eb438f4ef3811208d2778c2a905f93bbe1eb859a8e871b0c3d3874285eb0fbc26e42f385ea01a417947b78f721eda776c32d011205a2775c39307713ba603180690549165610682091211164e2c9806d0b29) (q (ReplayFast.packedGroup 6 0x63286ed0dd0625437e1f584f909b543762e084dca1b700840dd50d9867619c27c4c5511f11161e0f38586a1af3814714836f1c294356355813b0b820c52869c3eb09b9434609d82f4a19f0a4c11850cd832e12d42a550cb8f061bb2864c7710f113fe60cc8ff8a18f3ed43b147758e721dd20dfc1fb037d431615386c0a1870cfc78d50c1833e07427c2c4651f0942ce16882cb023a039a817c5790ab13be62ef902e884f3be45ff441f87d21814859441b884e16e420f440f8836103c2e150bf84420c4a85ec11b01cd42ee2ef85668e0b16ec2e084228dcb0f6c23a444f858a03a2224c449089d1b76020803d1b4d1ade35b870505291ae61aa834d06a2298a2c3c03f005a067435c81c70dca1b743548587035142e60678474a0af01a482b400b81e2002c0e241218242066a85bc2a303fa07fc32f50b58c060dac33f50b38bca40fa858c12309851ae601685810af21ae2857c06d00ca11ca856c0cb054601a40cd50ab818a3eb2854c06d0545429e25e863d0989429629e84bca14717742b350a18ae2165a84fc0db01cd4276208839ea1371b1c3b4509980ee023284bc64707654256031846e813301c404c5093870a3842848ce11070a3802847c07901920232846c1f90371422e051836ca11319943318bf4a10f11ec23b8b8ea10b4214528863717594216314862b144132161e58c84a107030414d50818aee197a83fc16d0db61d3a83ec11f01d941ee5e28f1d128d41e65d48b2f149a306478e896ca0ef02240b650758946038c23b8484a0e7031404850718bf219f2837c709057541b619d86710b760c4a835c63720d30b94153906781c60aea832c6910d4630ba831c69117e1418619b8fe58c5e3f9282fc69115d540ee2e8903aa0bb0aa482dc31905fd416618e832d1245415e03182a2a0ab0d7c10e831488130f8c204505381c6121a828c4bb0da5413e2f1833d0ce1412e8258c30a06f1a1c81b504d85ca0a9c16e504b8d0e1a4460350498bc619c2823c06301cd156e0d386350ab541162d98304a03b40743385043842a0932820c215050940fe10a85c2a07b11e4266503b8732157a81cc1b505a140de34e8c08a037406c33f50358bba1592199c6310bae0cca4ecc5f913b140ce09785a0866b18c419a50318baa19aa814c2ab205140be0da8566a05b070c12f4f939f260b6a199c3330cd51a562a887988d0340b434a8681181140b66178685180932362fd8c8ca05718943178ba4a0530a9c50250278b820932812c47b08f22dea811c2ab05fd40863878622a03f07cc0eb501d8b760c3280dc5bf061940660e189e0a02f048417b501580c611d2809c1b50bbe15a2808c31b04120c02807c6050b85403610c830c9e8f0fac7a3500b88ca13e42a450098db205a2803c6370f3140167da8558a0071d343d950018e6e1d2a7fdc62708f612947fd472989fe3f8219ac3350cd50e6e2518ede80a30e6c39480509fff176c3374ffd843a0a227fdc3991e2d3fe6234854a9fef08042cb4ff5850a0a1c10d81d49fe712543a887609fe308741864e318ba238c2762c6530c9e3b12773cee71d813c5e2718f170ed93fbe2328fed89fe15227f5c1b505953fa63dd875f0ed93f9e7a0866a9fcb175c3354fe38bb615927f0c5e10cdd3f7e27d866f1f6716e426b4f9b88ca0fa42234f8d87c613a42654f798c0619fa5d8c5e117613d761f78f789eab1cfc3b14f4b8bc219c2773c6511dcd3d1e27c84d69e7f11e478fc3e509953c5e24087490ec138c61cc85589ae7173c3354d6f841a0c1239ec73d0ea21252646c2050ee111262de8448990b0e3c1da4bb189fa19ba3b6c3e30ed910c62fd84308e8b01043a243bd80820ef23dcc6671f351eb63328f468f53198478b47a7802635ba3a9c5510ea51d961f18f1e8b43199c3b2459f8b42167a3d2c5f91e7d1ab62ec86ac8f43055c646479f82aa32123cec6671c611e6e01e8bb08f2b15447d947938cc635ca3c6c6651f191e1e2f78f548393086c0e4478186ae3d2a3b6c6651eb91cbe06387a88603199c18045598a9e15622b5c5510ad506a601681a8835700b40d5439b805e0e6a079c03d01e503c601e80f0812b00ec04a40998076026204bc03b012d026e01d809a838f00fc0e341c5807e07122b6c5510ad91bbe3d686ee8d831ee436047118f721c42374c78d0dd11b1e3c686c68d4f1e8435346e78f421b9a365c7a10d951c6639787188e1f1cbc38746f78e5e1bda36dc72f0db51d563b687548e9b1db43a647398eda1ce236cc76d0db11dc63c987868e131e9438447498f4a1d22398c7a50ee11ca639487308ed71dac3c047058ed61c12375c76b0dd51b8e3b586e28dcb1e9c37246238f3e188a3c5c79d0c451e263cd86228d831e5431145b58f1616d235fc7890b69014636080508d6f1afc02846a98d6e0142006c6a900191a9e353800c8e4f1c9c39787c30cf90bf633382fc860b199c18242ff8cce0bfa181c667060519ae330866a8cfb198c33e44cf8cca133a269c66509a5132e33284ca899b199426644d18cca13422adc54f0ab515762a7855c8abf153c2af4f1d8bb23c727ecc0491fb13dfe3018f7e9e7707bc79d4f3d808e3cf27b4c2191ed11c0630287009e6307bc7984f2980663ca2792c1f51e49039601980e483a3011c0e841d3808e074a0eac04703a90ed602483b48773) (ReplayFast.packedGroup 6 0x32a2664cd671992054c71251e98bb21dc28f3c15f02c2389208ec11d213d479610c83390625478e2bf8fc4a3c30ce480651df87ca134a8eec06500c60bda4fdc9fb149e0b9455349fb85ce27ea8edc465089947662c28c269b9735446e58147195d475e2a881c32311431e3198399218e475623c91d0a3a7374c70c8141197947461f184d0a39f01e404651cd82aa056463451ab865646aa2acc4e30ab1431e863855ea3970fa43ae51c9818e02428e3c5b70b7a10728e2c391074547060fe82f69f0b17847c245598c66171c2c2847907320f8c2ac90c709a146b619686aca357038c6ab46778cee0c4a7e6d1ad2382055c7e641af8bba15940d7856686bf0d7c7f851a3a34646ac1cf51c386c63fc27e6d1c1029636c2668ccd11f9a055c0ad8c6ca38334740a28d30a37f15dc0d18566a35b38246a8813f1b95315e62b91ad12d946de6af8dd3028e32f27c1d1b714a20b94554432986523e0a8dec0c922c546ee2bc8c2a9d3f340c2198e9e83ff07fc1524c5785260a344f14c5598ae315436051b989e6139c58c51b785d20b9c4fe51b588f213428d9c0450086062a8d8c0e3149946be5fa8b710a2e2f5a8d6c291121946ae8d1806d07ae06dc2b351a98b9a08ca7b6c66508f21e5a4fdc2e913f53bbe7b685671dde15a28d3c2f7059d469606082a49dfb028c0c441af835e3bf28d1c56921c606da8d0c36106291d76302875ca33f08741b18314a33b0f8c2da87711f2a1d8c3b244cf8d62133a8cdc7230e4a1bcc36c8233071205a2846c077011d06e60dc80db05a2423416641b9a16606e403481f901ce0b328ccc2db04be1bfc38b4a5594aa0d3c1a58a8094ab2b0c1a98a549eb717d41488f5aa32f027c22451958276437249fcb05011224fa8c8c3f309ad3d6e0e18f5b1e2d44fe2f1893ca253198c2fc820d06b61dc43918763060a188426850cb851e081486582328f6b1bdc3da4f178af21c725cbc585172d0eee2a8913e80a30eec02842eb82060baa567c05722511eb61e6847289930f8c3d6407380e61322562cacf15893b9e23c8f169d8b3b14773514b85564642452c045114944b6060912ca06f1a6c81b449b8232126a89ec123229544ee1ea913c889f04742274f898be63e2204cc0a90131418627a90608f3703fc3cd47818cce1e02397c1fd0e5d430603a913a83df07bc860511d8236427a79dc0bd2239067e0cf8f3a9e6300d479851938c0a028c144519184120d6417e518f82a6355a8c6c51b099d0a0610a8280a31711c433e449b893603ea8c4c7970e260b6a8c3c0c9012146161ec84c0a2d70c648b55183807a041435d51818aca06e2897c06d00ce0a920d4c19d03513f7606080a5225e3f7210fc21f04f63f728bfc5b9089945f6259849ea2f7031c8b15179819a066a8bbc0c9082e42628b8c54322e1456e08f915b01cd45d60ff9173819e0a928b8c0cd1f5945be06180a49e3307fc78c4083810a020c2e1516d819a11d28b5c2a9160e442415d48a5822a22928b4c3e108050a1e30185c284ff0a1c2df827e84c317bc13051678aa217a43c151659856192455546778b7619da8b0d161083940be2e3902ea2c701dc0454edd9a263b7c2168edca2c31794045841a8ea70ea42bc87529f07069c7274f2f82e6136a3accf830eb212b2367c449190a149479785fd0899025e35d86c5012d0bae17586cf01e1457e0348065033545760ce81c4a2b70054008811f07b201ba8acc3cf00dd448631e8f0c84a303248904247848e16ec12847438c760752231c74308c5455e011838ca2ab049417b509b87a20ed220cc41901191c6e062808a8a4b0e3c1e5839e8a3f0f5425e44c9815e10bc29284c9012e426c28f46cf8e361b3a8a9c5b908a1454603880a9012d453e03a80bd011945360fd8f228403080417c514b87b2150c261514981b644d28a3c011002a01ba8a2c00f002601ba8a1c0632283019c262513f8f2e1ddc2b7513d88320e7a1c6c63d0c760ed2028c041071a0142794c2c31e5101e603c807b0b8544ee05e808a888300c4062806e887710ec22085c2960f0c641a6879c888b0cfc7b34443960e13d427584f7160109a622184450b8508de13482710b8508be11785a5046d44e61e885711fb144de00f80a4a26b047c0734f0d80ce3c32899c1db033a06aa898c20103f2159a20ac41508dd44be03f826901493c660678f18a25b09ac0e9801d014942761e9909ca25701cc04a479f8f3e318c0a18c6a849f092412780c7011944a6021805305120a8a5cbc57f172d449e01a8031049d449608f84c4a247044c06c80e6a243105c046511fa20a039a88ec0750149446e39b8406a2332be43478afca22f15043375115971604bc5605113823603b2888c2ff02ce1b643924b99973215e45cf510f81e63ebc255510d81b603aa885c2e713e944267838706a20f1a2c58f510580360232881c3030b6613427e2c3510e3a070c7e250658d4a4192880c0e3175943fe08e80ec857318d42ab82b896a319e45a38b50a1fb1a3c56b50fb84020bc287cc06b00d2165a87bc7671f2a0bfa87ac68f181943ce1ed80cf08e52b3e28c850f158d2b165628513159d439e2db85bb05093ce679c90e721e3177c2b250ef8232126407d50ed879e1302875c3ef089943a60f981d4a1cf067c0db50e584420c32871c56903f61592870c0450086))) (q (ReplayFast.packedGroup 6 0x137c7ff4bf9864a08242e691ee9783171c147855b1f7e3f5a563c2a90412069c181910905792a6e0d383311a891b7e3148477094a1b0436f4a678146181451ec75d0b820a1251bc0930511282e2fd83e10f05280e1f2924293a7028c0c5424d8b7e09324abcf3b031124162f8856e8b5f1d9c3588f95060616bc3c5474783e244b22b2c9050aca413c93d45658aca1d1c3458ada8e8f159494f8ac7094a11dc4ab8a0305d21934150864505e6314462992408acb1a843458c090d2e1a84333864d253e0a844ab86290c8a0bcc88589d30aca0c641548bbd08ee129462886c10e0e48222b2c9050bc6255c885864d05e6199c150927f0c52282c4fa8a25055611dc2528c510f2e1b0427987a30e8e120432a8395073215dc2b28a3693a7255c885864d05e6199c1508629153628f45dc8bc1069611dc2528c511d721e643908b0713a50bfe88482fe92af241493d89178bc60cfc338490592ae4a644ab8905122e442c5fc8341062e49fc314868b147e2c7c54e82a720d2038c04484f30e161c1c38686f30e221b6492e816b02da2754094818f06f20b740778363030d255e4ab8905122e442c32682f317f20c5c93f864305421a845de8477094a314c6288a67011232ec8e490731cfa0e2470b4917922e255e3508958922f192c5fc890506820c5c5ff927f0c52191494a910709e61a2c51f8bc313aa038c23b84a524ba12143a686f4920b2fe418b86290d164a7c93d833b254230e4490891712ba2514173834b055611dc93b871305b642d432089050386255a61ccbf924f618a4350929f06764a8432682a124fe2ef458d8ad7152e11dc252808905ce48a461c91dd18a14a86350868b0c8a302294fc68b0d42190c604529d8276136252dc353069e296a94dc3d3088d40b6102828d20594a2e350928a97f32ffc8ca8bf8a5331a2c4ae52838c42121a93ec7b70dd949a658f8bfd1e3a28fa5fcc68b17f147768ee809097f31a8460486a124f6191456b8f1b0d4218a43338959152e2fe41558fc1253211dc3218bbc97ff1a2c5ff4a67a4fe18a4505926914cd2ffe3508bff1811499e2f1927c97ff499c5ff527d8a0219d2933d26724f6407619d836720391e162a885f503861e12933c68b251e49f4941929b24f649fc19f86a124cd4a6e93d927d0ce2178c78d86290cce19143508a9712b22f6c5fc82ab1f8211e494cc54f1e2549ce939929792b20a344e749d386d6274a94ac13b233d4a4e28d8f3ea3f70c743148479025e47ea93bc6671dea49da948c12f09ce1682947c6a1181149fe350927ea51b11c478f527fa4fe4a2e3458c08931f0d544c7407d8316061c03e80a4a5131a2c34b8c0ea50f3cec0c25285869e0d344ea429b83e20a6a7bac6031ee949fe350927f0d2e2ec460350a980ce42a293fd27f17ff1a843148a3917b60cac33284790c8a2a5c8348707218a15443208bfea5071a8451c920d17b549fe34b927f0d42301c56b92818bc2436293fc6450d4218a45ed8a9708f204bc18e91fb89ce47ea93ec6a115ad49ee34b86a1180d495692a8314a4f30d9c86a5277a4a61e5a210c3e9084149d61e983a4a41b0c74273812f08f218a4154920d241149ce1498291120949c68868312897f0cec25f51fb8cce0d2c15591fb244149be0af8c7ea4db0e54809526ba3ba04828a0cfad02464502934c2a7204241a2806c33d201949063148a0314b64314153832b0e0e4902933cb1b17b6256456b84f3025e481c3b187670de61b6c7ca9222a4cb1bdc3b3496592be15ec4b2503f8bc640fa931c5db0ad1480623c9200a4c300dc01a8568a2170ba488551fd88ee47f2201c7370805497e2a885f307ca1dc292ec205051a47b292dc079011d4966497828d133d1ea6155862f0f511d661b090d487930f243ac52578276437a92ac219068d47be8f78302a4a716bc30f82fc8f5311dc3d4525189ca40f28dac4e52369493e48e82e5122549360a38c9ca4970e648b4524981c620828e5c46523950c4610e83630621491e1b18efca48b0b041a152438bf61dc2920c2e520cd484609791f48dd33c1c25d8479025e4842366c1c50dd21b3291fc06d03a548f61d3856ea3eb11e48fa523b86a21e1a91cc20523d948de09490548f0f070c3c352358bd215fc2b65233805600bc243523182d60af438486d4a4070dc40b351d39f060bcc9018d5f0252444c07680eb23a6018c882400d8dd60032917c3ef09b548b622b9168a4570fbc3ae52298cce0aac7898fc0a44f04bc912c34d041a0c02904c2e92411488e18e820923da0c74044901106ea05a2910c34b20451dd63ba9214a43f0c741a6820d24314876240921b8e9a1e2a90cc12f240e485e7cc8300a42b138c20452138ebe3bd4908c4d1241f16cc180520da2061c1a905c60507de170a904c2a920cd01de03b813ca40f04bc8ea510389763c1c88152058036039a828d1d520a205aa6e9c13f1ba547ee8fd872109a216b43cc51c19dd24702901cdd3221a357a900d1fb23a91b8e371800ca3ff15dc77c51fd894a12128fdc6670ec21d9c3cc8f950b5e0c128fcc3d5073d475627191d4a3ef11e427391f587ca13428f5c4e307c647aa8edc3e923b50f5e2b483d70acd47ce8098ef907af0f5c1cf51f188ca108e1f48422a3df187c3b850c789c6431a8f6c0890bb208ca8f5cf5123a937166a58dc5028e) (q (ReplayFast.packedGroup 6 0x4b2e48b92c79ba2302a6b7c5f906aa19f2393c62106b61c9c6b74905920a1de421b52b985fa19141a58a98a4bb191454c51ef89ce47ba8fdc4a9181a128c5eb51dd863a0cbc5784fa7968e3e9a8d3c05f006a00cc02e91a6a3a7082490c50c59546167c57445d38a9e174a505c667141540862e0841c825b2bc40968aaa9f3f0c749124f6d89be40ea254c4a90ac9174e2e98c8c9e9b0f849594f13930a0d644c94f0f89ea13dc5824f038112335a501c20d14053ad623c839909c6121a759c6630bee0f843b887bf0cf91dd61cc8775112d3ac633182ab1e263d326e8c69b180931562bc8f88989b033c23747938a32462c3c94b998bda17bc4d74b97972e2e6260dc57f0af2306a2cbc06b00d2165c32f4c4b879e0ed2572c0cb0549132627484c895c70fbc95e4ae195c22b8c3478ae495c71a8431c8ae28993176404484c8988718dc7814c4189d640ea3cbc2a70c6e1e5a51ec0a30c0a03340658a3c8d970074010813c80171b2c373800a987b01c404a4c379e22061a3d1cf2318161a1c60643c187c61764044840707821022371cc9302c234ca23ec78b07321dd215cc2b90f45106604485d91e1d0ae615386ab083218a4169864d05e60b9c38986a30d42159415c8c371ffe0c5c8338707187a11f423c84e718a911f618b8c430dc6310419e847c98873d1c5f14c419e8e255261ec0e3062e474c2798ab316460cf4371892e986f0a9c18b84ff09f6419c3838bf10cca11e461e86c1222603b4075910d1882310c031801b0282023461b42b988321aac3518565054e0c5c31482e70aee193c15c84df09fe13ec07190670e1a1d34242848908f20e5458c8fe307322f8a15cc71308321aac35082b9067a2baa15cc6a112da1aac7ff864f08321a8c2b286a1054e0c5c1738c191e3a2cbc7a384810cca139c15c4c3d88f219940718cb9187a4082355c697259111f67a38ad48833106431482d30c9a0bcc17387130d2e2bc452982a70656038c65c8c4d1896355c383910d218a0c4c23c85c10d562fda20cc71308fa282420c83f905a6193417982e7209e244c8f3832d1f3d32e6195906688fb0a9c20c83f90c520b4c32682f305ce3c6c19580e3189a312c8338d570e0e41f488980ed01d644348628eb31c1e01ac031801b1ba211f40a083a5011a32e220cc2d30c9a0bcc7b6841914223d8c96544198c520b9c19582a701c63ad46268d571896419c83e911301da03ac88687071d66383c031801b1ba243140a0847d23ba10647584f6d89da15947b18f6ca3cf023c8468223062503a603180e8a3bb32d40a18c92a01f0874807503b88f6145c78f50058252467a7e7c06b0335102627484089f3f022465a47138d16167c3894f238d464a22779c32d24b938c60a991e6912f18cc81d478b8c6638c22adc5d30ab51dce791806f00861122389c6a117511b8e2e9855b034e1dca2cfc697025910c610681c30861154e7e78e471a7e058464f412d825a4b2a116cef11f3e08b2096c12d0aa63f7c32082e706961a8418e8c230aaa42d44f04555855647747784553825a1a2c96486a31fbe1592096c69723f64b1c8fd812d08ee4b443508643176904b618e91fb25a24ae431482ab0cce0b9c1a586a124ee2c4c38984f305b6401409690b50f1504b644b82ab0696167c33392b5041202247e087230e42466c3798799025604b477985530aaa1b8a968c68b23f61202967c6a117a14016314900488db0f6423650058a9e48741cc85d120094b363508b0a9edb1a8459747a38d4229323c5c9c70cab038c8b544818d422fc215cc4790c52153c7b6878b0d821e8c3a687070caa0ae424052b98d2e4ae4965c6a30ac94ae696590b50e524ae47a392c6a573190423c92b8a5971ca434592c98d4230c295cc34b0c520aac33382e70d424ae2963c6a117dd1e063c089e8a58b139c5fb509580d6425288dc45322354b0e23c84771775314e3bd8c52a4c3176c930443188621e02960c089126d4afe031846c87eb423404783f509b94af60518f0aa577083417e52b993c2475c61152b5a56a254295bc955122e28d295ac91714614aa62e092a687430c74954438f871e0e82822cef50ebe4112899c09f01a1443e082910e88bb117421a46e3805a1b8c899505b825e416a822d04509a54ace2a785d10cce17e41068770a5630db40c44fe99fd219f2946d29f0a364a32957c56517214a9e30292a6a55b3e543e187250d6211ec28c867d0b52134a955c57f1f114aa60979022a54f028c1414a419ffe2902952c12f23a313a48e84d459a8a1c8a802c7890c9e4012951d2770f754a862fb8a12a423139c908529f8bee146c33e52998bee147433e52698bf249a293fc215050540268048724a4f7151c8c28548a4d317dc4d652438942152a90ec54f07324872089c11301f549061988205051e47b291ac20d064a022414782fd0d6a46a26adc4571ab54826302903e8577038c19182baa3fb18a48fe50b385a2036c85951ef81c636028f4c5eb0bee2d6a212c03700621092837d06f0f5d47760e187210e2a0b6a896d26912b9441e07186c1220d442e2bf87811f3e1c723d4c4f5064e1ea2340c64d0d261a02505c20d141544262d3867ca20f1c1c15d4fd78cce08246a2c3e123d1314e8ff871c845b070c91a42298c3e08a4116877098a30cec18685bb21b130e6041813c97ff) (ReplayFast.packedGroup 6 0x2b5c4b4c63912d128de779896a93bf4abc13149698d46098a359d2790c861acc56492790a222b5c4adcfdf15d2237631c877f8d2e098a38cd0d515d51ace33f85bd0c02137409d8ab6887b0f3421e846f0872170a301c04922b10dee2fd82ab0696070c7a987770efe3bd435987191de20dec7ab44258b8216ec212426384c6180c573832706ce4192131c60315ce098c86a8bec8f1b0c9404490092021180e193831f20c912fe1a58ed8863f098c5f68645216a190455089df184212fc56c8b071f820c7c46e44bf86ae070c2fa82ab0e461c8437f87151eae0e1416d435f8552416a131c32720ca0c9c524835f0c8a2a841318ae7025e0e8439286b10c05098e131878d097e2b9a301c32709c2180a3c6c32709c204bc18e92250e4a1ac4301d03d17490d7e30189df06a20d7a301c96915ce0d243208c210c862f3c10e8603064e13844ad8b690be60ea43c68bfb038228da3c6c3e50f1a3eac7a94a498a16190c5e744bf86ce12fa4b4c34b06bd23765248969122e30b246dc4e72525098e7bf89de84bb098c2d5825c85973c8480f82ca875f0a9c31b82e523110d7e3228aa0866317d4708432784be0cc4573832717da04bc18e835f0d0e30b41d787250d621b6446d84e71749236e1938bed025e46345b488db1656481c5d248db89fe17848f8808702d2063c7f743af869e41748088a49122e25a21afc33115ce0c741938bed025e199461786450c822a846108643055648845e787210e4a11ec358869523a22cac394902b18590cc61d78331234208644b4836106be277c3228c2f064e2fb414e8355051a3a5428c864b179d0ebe1988645185e302c1af89df06620d843228c2f06aa40344b4829d065a0a34741833b14922e9488680e31a950d7e198905502520d7c18b83610c8a30bc1938bed11ba236c3438c2d201a0cec4b48a49075e2da428d8a990ece1b6c5d2910d09ce038c0b58089165613fc8f74a99864e2fb48fb8ba4875f4154099821d06c21c048c981cd03963dbc15280cf0eb90cc61d78331216a30ba198c331181519d61e6846e86630ebc1b18aa1064e2fb4628900d149225a4153833105e60d4c1728c4f174a10c633284790c6e441a1d7c4310d0e30b44ef8aa106ba17e41938bed0cca19d426f84ff174a2cac23c8fe907c64a3428c8b69179e30144b4829d051a08142ec87851de6022461086ed0bfa0ebc3c18a99011e30d2602cba51542245c19e821914920bcc93882e5235519d64ef8fff182e1ca45958c050cea25a2602c5d1064e2fb41f1854f0cca16d610285b50dee3bca58ec637197110c6617836718090cde2eb83370cd50c9e21884fb185a0c9c93c8b1c864f10c427d8c2d15ce0c9c343843109f630b427c8b2b0baa40ac26f866b0f563c1c56c8c2e980b12fc61746758bc60cf433a4431886230bc6028bb11815301659584d9027246445d28c05185a3ffc33783a30bc6023c2798fff0cde305c2f183991e0625a2605c687185930162188b1c980313cc044808f19cd10c67ef8c2d09ae0fac59585d507de2da42de86610cfe19043228c2109b22a84094834906d649e44ef843115cd2fee1f2903b1eaa10da5eec15319812c763438c2e95b3191493c8aa115ce42d477889de860b146423d92ad208a0c143dd89d18b5619f24adcf73025208743218bcf0c8a190493c870123262fb44e8847b083e256c5958a3b8f5612ec8e849d183e2274479382a493a309ac0f891730891256e8f082191e5a29241868b2b067a4b2c61644bf8c8a2a843218bcf0c82308433f8f790bce18044ef8b6906a2070c7a9877f0d661c647de8a4923c23edc4b4440b88f6477a12fd2d7180a43d485a89d1180a0a442f784bf15b208342058a3b160e1c8c37f825f0c8230040e1925c8817301485a89d11ba2302c2058bdd097e2b645d88917163a256c79b9234977f0f341da4b9387c24acc3df440b88164b525aec479200d2a661f880a108a116a61a7851908f60c7409784d3255a483a205c4bf15b216a44ad8dd11816245c51d82a90816199c3218bbf08f64b4c3228a990c8242d41728c0123ae27422d4c4bf15b2102c2d485ad172611e4914925c8b532d7425f8ad90412199c60285cd0b521dc43918fc124b916a62a885a896bb30142f485a98c823002205c6191ba2302c60686b1097e2b645c986370c6628ec5fd831d025e47dc2738b5d09a216cc2d4840b2186256a205c601097e2b6433f86411802191454c836b13a20a3470844058816168c2024c0da58e301487a8725097e2b646068a3b160e42d44e84c0d981a1c9425f8ad9122e256c104831b2571303681c8c0d097e2b6479bc2ab24b91afe2a785d107c21afa708c3571de2070c7dd825e8443088418a44bfa5aa12fc6abc367196f0c542df8f70897f40e46068367207230343228a991ba2302c6ab895b065a4b5c6028293097e3a0c19d8a3b05e60b9473b44bfa07230343228a991ba2302c96b8d57053a45ec77491c1097e039479b8a3b05ca32dc6ac81531c211e16102828d0f094b5e96992d5a0723032969d2d313a2180c1a4867e9ea717cc7a952d386aa30341a8925ca31b0f948c652d18c6e038c15e52cb89ee175419a4d579aae0cf496350398d1e30126abd2cb14762e4c0718219062644349658a3b04320cac7a78a9905e60b946ab4feb8672479481c811d1fd5)))) (q (q (ReplayFast.packedGroup 6 0x1a3c470809d0d1e1a440e78729115909e61c382be839f498404e868f04f600cc008800f006e0a2445f885507320b7c3f28279039e245c2f1881b0cde038c27d8895027a04bc69242df84f6027434788550512016c02f8225054a089e93088bf073200c401b8f1d09e60cb404486ad1036330c66b8cab067613ec1bb82271086486444a429b8bb23e1a13dc27b10f50a2634888ac84f71a3c04e42799086073c3f2426b8a9e2d5a10fcd3b1936051c6dd4217842e20741728836842f0b9c174880a813b085c31c809c834f43dc26640c19a7a49346de409d910609ac04e9249034e1fc406085e311ca0cf413a88a30cde4984464805d00b613ec27e88b50336065410f42759092498446480330022003c01b84c7025e04f4692839910c21a9439488b4834f220c92492611192208402e805b006600d40d38f1d10c21ca445a819b032a34ba135c88300b600c401b805f013a498448b88c90fe2239415286a5052622d43948861048b0e640448caa843f239445a805b006e018443084750732117c7194217a16a23cc35088e483a731ac69a81411a4107460868d5c839f0cf406041a18d3623e2060c2150bc6449a04ecc2f11f101fe02380430b8216f41444039807e00ec36e8d9119de00e40d0809d18fa07440e785dd1e62074c6c68dad0182366c11587e70fbe01fc2ab8da908263692060c0c10535073e01d8cef0dba073c6d480c322b1073e0e78dad00fe085a0e7c1cf03a2027463e81a1007200ec677803f1b2207d42b085631b4a36341fe87cf0456420c6cd421783a2027463e87e70112215a0e7c1d1013a31f401f8d910dba3cc40e98d8d1b5a01fc46088570aae073c1c78da483a3027463e8039007e364436e85e50bbe074c6d681d1079a073c6d4807f10ad074601c85df0bca00ec67786dd071e36940e88da90186454a0e8c6dd007e364401c85df03a636b42f2809d18fa01fc1fe8856813b068401c803b19de00fc6c886dd1e7610fc6d481d10bca09142ef8d8d03a636b403f809d1181074e0fa83d12141074601d90c119dd073e1e683cb1b520ff46d241a1807633bc01f8d9104f2368c13583771b3502762ab8da501030f2c1c74039807633bc01c809d007633bc01c80c31b5202f463e80c11b36019401f8d910dba02040e881d703de06842b88d8d049636b4115807f0fcd020601d8cef007202fc6c580c11b3600fc6c8808105be0e0c6ce4081807633bc01c80bf1b1603046cd83751b4501fe10b86111b3500e636e803f1b2215d436e803f1b2200e401d8cef00fe09a40d081d303e207cc7c0407f814a007c00e807f01023ccc91f83b2807300ec677803f1b221b7413a826b04f209ec10f82691b36368c2e191391b5a183c36e839307be00e43e2886d0ae60eb47758649039e1904419802711ce0d6442287478266467a1d6c03b007e01041d6864311a2239c2f989048ae715d47ec4217807633bc01f8d910dba03040f8826b053e45ec3a38217007e364401d8cef04d61b748bd85731fba10fc3068da8a2f700fc6c8803b19de09ac0f880c1053e1b742f2860d1b5245661e69153887e11ba89bc0c3079a10fc89b83b28e8f09ac13487470ae63f72869c4a108a61512284c50921a6140a366c53f033503c636680f0a21f124c5bf4b5181aa443a243c477090d145628a8b50a29b046c8bc5107a40a022a58bc417230d13c627784f1162d12ae25584a9095944061a9898292fb0d4c4be50f58af615e413150c38086011c144506f8b92173c60c50698e262dc2832c1f503a904b60968baea0b701ac03682f0a08b2ff42bc8c0895032b0c5408713175938460fe91728d0338442918680a07b184c6184c0fa06e303a065c0cb0241330681b8cc0a07329b45848b330b3e2aca815c69712e1401e965899e9f7746ec60f4fb797022d0c28b8b8e9f574a3c12f4f918d16097a7b9cf2d12b13d568d88ba8978308145e04f37a2022942796c6a30d4a098a791ca51148615ec5234f0994a6038c5d74e119c224b246194e118d361a5c19347a39aa619ec6a546819c221a043d192889c23384412f47a38d3e30c2355c7a30a463c2434586aa9e133c2434d83269e1330cc34783268f471e8c3488f231c231a746194223844604dc8d04dd18dde1bea660cc0f0d4a30c265cc6a514990c3e92a830e989f16dc8bf4c2f8d362392616c2a30495159e2c7856698430a341498800982f150c24f4c0da0de19aa605c5b722a53016232844897f718041f4845097db163c5704447879e0f642234bbf8eba2efc95e4ba5a3223c2426c4b07806a453256ccad90a2614645ed4ad9977a143c5da4a49840a3e4238cc3531f791ace3598a490e322b645838ba517a214748688b6a890b123c2424bcf8732330a5d2cb6902762e94289851d05ea2d6a5d2c69117792da627d929c960f30c409d90d521ba0d841b18ba9062e0cf419d8aa513c625b4526863720d21c2c3798ef317622cba56ccad9160e30c2595c2b917512c1e7ef863d04c61a8c6044ae78d16098a56cc68b154318f4131486b90de21ac0134a9981122cba38cca490d6604ec343871906c20d8c86e8aa513c640dc92b8b2f175218bc2ea831709ee19ac3d887af0de61c24779896d0672293415382e51971292652486b315d61a1c5744a499fbe2b5c359905e92b718f43bf46b38d660d9c4ad86b306ce) (q (ReplayFast.packedGroup 6 0xc0e18184e710ed0c0e18185a3065a1f822d1c73d11ae0c0c48b832b102d0c0e014802b0ffe16942d1882f15c204bc0b586d309763c1c2688621060520be3ff88330fc21764428873d11ae1ca4454882f102e00a4015887708f218dc919819520fd20ce39e904f11ad20c636a84790e9248ca417c7ff0b8a1cf486c88d68fff1cf446b87ff10ee18cc45d85db0c362b8431b90d9102d186e30d8619005200ac097816b22061b4a3ffc02900561ffc0b586d50e9221dc410c47924651ffe0978ae10ffe219c40d88d9103b18047b8481b8d1e23323ffc129025e2b8440d88d9103a20bc82a864b0ffe22141aa847b251920761a9928d08f221da40dc81b2076190c442481b8e7a235c014802f00561d8c3b387370db610240b68851032a1ca4454473d8d362332316c02d005e157e316855e8c070ea42f9851707ca11ec39e8434801f003c3014815801e2e923b9c00f0ee506be00781ae9017003c4524809801e3c62402c00f171910060078f6e804f003c013406f801e01ba1fdc5f90f250eb61fd83ad1d420ff474c43ad88020eb21fdccaf195a0fec6554801838607d21fbcf1306ba0d6c52f4085810a0fda3fec62d1ae507d67a98f652531075e0eb901f03ea197a25cc19709711fe600783d91f2d1de62f78778848b0f1412247f38cca2d723f8c5d124951fbe2918fa68fdb1994501462789ea4b12278c4ed0c4d109622b842489c3138427847278bf21c9a3bac6331d6911f62e8847c8c6b17443ba43c189d20f0215dc63705750c8619086348fcf174486341a1879e06823f2c1db22b91f7e27f8f848fbb17ac5cc47d9815230f201cc03d00711f3e196919a8f8b18cc90e479b8cce2fe23bcc5cd21951d2e33291ea8e3313a4828445d8bda117215dc2a905751ba631b90668c6b18d456346dd8b9a433a35ec4e70dd11aa61a88f5a80a300bc0284699808e2b3a1d0c34b07411a0e2e5922c848b14a4122465594a23cdc4b88a9b1839189e31b90748bcb1a44457459d8d0622c22ccc69911f9112e2db85b9089515ee2488edc8ae7369c2168da88ae3047c89285618c7a12f22abc89f09d623ba227c1f9058a436c2274555805202a435444ab80ce01942cd44998bda0ea42bf856b0ef210d2244c0a30c0a0d8c7fe4483a1be453a212c3e10bda10d212cc25904ae39aa12accff19f2095468642318b9a081414782308807007c011813c8727041407943318af20ca631d8ae0863f122430c848285f30e847cc91d0848b042c24784ab1f5e1e6a113c3932135068624c90ef00460ed204ec62f09ca3f9c8da405f840a0c948f686b51de1017631c826280b70a4474b400f844e016c472800f0341016e007803311c218e435088ec806718e40194035856a37a2019c69b0efd00c623d84d0801f027402d805f054600cc007809d006a00c4610805d06523f2c12240618d4218e412f405d801e498402e805b00be018435e86a5117d091640a86a5103500c60198031006a091c3f2800f006600c401a82470d4a1f62019c2450c7200ca144c34b0aa909d60a9813f190100ce01982450c8a469a019c275006509ee33785e3068109d63228244842f0834198403380660a24122821710860c7c418859f10f5085e00780378d423cb412f4033848a1914007805d00b6066c04e833d1f72017c14482f924c219a40188035006e018413a8599042e0c9c0198dfd1bd6324c709822b0aae09ea019c05f00ba0a2417c809d067a3ee410b8389006600c46a3815319490c9e70e83891d010a2631c824484eb1904122c227001e22d435288e48023070c7a9400f801e089c0088639110500461228729044e027402d805f0512202443088e50022089c144832709f6228c4728917209e492413a4327844e0274144880911ca0914394886100b6017c33785e300231fc414f828f00210a2631c800e848b003c930822700ba016c02f80610c72232a007c00f24c2231493086a1117d003e930809d00be018400788050b3a091439487f2848b02744008fdf0ffa1fe42c285c7006600dc2ac847d0732051c6bb400f801e3f7c44e852324c200cc01b805f00c20c9c2ce85c710fe18cc2738245122e2074071828910ba0e641f18eb51aee1d2c30684028513178c04e805b006200d402f84ff084a30b2122c00f1fbe2274291832710fe139c02f806124c2167404e805b006a00dc14f87ed051e004442e84ff05123a642ab8e50802300c401b8244801f027402d805f0546189c0078291051a004222fc6652339004601a87e5122e3da440d884310f60ba432a400f88be13fc00786a110f60e6442a400f88be13ec9308033006200440078037195635342b08fcb067604f40a38dc68ac300dc02e805f00c20be42b0859d1d35117e930845e8ac300d401b86511cf2155c726445f844e017c030859d0d422394144857b0c82233a144c033006232cc6aa81611d59089e144856108be4984347809d00b600cc01b805f100222fc15182270c6a1f9443d904f0732038c4218d4d070a45aa2b1c68b0d1e098a2b0c56108be1a3c3f2891710351586113828988be1a3c42a87290511089e04e82251f72117c3478289044e21ea22fc68f0d0e2382209cd4b07ff32a40a98e0087970e6465543ad87fe3a5a1c7c1c30e3109ae153826a85bf11e4946427b8fde49843ee41cf8f6e1c1a04ec09d0d0e) (ReplayFast.packedGroup 6 0x774731484583be395c0f08e8083bf077c0f681e91cbd210e0f081ed1be921066fd81df1c3920fe08c800e907b1acc56c4787925a2c9c535878713351e7e0e981590f3d20e60a4814d18c9074e7e381d2800f095c00348379e1a3eb236ec613252d1ad66528d47028e370218dc20906363f0435a86dc830703ec0c1483388f63fcc81d44b38966152a2efc63720a5139619e8f62895308542ef85c2878b13949288f411fc90c0e2ff903e81ab03541e28b5109520c0a088c10b021e04446994831824612f2406c93916f629dc4d8880d16f120b622b84c890532f1c78e8b108b2f41f42cb4305825e0c123f2c6050fc920866918db702a6321a40dc5190ed9206609781a69027051409f8d8090232cbc4cf892f14222f0459147cb8cf2143c3e5480f85520aac4fe47cb8f96253a289c9bd0a322712287c80f0a1e144c4a1480f92aa142c4a6480d851e085a400cacd0a162b523ffc147028234da3f7c5eb25411fae3f58ce718ea052c64747eb8fd637940b08d2c8fd7051c0a78d80817f43840c68187017e01ba3cdc0890b9a08241f19207025e18263b187670e6e1bcc7ca840723da18243cd47e581463fd2040c08125360e92267c4772436121a027c12f0646133c0274597a1fe03b431d85968fc718cc78091d48fb73d2c28047d78bde17b42f489a68fa711ec23c89388f9b057c0ac8d3e8f9714644a247c988d2119c03747ab8b7216dc7d4476b8ed6143c2898a228ed728bc28c8a248eb728fc51a850b14591d5e3198637148515e6238929e8abb157464b8e1f02be34da2aec57902aa1572375c53b0a723b7a36ccccb1ad2054c71346d38a322542368c6d10c26183c6f046d19b9218346e746c98c1e3a8a2d2c3250b491ab622385148cef16ec2db90c28c6b14c42958e2a88db14f42364515968e1452310c6210c5b14e429d8ed48c4338ac29b8e288c3745148a3813c8b5701b403484bc8a2b14543f78bde8b4b08242ec845e8b47298c1538a088b1b0cec33b457997ba358a2b7c56f12c61a3c4af456f8ade18e44b0456f8d42257a2afc20d06b60c022adc5790ab5157669b815918d9147e0af8c92895b038c249c0890e311066249856e880b01ac80a4393977e0da42e08401039a464a18fc5f10bd62762181c105095a3ebc1c940f185260a344cc400b963a038c90140098ec61d9c7ca879a800f077400586c5012a001c00480f085fb047c28f42bd86ce406a13cc31d1de108d60c3908b030907161ad9070809f04bc0274131825e4042027c7c10e4a013a079c5f10cf9013e4e88300809b485c8fa404b8d462dc2017c69b17a5003601f800d0fc9001604780910036411a000c23500021a6c00288bd005e0cbc275804a805f00b401785cf0abd012e7d887fc800b0cbc2758029005a00ac43c862f08320af441088410fc61d3c7f586db0e1e206413c816c800703242374001846a0cbc11a800109ea000a000c23506060004001c69b10f1000629180030002012c0278029005e00ac31784050aba1ec43d787ab0f663ed43bd87490e2a3c1c36c9233063e121c0b5816d0c4212b43ad87570dd61dac36486d101e604c4002804f009a1a6c1c3837905ba4aec17e81c50b4a16ac2b6862d0b191576317866b0d36175442944058d363d1c44942bd8c5e139441090031fc908d618186d3046a21f418186d3046a3f7c44d84050fd600a4016855d10b6138c31a88c31e36413c18b82bc8abb3d8c18b833d108e10262738418880b3f7c44d8029005a00bc13182930b9a101442d8635242a230c39d8f1b0dee168a202c029005a00bc27f8f631ffe0c5c461822f1f7e1ffa15ec419108d08d611a84090e5200a401682bd0bc6176c3e687db0c6a3f7c3eb42bd8e5219bc33884df09f60c5c15e87cd0fae10643e5833b0f9218dc40085cb0fc50af633883170cde13ec26f8729005200b4017802b122e413c2ae884d102620fc31b82a9057a1c2c38687370db21d34202816d063e114c0c792428abb0c5c20c8839101a18dc40085cb10811066014802b025e186c418816a881308d4014802d00561f4c2f18917209e19bc3388811107a137c27d8317055221d4097861b246108d61968235081221e4014802d052608bc37887310aba206a204c2350e523ffc26f84fb081108d63948029005a00bc11a885305260cb411784190de2213439884fb0ffe3ffc42744198e5200a4016802f045e1bc439887490ffe213c2ed8fff09be208431b861b101e436441c4235805200b401785d90832138c31a92150e6a1cec3a486f7104218dc3568317045e08d4149820910820cec40c46ad805200b478d88bd05260cb41174419805a106478d867309f646b44474419805a0c5c41486ad083219bc7ff8fb3111d106618b802d005e00ac26f84fb107e106419d87490e12204c31b9283057920a618b85d9005200b410482350de21bb43988f07112e3f044168fff09f618fc414482d8c7e20b2417c35325191026014802d005e00ac42588750bb2102439d86db0dee05b41c4822e903718e434788c6902f028c224455d8b8e1572369c6d311d520062798029005e102480088208fff18cc81747e186a64a6239ec197033201ba369c8df0c721a3c47b45a3862e08ba1aec35d10011576016802f0af21572181c30310362362181c63911aa233418188910e7a235c7ef869f1151))) (q (q (ReplayFast.packedGroup 6 0x16e415090ed1f36461432083dd110a220c05e91490a7e0b5403a91cf054a090e368824301710b560398639054202f4091811f0982180422383ef21da3e6c28340bd80e618e4091811f0c820a847bd889324f502ee70683871d0101d648b80ec80e718e403990b510fd01ce091811f05aa427c0399123216a4a1a039c6390246047c8c2864107ba0b5484f86d101760a8486f84c107aa22144418679094214fc88390bd238e02f43949035004221b403a828300e61e7a16ac0bb0c72048c08f84c107aa0a848c2864107ba02e420d91490a7e1b44121c14110cd02ee31c88850246047c88f80ba8303441485e40bb8c72048c08f91850c820f7405c80bb10ce45240a086d0817718e4091811f0c820f748c282a10a7e1e7c88e84d90302110a039c3cf00e602ea0c0c6411ffe164c3cf80b9029e1b42091c6410246180c12186391ef619140d0818117f60b52121d0b50c7221fc31c812306e2183c42d817d0c06090c306460f82460dc43018119018a1b32301d0b50c1e180a42dc6451ef209044ab46038246046431c91850c8218e41ee81230c8a0904301460f8c7221fa143cf7904ce0a1a306c64107ba0962121c4171121048e85a8639048621fc0914243824a18e4322888305ed048e091884f02460dc4306885b0c72090c39482a084870d141a18243059d183685a83670c1a0792091c3710c1e0dc4062812310b642d4320863911060f7489e84c105460f548e3867f02e6180a05dc0bb1d49155e350855690b70dc48a7885b06e2061484c86391109216e1b8860f06e2031485a86410c720f7489e887f2132180a427c84f10f5183e29f90aa8c1b3dec79d46038ed61e7c0a586d086e342d431c887f0c7219041ee885b0c1a184429e82b70c1e180c72483711a81183631c82a080e718343098f4300e6340a42dd0b50c7221fc32083dd054244f429f885a85ab0b541ec853d10c1224e89e817905a9216e05c876b02c21e7a13dc27b06852126424885a912314f423542b5912e0ad243dc8931fb502ee34d82910175210643d8141027e31a241cc8391a4e22446dc4839907222440a08c6e9073210469c42b590723812158c2b1056921b632281d48c23219c05c81530ed50ace44a8dfc83fb21b47144035806a184c0fe416382c605740a58db484eb09d47e4425990ce1b4412c813f0c210ac61598d470562350a3d0c7a1018205140ad8c62909302dc424489387020df46fe4845803e312a1e7c69b079d02e605c860f1089218620284c28ed72184307876a8f3f224c3cf489d847e4722449c6131125226e1ec8474912f0e241c28e1491271834756479f9d42183c770461190c218443b5425b8c763c82060c79f018109663688867112604fc3078d7c84ab096412a825b1d2522561b98e00912737246a7813f1c0921f61bc83871ced219e71f886682bb055c0ae81451a4121b666681531ad5056643e886d18ce05646a4487d9bfe32440af8d308207040c003486d82a605546534383a1ae0e0c43646c39e420b3a301c6c31b06054c67442b78c060adc0ad815718cd09d643e82750282319a448c13f02a6322215bccaf02a6354212dc25b1cb9044e0a48dbc81b3036408942b3856a0adc1598e4c911f016402a84bc800f0b5c003488380da220a442c06700c613021eec3dd0b36220e03484c090ff42a482b84c0907332b40a98d4e848304644234239848208e23cfc7a11a56050463941d38f3e074c41c926f1a3521f613a8d1c90f7320c0a98d1e90f332640b08e3a84b3096412a487798de056c6bc46039c12180c6984875829a36e2428cd65027e3752421c5b9204d09362db824c82cb21d4421885118ca059469e487590ea05640aa815d18e521d6664815702b631aa428c1631c623272421cc951c6234d20f2c3670315040608081e49083051c64c475385ca29ca1c1c38306ea3ada361c15702b631da301c16119210dc60b08ca086df0dc41b783831c5d0dc674a83711c1516262a78551182915561498850856b393c73a82b51a9110ce74f8eae83fb07f469c40359a6200d46fe43cf9836476460941fd9c2a0ad46f640bb935a27044ed8603139502d605a80ba83cb162468a81031a65077e2c981df03fa3a040ef81e4816b02dc05a40bb816a02ec0598c9885ab11241e7843285030b5416c8e60817b16ec8104075817a01d4052836b050100f601e875283f7166c2c981fb24c510ce30081ed889a07a622483ed0769078e2198ebc8203041c08041df83d6078c0f481df1ca907960f281df83b23ce40ef41e583ca07b472940998aaa1b0c04c4753807e00ec67646eb8bd21d4a346c04703e201ba1fecd9507fa365a2cec5310dd5086e2dd821b042a46020e8c11103a1162e346859c8b13042408380ff1b0d0b26421884083fb162c2c48583182107de0fb81fd059102e6659860d195902d605a80b1017232b205acc91016a381242dc85b19e202a4648486d9cf60dc47474101821a040468b48679c0a183470648619aaa18346a7485d83ee07f4167485b816202ac62e48578d4a1a6c45848558d4a097a429c2930522240a428c2911211213e1bf8fda909b1a3c660410b820e042a425c6410b35212605680b318b5042e08580ff1b11043e080810f1a311f1e14982910f8d211e06e80fa908b184c671476b8c2635f23adc76b0eb5077e0ef884503d6) (ReplayFast.packedGroup 6 0x462005c2a90016417211bc68f17790496347812483d735bc93e8ef282c74ab4098411f91f24a6208cc60502a24102007c639001d01d61a7928c801f01d400788371e1a16ac08c82a5054609b410a9123023e107c28a88a306e2103c13782710311047e28080bd113a044a08cc11f023218fc423411f9e1a003c2d582a50546085429a914900ea20dc08f8f670a02107c28a85a9081e09bc138818a823f14d4786800f0b560a942f182a300ea128418b833d047618ec32b871f024a19bc280841f0a2a047a092cbbd18122e445ed8ad7112e4a4208fc68f0dd50386184836c81770d541fd407b90421ffc64b813f18d901d6007883700ea223c78685ab05460a941368119224620fc3fc80bb15c614245d89049047e228c41c87d911b101d60078837026a3c342d582a3054a14d42f1866f09aa099c11b863f0936062a007c24300ea20dc29a807b1fc23d2c32b85350bc216ac7868837001e448c17e907d22b618340c3906d08420d242bc400f89be16ac786811f1146105c20d88ab177a30245c88bdb10ee11dc092800f01c23734705813f1aa503861c483771a7e392c71e8e37251a03840f58744823f232428a825907d2105c289827480f73c34280807b0cde19cc08f85b70b72183425e86ad02c501ee2808fcd017a0dc4046807b0a25090e7868535106e01d45d8889b056a448c0c2865b05ea195c8a788770486236226dc2751c5a0e141f5cd331926051c6d942b59e1a14d441b80751762226c26e82f507d6228c13a88390c26236205dc0bd07d6136a03ac83711e60ad429a91491e1a20dc45688c90a2a01d47f083e90dba19741ec8411097a049428986571fc618ec34788450175144e28a851311911b768b19177122e195c3ad80e30ed501d68a485012132226c15b861300e9144e14887cd2412144a15ac837056a23ca36ccce11af6054c71e45a98b521b6215ac53522923c3441b8bb12132226c15a866f056e01d42f186130dba48ac46c42b59e1a2ec444d81290942137c15a922b0cba2ef45c886b31636273c23b831d244a1c8c39086f30e923bcc4ac8917188628e232ec6570c210ad6786889b11b223b432e87d9056923e677b855e91e7196c43b48ed88d6184446c47cd87ee0a4c46445a98f9a327c0aa8c748af3145420d8bbd18122b5c5ad8bdb0af216a204cc03b013123ae6878ebb1d2a368c7368103815a040a472c8e51d760e1474a48e79b9a32c40a38d5291cb0ddc1b98e7e91c33b5c3098e9491b330245de851d16b5235e4ea834d15b521168228c028dd72f0c5af8b9518062ff423b86ea8da32f7c0978ada8b7b1dac36880b88247048c42284c087d716e42de83eb239d2356087810b1a7506de0fc81b6919f01ac03184728b3b23542ce88ce91ab1674721852f1c71234606786e4919f14dc2958e3c919b14ac67b48cb8f764a62464cad91811144e28989d4915b2ddc5ca8519170520063448b8a815702ac7038cf51c2e36240818df68c1f2b1440040c98192426205bc60f115902ae46480b7015633f2464ce07015a33d2463c68b166123162dd828291871a3c5bd431985520c6493b44a7a3f62e0425384a317591f1623b87c490cf183c6044533a002121a293c5270a6521361778866902701ac95f4533902614ac2988e408a4f149c29948139dca14e47234535909a204a299c5330a6a390a460c9e91f3a2bc245fd0c1011e461c03d844c917b098c57587131549001e6888ea31d7e39c40038da891772b6c3898a9c916b2c7c2748bde91632c7c044895c9147228c69f8c9f028e36fa456cb2f08aa2db2454cce11af6051c6ef48a593ce17d461448a3914634b40a08c749147054c09f8c8e912f2b5c1a78c08816302dc0588cb0912b2fcc3458bf691270b9c17489ec825b04b461948918086012422443af83860eba441c363053921fe097804c90f70a3495a4879935229c45098fc516c921de7e88e7f070e382a436c18b06120612433c2ed00dd218604485d90f9d216e2c790f0902740dc825480f869e0d544c841c59dee0712342c8af11d21a14471426784ce09bc2e147e39dd2482482b47d98d1e183e352860e85d70e2443e40d381a60baa1fec3fd18f11b460a386d085370a4410b41d189e60a6a083c10703a11f2e332925e89c7138c3f145a3901e168a3d0c32b20d506060628180821f041c08741a983b606a23cfc72908dd1e161fc8c008d9b18c460646c986a21e12307cb5f08ae2c7a013c18b23660374013460d823e41f419f91068c0716fc2264599819a11ca2c5c25f0d163eaa260c3e922c1112e4ae828f13a910762c585991171106e7a186c91dc50fde3e5850f12b90f761fb83dd15de0d5c55443dd87ee279a1eac36921cd0dd6493871312390dbe1b78e7f1d760dd470d42d5a35e0b5428d851916950b565aa851d176d058e16a8163028a056c64741639b7e053c64f415d85220a4c480415185320a5c037411387aa044c0a88d3d028634aa0a8c15d02a2346a089c3d502c6055408943d587aa34d40ae8d6687ab058c712813f1bad0dc61b883d51b7e052c69f43d59026055c69643719bca360409f8e4685ab339c6f281411c8d048e1f4844b0839030689587d9191102f606087a1017a31fc0b08d1a817b053c0a58c6480eb01d443c8d3880eb21dc0a9815719bd01ce03986010c72048c08f84c1088e)) (q (ReplayFast.packedGroup 6 0xd665ea8359154d1b76225834d063a11c491386ad0aca2f62238c47117ed112e18e89e91382272c4ce834f08951ab639286b1025e4ab42078b348c1b0aac4f489c10c1a272a33eca891556261c549835b0c3b04bc1fd44cd8066133207ac0f5032e061a1acc3590b41133630e86870d362f4c5758aa5099a2ea232ec0dd027918ae1aa897c8c3b18fc305c6870d010e4e20180dd072508560518119042a119c8c98449038248f22bcc9c915220dec5f34569873a1ac43e0834f253112be30e861f082e134224bd023130d0f1e34b8bd6823f0d6c08f431185520c421c8d06914e907860f08391078d1176097910a878f0f1c22ccae90c721a845764437a59e2f521e3c639078e098c5d3864521890f1e85a86390c8219141e3898713ca167c4db43c7863a0a441e382170d42309a1e3c6a1154d0e4601981e086bb29ec4da837b173907860f085790ad2078625781e106ba30ac5b988f715e230c404a8bf707221a0204ac3a90be6154423d851707ca0e743b187610e7e1dec3a88437086a11747c48495092e182c22c858323061fb43e586c5042602521c8c1e106ba2bc433384af185630c45b9800f175e11dc8ee863f15560d2c1f58a53078e18cc60f862b0e4648847e0812912e6437c8f9901307221372315c5f30aa21dec7c485771df225cc18d8fd70346428c59a43c78556199c2a892290f1225cc3bd8c551f1247fc60f435d83c21a6c3408aeb175213340fac63f1549078625786870d1e2b9c5b58c23075214742fb8ae911be0c741a7929903ea1efc3de87bb0e7e1dec3a88ef51f12078431f8aa306ba3e3c91085b3086e10d41e380af174e44ac23b8f490d8a460c24b460d86b20c122d7cb53167e26a41ad92908af300bc5ec45698d0e15963478bd085a70b4c8b245139e0e0d349298a0a8a13115c3418f610fe20e544b9885b183d13361a587a889971a6c5b644af8c761aaa238c68f17dd11863478ae8881711c41cec51708150c4e23d812f0a2e108420541c586460712188c0e30dbd08ce2fa823680c30a9c092400f801e18e412f85651722018400741a584be15943508b90824b070c1a88f931ea5003e092800f034a178486c839d024a003c0d2823306222ec45ef895d147e0cac2f08c0905262e54071831307d2403c14e8461153a0a9c1728431187643fc62244618c7e3eaa189ca3f172a2f7c2738fab17862d7c81d87610e121e842894311867a08641894233873a3eac00781a50466137c7f04233873a04945e1800f034a08cc4ae8c09052604ec5ef847b025228fc19585e1172a4434071831107d2403c4ea829d1a920c246a583510a250c46071832b0a2a13346a9876711061b6c138cd7106f2059a119c13b17be28fc195833d04323d3c5ca910d153a038c61f82a704e106961ce8c0e801f0e7458f8bc3024a003c604823317be199423d83e30a6a14244ae88b1065a0a4c2b48a3f034a0c448cf8c0912ba0a4c19688b1163e2f7c1f18bc308f6199445a85cb13aa0a7492082050ef21bb48b38c49186a12ec601866d24b6132c2fe8514834b30244ae8293065a22c458f823317be0f8c45a85cb116e22cc094908d23a21d8c3b3928b0e6e1bcc36d83c1080e3bcc1178eed02d611844ea81a503220de40718363095e333a2b4c33b238615a2188cc0912ba0a4c18889d5053a311c3bc450984660cf49334233963e30242e585350a122574458832d052615e451f8fab172a18fc279912d153a176c3d0870b0e6e1bcc7b08ef304662d7c4ea8203241515e619d92950ad3479c14e8ca68a1304ec19e90dc89ab070c3d2448d87ca3d4481d439d824a0bec29a839d0676470c347883d122e256414e92731eed0e7609282fb0d1e2ef441e8a390cc6277c5c8863f08ee18dc54b83530f420a9c38387b722121b02138c2e5086108de7798dd12059049626a8125172a08dc5ef84e7063a14d47d586d11786421c3338c090a1225743cd8b1f0bc2123431f8a9d05560d2c1d0831b034e1c8439281a30a2a1ac41f484d10b5a1e643198bfd0ad218ec1ce8c03177e09c2284c917091b2e547d58bc3210e1232092c237063a049211bc237178614d45d88c09063a3eac58f85cb0a1225744588209052608cc3768f071f82144e31f8a9c8a13245c5ca84771f56123651f831d0cce18fc54e823f86960faa11bc2371f2214d45d8823f091a144c1a7863f063a1a3c58d8959152e13cc2ec820901120aac7e087cf0e461c847ca81290de61c543e191ed25320e145ad82dd01462b8c91580ef079a45b40c2448d847e14d431f8a5b122e178c10a920b23d2142433e85130f761a3c51c82b588ee096211fcf91046e14d45d885790c7e0db411f800f056a0a749398e910a263a54246848f1d1a364c29280d91d1611fc6a542b58c7e08fc29a89172092144c18b82b50e421c243478a390f422a5a2bcc68f139d144e3478b908a131a3c46c44d5a1fa2b6a25ec12f02c5112e274903288430aa4315841686bf04bc956835e882f199c2d7440b825e102a207c47b254909ee13d867287d70aac31b87a11e2a1c1a18cc64f0ca23ae217ec289070a085a15acef10f3a27d2138c9d51de2085c3918c53089509b642083ea801f003c150423f847e235a133c34d0f71096631b831884870b94153835123ad08fe942898e838b0d6c0e2879c847741b483e41198146) (ReplayFast.packedGroup 6 0xe844fe412b863a421c19085ed04a60d0c4508b190b960f8431d8beb075218dc15486670d2a1c8436a855101c60eec31184cf21921c3c1cb82130422002c3d092d1025600321a2c3990a661fc21a1c637055204bc20b921086432d6450b8afd025e0aa431b8417081d069e8438a211f6e2e3c5a18881055204bc04a81a71746192452a430589f609ea17fc6a117590aee09784e7069e1e4a126c3250f3508365a98b4912660d3c25e41c596a62d24509834f06bd04b604a864912cd047e1ce87671f2a23c404a83a118521924554404d809a047c09681c5135e27344dc9211025e139c3b187610ece1bcc38486db1f2a0c74005897b122e1ca44869223133d07160e28729041a139c12685f71332203c05089be856b0c7413cc34f2065093618e834f049908364dd89a5063a0d3c2fb92990f7e1eec77a82b524a625dc3948917132e3f5c48141c5934226cc2b489b0825b047c02681c50e5204b20f0c20d16b104b60f0831d025a487c5f8420d96e2483450b41e196862e045c7839d0ece1ac47ca81e10e522c220f0cb8f025e2d0c2fd820d0cce1afc5cd8f1b062e48920e2c729023e01340e284df1ffe078413c84e709e62c4a13cc35b041a09e409783e50a361c9c18e87b884f30d6c5808b75170a2e4c94c41e183c22cec5798b390ba20c7413c41e189ce13cc57b41c5809a047c18e835b041a078415d887f176a0d6c28e9299206607143dd8ef524a60d6c94c87bf0bf22c4c7eb92b4857707841ad820d0b5e0bfa0f0c35b041a078415d8aff16ea0f84097851b0e4e1ee215dc35b0a3a40cc0e28b0103d60aea17fcb4524322bd20f0c35b1672187459b411f9762013408f89e3023e13ec02684d9027209ec4da89a9137e266448b851d0f0a241a08fc1e1009a047c10684fb0cce3ffc13d84d9165e2db460c8917025248942fd854f1a8a25b208fc4fb1ffe09ec26c831d122e04a42af87230de60bfc08f8b0b1e9a2f1217fcaf91de624ca026c7290099099e4b88c1d14a23cdc19041c98d422fd2026cfdf04ce013434789af1386267c4f389cd1372115c84385170c521294264920d1ff63b9c486897b24da275a026c7dd009a0c740e442eda4820b567b58f60809b0c7402642bb9436245c49d404d86b6083402685cb04f2200415d868905aa2edc759929908ee185c30f92a285771a245aa4279825e0f8c27481272251013613c82bb025e1a24273835b041a0fec0268b4a85771a2458a42798d122c12133cfdf0fba1a3c18e81c9135e270c40389cd012a18ec4ee41c9825a172c148826708ae144c3c786150aee07248dc84e9171d07262898733041a45a41ca8fe30392487c3f88be283932e3c0e48b9a84cf2d6490f8b42849b268c81989a4849724dc7798afc83c30c5c7be41c98a9e117a096c20d15fa2c64588812f08f60f9428b8266824f185c257407b899a01ec22c84cd00f6118457840a18a323fa203dc07b216a0282091c12f0dbd028603d8645099a18e418e86410142048c55386a11545048e2cf89e504c60a6c61340a1975626dc53f8ba1045a2e9a03dc4cd03c2003c03d80c90d56472c0508443024e048c5ec8aab17ee1ab41d0412388e204bc18e85a115122c3c5bf847905f1028605084670c0a028c1f78ae30092048c2a08f2f0e7a072440a4123824e028457183ef08ce11a48e5863b076a464426e853d0245049e5308fa08247028c302812302521e9c0468049074e199c096817d024e2f645558c2b23ba30c45d78477244217a41f5872314a61dec42690810ad5049e09480490362092c32f8127213e43e42548ee9109d049e32f8049024e2024427424b85c621345dc823906460bfc15d42398d1e292a0d8c68f174d04b64e991230ab9048e0248345068608e493f884d1e4a197a050d1cb245604b48e580a3089248ac283875d07da18ec05040c98c7e1aaa050cc4b0a89024e82b880880f71aac00781e1099a024c23286dd001e0784049807b0a823bea03dc00f03c2024c233846508d2133431d863f01420db48d9807b0252032409181b1109a197c2bb824b049a125c3c0424d8e461dec126871d13d2099634789e0849b308c3478c2a84972aac3478aa283630d0c37541238a7a452466840a1914e2302049c00f03c2133431d81b1012606647d1863f06da02842a281d709be19f4155860d216e09340e18e671cb2092c81e40a19f46066429f84b704ca048c050817502e213046428471025e376c6ee8d851bb2139c88742659f46110c33e831d08960bf4155824c82471b3c09140938c7618fc25c854909be19f4155860d06ae08341b6868d012609340e185f504ca1bec77a8278849b2f2c615830517d1068622481a10309092e7d1831d08e21a3c8198bd08363078400784cd0c7606c40cc81971f4618fc1b682ed0a8a13e412690b709060bd40b8909921d6313c22485bf160e092a126c65f05ea151427c819902e242648758c4f216e16fc241824d248a092a241c90b068a0c7474142ed8a7e48bc8c88171189611220d8c1e1001e22442668fa30c7e0db403d84b92016152c346909f013e453c402855d068a0d0c0d882ed059d01ee0c481872246120c03d4497863a157c24b46eba13244342ae468d8316211c0c443598d1a464a096c12d112a231c274831d025e1a2c1ac439386d2028c8d981890726062a36fc34b05f1))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec3588231235209847ab8031033a01c48a881db0b5a0f9c36286e10d4e06ac15686330f31002e18e80ef122e002c394823e8017139c09784c7243e481c3b187610ece1dec38486db1f2a0e840058a4d13fa208c4bd864904260da452381970bd2085211fc31d08f62cbc508823f04f31a84599423f8cce18fc11f8a6c841b058c007807b041a0132126c6a112d908365d4820d0e520c74077894104f22c22106c729122e288418e80ef025e131c1068b0904f6103c3b38f9520ba489c52a824d13710a2e9328ef284f31734104812f081e13a41f180890c11058e0b1800f00f60134077828b04f21ca418e834f0d1e2c2c8e98946851703bc13c891709ce04bc18e834f0d7a1c1c3478a270552038c58e8387222109e6077831d069e4a42093c3e30b4a0c940934163801e01ec02680ef04f2230c097868f127a0d3c0b142799186178c33883170cde137c13c80ee849b48241888212841b42140978a2116122e04154840f08f6105a08fc4e7049903be08f820d1eba2fc45da8477069e1a2c1318729162613cc15a92b50576271c05180ef0bb6302c6278be1079a11a42a7863303c248a454740ef8c0a028c34582630e522c4c2ec808904120d3c18e863f151e0aac8a587230e421f3c3798715025247b4145838505b60b740e080ef050606142e091170eb90aee3948b13051a017c12c42b5863a199c1f582598c7e2a3a106c11f171213ec9178bb10cde04a489f8ba916060d3c345901104c61c8c12c86f31de626d208fcf5d041a047c7ae82af0e521a3c18e92b71632082414991ed0dda3c1c7e0831284b346441f78258823f047c7ae82ba823f0ad423b8f5d06421a3c842811e86433d7415a87290d1e28d458c83210682255478d83239e3a2f8a190c2b51eba1a3c18e8a3508ee09ec19089cd0646028c90483ed07e20c441a18efc864711dc333834906d20c8a190c63701c60c848b543438cce1b2c013863f06920c8e1f58a9486430b94189c63f15290c46051853f0a8218ec0f4844907a2197c31f905a85ab2fd42cf8a9485771a3c5dd42b59eba084212cc63b177d084e324839284231a3c5c7420d8d4202520f0c0a30b7616e41ea83690fc60d620e4ca3305ca2a4204ac68f17e9013603d800f009a025485a86410c8a2b840e481e1156e2b244c88a5d0be60ea41f2851708f6070c7a987770efa1d7c3a08755207610d424a84df21a507860e48fdf15a107263208ae10c8a42d47ef80730c7207240f084e7041a08443508aca84230ea428b903b10661d8c252877b1326004452f420d8d422ae20f0cabd156a2b0428b92ab07ca12643bb84530ebe3db42a241c98d422b4a04ac04d012a2bac007807b009a025457381c915922adc55f847b09ce20bc31f8a5c83932afc5648ab70a3a2b4409cc72909f6136413d844502722abc3c28922812b013403d800f012a1a3c03a40958e521a3c55d8ab3159a2b0c22b84f3034e2b5428b8f3f0ec61cdc39f86830fe210941ca809515bd069e5618729156613cc27d919109b23ffc33783a302722b7c2f1808f07323c0c493409587522fb47f140758d422bba026c07b001e013485a864500ea02540d381c9025e48443b38f950c72098c2cf831d244a260a0e4c6411fbe271c5da8be506f62a3a0d3c64106ba2dea04ac075216a2cfc7ef872913522d4c90f8af880eb191432090b51fbe1f5c31c8075012a069c097921107ca1d9c0048f95074248443b38f950ec61dec09781e1241a072448b8919255624520e4c1c9255627c20f0cf9f130907264c089f7064648920d3c1a70b3e15e45db41a78d422a4204ac1a7025e07240f0820d221626c43fb8094841b000404a8b7c83c31a845cf41c98d4229f20d3c9b316ea29e41bd8b86825b199c4f98a91151a084454140758c72191432090b51fbe01d418e812d0b3e26ac14d8b66825b1a84539407593422ce45a08a6f08ba2cf2026c07b001e01d47ef804d0e52245c0968b6d175246e45f8812f24221d8c3b386f30db63e544b69223165d04b618e8917055e069c2f681c5039204bc90883e508121d9c0048f9507422474096894c83930c7495b8b1904120a4c09541c59f6e2e3c5c08941161211ec41641a796b22d0c57e893709ce1e6a03ac04d1fbe1a3c0d381c503922ed4273847900e907262fb82bb0bee245c394831d069e4a643df87bb1dea494c5898fd712a1071648b8729069e07145ba893915fe04bc808820909d221820e2d29908162e220d3c917041904ae27982d523d9047e3338a3517ea0aa407182e9163a1c1c38686c10e9a153c8fe8bff17c5013e3b38f950db61d8438483230015013602683050e5209ec26f804f023e2d3c5c08bbb034e28b208fc04f149a013c843831d17520c841a18bf0809f013c08f8a2702562ed40d3c32308f20d0a095c63705522d1457a812f069e480208fc11f063a0d3c8198a30823f013c23b81c5069e0964465404f823e2cdc5ba8a190a360f941a7804e823f047c15a8a1a823f0c8c1a7903317110136026868f060a04ac08f8b8117ae2eec9068a2c823f42140d381e1023e1a84528411f8cce0c8c0e4812f07ca139c2578311023d08462a88310834f28845d68b8f16860c8c189412b8e5209ec18e84df02562d3c5c08bbb145a4b0c1a1412b863a421c0d383210256207c51a80952422291c3b386491f2a) (q (ReplayFast.packedGroup 6 0x4a48d08a8a8307060c0d5c69b1499060e2758631099631043b187610d621dec3a487b306660cd434085c920de25b47aa8ba9090e0e5487885770b1e3e246124125866e185c64640ef8012003c07784710276495c86a834906c60d8409291e503062dcc5d78b3513d225cc1468205065a04ac61841838276479486a83630692495c934815d030627045878b7f12960f842798ef30112176437686f503d61be439c8a49085e101a0c1d2990f7e1bcc3478b2d146e2782092c18317b2294c5b98baf13d22aac15382e5057204940d3cc330c7630aa0c1c2fb030628ac4e08b7f15121e8438387b71ade1a3c359418382ba4a643de87090d1e06c411c87a1154505763478b6a81df002400780ef0d0e04e4330813b24ae4a548f2815d065e1a6c0c181a70bae418458489b909ee0f842fd82051de619ac37686170f05069e4a0892f0c5e13d48184183865e1ec43798c5713c62cbc91c896c82bb2d0c4d7893704961ed483040ef8012003c34380ef02731a6c5f8412d868e3fc2077d25721aa0d8c1b0832f01de04b409c897b142228844fe84f70baa0ae4317815d0cd504e609686970d36060c09c81a70f5e401a0c1cf8315522ccc7878f37054e060a0d3caa5054e0b9409281390f5e4b2c31d8b2882731c2409c40af97522a945978f5509ea02ba0c1c5d50d9903be5168b81162203bc545415d8f6229443bd863b0022291a09ccaa50f422ea2096ca1716862bf453a80ef89ea038c057c5d5054e0b94366409b85d20722040c28b1f19006e04780912182006c1118063030501ee2ff82848013003c03d804d0012017c04090b50c021ca43208ae10cfe0d2432286391fbe026c5578923132208cc52e409b8aa217a404d8665015e0f8c077832d01121de4350899281df1a8449240af8d422ac204dc91f131a2ab411b8a58810318043208ae10cfe0d2485a86450c723f7c48b80811596295c4c589ff23c62b22040c5510102199423d809b157e264452e83af1409026e04d86a10aa2264c52f83af140d026e3508ac081032b444c68ad314b2478c500405f8012013403d800f0e52017c004809b01dd017e0d38ad51586139c02f8927156602241968aeb00ea2b543328ab307c602bc30288bf158604b47ff866f15be16e41cc808119ad04b656a866515660f8c0578605117e2b0c09685b90bb619b456f8081179d04b656a866515660f8c0578605117e028c4938aeb052619c41a0863f02720fb40ae81ab07ae06cc8b9812c83572acc5618adf066211f20aec3ed0b824a9c0ae825b07ad05765598ac315be47141e541398bb2170c226820308a646a47b58406825b0a9431d806703d102be4938aeb0526265414e87790aa230d457085fd117d026e026800f00f6002402f87290272057430288bf0146094c214812d0d1e2afc4918ad108ee022428c881b099231843b180af0e6e026c1e0846282bb04b43478991157e203c56885f9014104e63478abf0d6604e202fc05f159a03be3478ac880bf017c2b18aef0d422baa02fc5e30e5219bc48b84df09f603bc31f81ab24120fc4188815d02c607841a482131036028402f87610b4e0832109c47b1412298c07186370f421c1c38684bb0e221d347c68485209907864e9865d1df906ae48b836d02c605740f08519103618ac0d58c590ec208365028a5d20521fca0f0c47b0cca245c5048a63132a168c31b82e50d72475c19441ab8a3217ac3158fe882c72b0c3478abe82bb2acc096c68f155d03be2f1866f09f62b54038c68f15a1017e2f580a08013003c026807b00123f7c31c86010c8a19fc85a864106921ca402f807101de0c74096815d0b3e20320aec31d150a2454532815d001504b618e8b0d129206ac13140ef95062ecc18e89bb05362ed2038c7291fbe245c824831700e203bc50c8b7d136229dc5bc82e9051103be23c816280e32a0c5ba859f176d017e30087290cfe0d2432090b50c8a18e4077805f025e11ec18e8071025a0be4350892b13322c940788216825b0c74097812d081e13a43b187670de61b6c7ca9227244623fa096c6a114d101c6097859504c60c0439187250dfe1ac4207878680bf1ca485a86450c723f7c02f80710b3e1a8454740719fbe18e432290b50c820c74038405f962a098c54889c912a6155402f40ef8c021ca433f83490c8242d432286391fbe178c48b90490cde0c5c26f80ef08f604b40b1c1630b3e48344ba921f13d5058e0978163243e0be44c241638cce29ac1f58a0e825b11ec097812d02c6103c17c842113dd058e3508b02825b04bc58282f914f903be038866708ee04b42cf83eb146501c653c89b3170e2e2c1168b888013058c007807b009a03bc0048bd3063a01c4394894d162206ae149800a80e304bc48b8a2d170211e4273804f254a1ca4588400b841247b437684bb1e0e1d92004c163001e01ec02680ef025e131c10684e70016002490f92070ec61d9c37986db1f2a0e84911891d121a19241098369014606ac3ae81e914ce01b4572400981de0c74005872909ce11ec09784c7085224bc11f8b2f10c60abc038899f03c213443b380091f2a17a41d082159652192453641e181462cbc1ef85ad0eba3c2c29281ab14da0c6c91481a30c66498c59141ab88ce11a410981e1222d01c614982090812139c23d812f0cce17bc1a692250d7a484c39087250dda) (ReplayFast.packedGroup 6 0x315c14e81cb061200d41798f83016b21f46fe40358012003c008904f18ae0a740e5830902520c5c0ae910d056e19b431d8125016a00d4486899f12f612b44dc40b588761a34436811710fa0aca01ac64d000246cc09484290a9644cc05a84b9094212dc40282410d1a0764134803522621644080887d070618441de8e02806b19942c481cd0c2215dc7fb81bf102221f401a809d122507365d48b2f09c63062092c955139a2fac54a812504662c620e5c2751e2221b40e482f31f0632946e081411bf9072678881870476165c7d285db087507061798f83035e06c41958a1114421f9c52141b1996a463c70741af97ea2a5415c8b8e8357214c4e341a78342146434789be83431a3c4e34193a0e643048c3908d0342152a0c8c5e109fe11943ef8423190a430460241838bfa178427f846523b63cac860870482bb13ec09d922e802300c400880c9903a0022018c0c9006104e610e87010c0a1a6414e87470912072c0e6917302b900c6355800f001200440308139006204b414e890b030618ec0c990d5034e06420c9c0090022003c0308139006204b40c1863b032609940d3c4710d1e2a8c5e8896b1846146426a419386920c7c92b868f154625ac6118b2d046e27820c8c9c1130e272c28c83531d29060e00780090022018409c8031025a2aac61889e912e60d442f78205065a18ec615923b046e1aa437e86fb166a307c7ac86ef0bba1c748df8230813b02241f187788063478419c8feb23ca18ec1b18129027605cc165847100621a3c5518bd11846146480c8e65070237e2018cbd9155630c460f8c2b13d217bc1488fbb0b8e3c5c35487771eb216cc3af87910062185426f809c82731a1c09c863f0d010576200875c82731a1c3408687027100ce1a490d5006504e603080110012057409c869b154a25b40c187b120c22ea20c1c96d13c61bfc0e4863b184904e600491e106723fac8f2863b027605f4165832f027213ac34d8bd3154a30644f18c250ffa17d40e187b11b1e39943bd8418825b0d8c0518701025a12220aec36301461c0424491e1025b3ba40f88ae50d1904964e68351152901863558061001e00440048125025a18fc31d8bd102ba0d8c8e590d5165a2a8c6118bef061e13a41a985f103050576525863b21a227845518c2317de0e3c28c87150f7a35ba096c00f00120044030868f024b30c431f8a5311f623dc5ec8429155618ec61585e9012e27a41b187010912472c86a8b351faa04945fb40978bd20b94153832b05220d447e281c30b0616047de91990e2e1c5410786ff0e5a09741c581930322025a092c12d1e420704615847b15560a5c0ea8221025247443b187610ef609ac2b68c1f0aee42ea057cf5523f90186030860a8137026c4f982e71465018634380110012003c03081ab024a1a6c8e58bd3165e11ec80280ae824b003c004863b00c219840d586310d362f4c61289e308f6090c0fa40af94764b2a030c69b149a2fc43ac832f17e2495c057403386aa0d4c4bf40118012004431c836724f21904019806123c242d4322843701df242c14e80ef17de2dac4f08aa30a2e0d4474a40ef8d422fcc5b78c2712de2794553866507ca17343644061802242d401980110c8218e4322807d00c227045e58bd11456478c544406180fa27ec3508b6b149627846118061154501f65ea8a4f16de27946138aa713f60182019c033002100be120888500f9004600480ef002200bc3a3836302ba04948cf8129026e2f6423d8b730a2e0f94269876323c225cc618882d166a1aac3bd8c310c7623f46158f890aee06bc7dd412598622f645b98a53034e2aac09287610e121e845d7412597b22dcc2638124834f069c31f8c32834f145c1f2847b20aa04a426987630ef64aac169415d801200bc00880ef0aca467c09484c7169a11ec0ae83e509a61ac43e086ab0c7e1a3c3f08aa2813b114c2a4402f802203bc004802f013904960f5903a805f00bc5b984c703d630c44f48bd90a2e0f94332903b0ec61cdc379873f0ef606c459a812512e61734102832d0ba61f2c1188c1f1856068c2ee85670d5504965ec8feb183e1a8462a81a6805f04942b2847b005d060e0948792813b00440778009013a2dcc4f485fb17b2145c1f2847b14a61994618832b052207844b98347053a17341028c470ee2060c24641e1898e07840f5c627175d078610c8a5306562f6428b903b0ec21d9c38486db175e3c243d08aab06c24684094910d04e106c661884250d560ea46158509175d0276008856501de0044092809c83071d8c3bc814f09a5049627381b0813b03bc23d8011005f0574946835504c900460778009002200bc3438125233e470c18b8b4f06c647844a6812901390496265851723860c5c8cf812906c6478434d896d078a2ea204ec3e50bae0272008c0ef005e1a1c26581e100220f1c4a681250f6241845c041258bae270c10287cb0c762f32008c4cb09d6145c62086b10f6600448158125030500462658c410d621ecc008890d20c226e2008c4cb18821ac43d987630ef6145c092863f123a004431d896683c3002426583e51fd6479409481e1178e0cbc2e7809d813a2e020f0cc410d621ecc275832f0ffa1a6c60c41c986a217d4816418393ce189419b412587ca13ac33285d7066e049430c87631e3d00be0778687030600ba0d9d1f70f42))) (q (ReplayFast.packedGroup 6 0x1d2405780f504f102be057826282af09344b84139806600342b18b710d422db2096c56309022fd2006c011001e0024019800c810318dc07186e9057e08a40b6400d8cda13fc26f831716d2413c00680ff025a17dc28d868f204a20bc78f87670d621b6c3e08139028a02045068b0b14d2038c94c8d6f06f2266491b816681034094040815701c618fc4fc4157811241dc38c812902ae2a1482a89be82af0de405041458a36409478f86b10f821d9c36d882f16f62c0c53d9299011202041bc89b5246e05a209cc63f123504b6080868f01722cfc8128a1315f21db404080e301121d844d487190e12087409487a1234229c2092c1010d1e2cfc5098af91e3a2d82080c68f126503fe5b480bb01d61a3c5188bb504b21e840e787e081af035c075868f17c228c478e8b1281d71a3c5c440d792a2243c494856f1276250c22b863701c60d1205dc68f16a5003605d8317001a035c07580f1258603fc04480f5149a2f4c7aa903b0a2e1c643b0808102521c244f187a120aa2a9207fcb11142240ec3b087090f4218fc53640f585263d84416812b0e6a1ccc28b82030e1212ec0d98a2c81e307145d440eb922625344a0903b0ec21c243d0863f1239039683c81c525860394075903b0a2e1d8c3b0882d1f6a1c245918a110ab61e8410a40eb905228b2072c75712262534497856f01c6115c1a240d7862e2db450b8afd126e2d0c071829301121c6409480d720e6006c92d83630c76181a06bc0e318ce467c14e400d92aa2d6451a8bf11776228458c8b8f0526022431b80e305da3d84843812b0e6a1cec2d88207041618ec3a487091eb21b6c37b8beb0bbe1e840b5822f1ea61a541cb80d7001902ee07580230042468c2cb40b98172146c28c8b4881732d4c28e8bb4815302a405c8157028a347a05ccdd31abd02a66d98e19029634ca04ec09d1abe38640a98cbc813b1b8c0ab815b18d100f60d182f3038208f442740338022002400780010676413c0198c5120da436478d817f189e302c0dc8467004a0ed431d856280670cec8e1904f18ae0a747b191e718a241b486c8f1b02fe42cc0b981b90f56313c0d6815908d2119c79a884e8003003c0088009209e000404e80b9007a05740968035006602a40724033853a213c01990ff0ce6074c2d484df0252069c148828d0176254204ec09d01733d3c2dd8670813b413c01e8f1b20f204b401a8c57053a00cc04e80a982e204cc0b9867321ca150444884010c060c3204ec0350066444c0cb815d1e36023c3328673217e06f42a085bd0d4243ec32a86b5056218ec1be924f142225ec2c4809c8067213c87f81588003003c0048011000200cc04bc63f0ac500ce1b0904f0272413c01e831700664434827803d062e00cc094829d18ae057431f8649012e1a845d4896d17e22cbc7aa8492812f22944f3897117ea3cdc5d68b33040a176461d874a811f255451a8b1906462e3a019c29d18ae088c047836102ba03d411080ed1b8a0dcc35a81b70c7e0804324871f0b1241e4350908913ce25c45fa809d1665000600780090022413c01e80350002025c07283090ac604b414e803d006a057431d80a90d1e00cc05c8e9506aa440205cc67b0a3232a44a38089161502a618f80a90d1e0ddc01980b91fd2334c044893c81cb158c01e80350c76444c096829d02ba039418f88e70cf6069c34780330a32251c5e48b0b046e2a12072c31f01521a3c019902501720ddc8c58f8c817303c449540a9834e0a4414680330a32251a04bc00f0012004401e8035025a057414e80a906160c1c61b80968153158c004800f002202e4184812d053a00f401a910d01fe02a41b783890cf6424a054c3090152039207fc7a307fe19ec1bc8e0a81cb1a3408b886c8153196c05440bb81760a344a34033863e2f9401981a1151e254411b8b12817304b414e803d006a057404b8f1110da07242b140a98a96151c336843a812f228c13a868f034e0a343698946806b22fc2fe81928003003c0048011209e04b401e8035032e315c14e80010b760c2c18391131b8a0dcc35a90fb05e207e438f91170b7a41e201ac0090022413c096803506160c1c0c38f1118ae0a7413a403d83060642000d04f025a315c14e800105e63e0c8898d471eaa1a8479b4001a09e04b414e8c57032e057431d812502020c240b8816f01ca02a4332864d0c7600040cb8199085219bc88b853f0892075c642803d0172197c2bb83d10ee6089c07f90e30b860f8c2c485e7012e2624486897b1f86275a05cc665053a10a482d90fb05e244c40f485890b86179c07f83e3012e24344f180890171025e0df891d122625b404b89668153193400084290bb619b46278c0b08ce150c1da81d7004a00f40de80ff09d202a47498d9904aa3fdc140898881ff267c5948b2f14da025c50840a989d232bc6a88d991cba33fc12a8e511d5a02240548f5501fe161a080c15d209e04b431d8125053a315c88981011b96139c2748b0882030574096863b024a19b42a0853f062a04b431d81d70cca0a7462b81970332063c18b834902ee05e42248c8502021ad432f857707a21dcc11390e30b86162440885e707c60ff49278089194606fc16b8988837f17642da41018cca0b8c87d82f122620e2c2de85890e562ea45528a4d204a1e5a01ac00f00120044827812d1fde003c0048011209e) (q (ReplayFast.packedGroup 6 0x47e4042830303f6184414c82970c3500460e28003030e06fc2f1866f030e000c0e281bf000218f4036840300ee03e40c5836d0bc600ac25884b502ce0d2426f84ff213244ec04283030956213c7f1801080db06fc272833d2132031c427403b813a056c2a9402f82b60dcc1c38e2e805700040c381c50006443431e854b0a8e45dc27f80e90cda02d40838149209e0c2c2b18f8302d605ec24e803b005645cc0368c4c805700040c381c50c7a158c7c1802b005e413c2a384ff0a96148c245884900f609fc0ab8eef24ea164c83c81df01520c9a0b5c49f10da030c21e4149820e443408686a10ac63e0c5548f3715de0d2c6ac410782fa0c2424f8403033d02d688680e901c2041c827829d0ac63e0c62b80b4820f0434350856313ce2eb45998aef243e06ba054c107036e0f22001c001030e071431e800320fa02a40b584ff229e061407c849a821b098c34588bc800700040c381c50c7a152c2a384df09fe0734788816b229e461c0018251211e06242f1904f00da0f4c1ed801d069205243238fe3037604341248011862e00442b183270b4622f40d785891e4610c45cb41cd830a127c06186748397098c79692ae8393190c04d41c58002190c31e809a83831ca483941bfa37a3fb4846418b83161ca48a7409b9e5a162a040c63d0d5500467c1809b01020b7c0084187800218f40c38000815313640548370829f467c0a741878c861aaa00fcf1120fa061c0c286430c96152c1b6908b018609f4788907d0a96127c1e68415003d06f620e8684806714840198768836f1944327802e8287050c45141b38806062c24f843f033f0f3484b414f9e2203b40a7907d219a067c24f41b184ce2bba088c111043d069e09782d48343167458b8526833f191c89b419383fa14ec2978e2e832323ac2958da11a163ae473481031d21060e0a98ce482db20e429b853b043d050e298852b043d00ae015802918d103a617985a902b602960d891cd0285007e3238fd90766170c00f802304ee03a40524041808235820a1c1431c1d05ae136815b1145043e66c81531ae9042e087810a82c3379c6f981db1bd1053e788910d0309023e2aa82628023023c0088a1e82971fac0ad91b702c2053c0a58c6882c3320c0b08d1e815302a40adc15b013505a6904836c82cf09bc0a880151871056e040851b1f05020604088930ea50516061815a8283362c7058e1b1bf2040c67b410b821623540828d14827f062c0c480f900ed04460888c71028234a2088c153027e322a080c1010289042662f8ceb02a633ca083c107022204220aec3911575056e21f87ac821b031c13791ce8213385c084810d1a75055e0f7819f0d5d0556146895082933cec958414590a238820a1c51f1a6504e61a7862a824b07cc79e40b7816e219a080c1010286055469341019b72052469c40ffa18a2e9a020ce1b02a632fa01dc0410076341a017ce171aba054c65d401185ce27ba006c0671f9d0006000801124f2002435290b50c8219140068a0512f227e4522831d05120b9c02e401180220034000863901fe003c00480c9216a19141b3900d0c820bcc33f829d0bce1ca4472802f0d4228cc5148517142900be488897913f229140178237141903ae31c8f2c81c70aac09c408191262852017c9f906a225e2006c00d01d600447968729001d00460758f2d0021006e6ab8008801b000404080ff001e00240648fdf0c720d9c7bf82bd067a191465b86410cfe006c09b85b70cde4434017853f0a8205c414e80e305ca0ba41b9800d013629cc131851711c1038e14e82f30202038c75b83771cf5038e14e82f301c61a840a283771cfa33ec3278124828b1a846828319024b10bc43c41019d760ddc73f40e384c6184c6528d4701c624fa017c02f0a9645bc84a868c81ff3cb4075c6390001028614e84da811f0b941748a7c81030cac00080110d4a1a7404092790c8a190485a8ae91546308c17e89e08103004434e86a30a46000428284e10c8a18e417989fb17e62f542858ec280c3204c8bc40338d8e4542006c2e505d22a1a000c00d000201842918cc0801b0004348806080030404007800d1ec6017c5b48001209e3c6c0478101001e017c000800d209e00cc2b18f631e3619c43f785bb1e9e03fc34780eb141a28744fc8353014100ce2b1832b0202003c0068f631e36000402f904f0ce202042dd84df1e9e03fc092868f204a00cc417814514d23c7454f413988f62062080c69119721a443528bd31e5a2ea4278874f0e1e1e840fa40f5880a45e2078c211171103ae5138b0b20f62dea072cf4503a1035e27684ef1611006e8469073003500ce08080330d1e251a019c47b0d1e24ac48d84e9105d0036008800d00120c5c0078033010102be17f8ba881033ffc5b4904f0e52023c05781250102139c274868f160502061f28fff01ae039446d87630e6e0204075868f161503ae7b081d11789020646d86b10f821d9c36d87610e121d8c39b85f707ca198c94c868f06f20dcc0408a0d03a22902072c68f0289035e28d87d30ade3c7c3b0874901761a3c495891101c61dd205dc68f127902be05d80d701d613cc3478b12811f023c05780f123720392057cb63142e2bf449b8f1d16850036006800f002213fc26f8009062e2da4019904f025a04e42b180f12586055c0578bd301ea2c42057d03b0ec2) (ReplayFast.packedGroup 6 0x62602a8049008a016431e84c5093d059e3e387e9051a200a028c0510a8d056e0ad816680a3014c33787ab00a101fe1b2807e807b215c01e41878d4a1a3c45c417b91121a6c446407f80fe19dc7ba416b8d2621c20b4c8270ff6070c443415b8cd21a1c0ad416791de1a2c47e415b91ea1a5c47e4157911215fc44541558752234a0a9c57b1db5053e02480431d3a34042168ea2829704bc3c641499b323aac2478ea681ff190c31c8f2d019101760a4881d0c8a052c07f805c829723740a4c6430d4a032209fce891d0e14b46ff4037808601244488bfb006d023e274808e827344848a14137801200c46288000825b04b4683842b1a1104b621781e2824f15cc677405fa0da00c200dc01b00bd047e08f853b1c36362c16b8df8823f36a475f82d71ce104760088546823301147e941178c86003a089c33b0001017e02f8030821f2c2c087868f16210446008854c821f18e49668b0c821318fc01a410782360b3207cc2e104fe00d635c803481ef0bac07b837306ee37f207bc2eb2121017e000858d00bd01d60648030806b04e44c4834b132900460088003004b148c03a80008007000c01a80110c7e13ec0964003802213ec01a802501ee03c42b1800281ef0094000801109fe0cec8e180f8816b214c0aa81aa804b00d400884ff09f6148c07b8001122e0abc86c833b18a241b48f385b70b7202848e1817f004a0a742a580b5212a427c0ac885310f606aa05ac467071a114201ac0110a46000401a8075a03a01aa01ac0010022245c00884ff006a01d405a856300ea043a05ac52300be0206597863d04f101d600080110676470c27f91e7006a41b4050829d2166152c0d680f9109e0bbc08e87c90102056488c851b24b100d60008011122e042405a81070a46017c3258563117a00d408f8074821f148c07b410981da041e29180b501ef18f402f40b58022137c07b80b481f30cec48b906d053a479c8598563109e315c162815881ef000419d83e3209e19c48368f1b0b8a04a485991d50a96068c3b184530fce1cdc7af856e816b02d4076c563015d02d600080110676470c27f84df209e41b478d80a1053a479c09490b30a9606b4427844f05de056404087c918ae0e2428d80b5126103a65c486a10c722e2a06cc293001502f658186390d422c1205ac3e30112176477686d72236152a054c63f02462472052c58508f9028678d80a0810313fc2a580810b5102860dc906c8103413c8c340118a960204008852300d7190c00440118c8a42d4320863906ce190c6ab8f7b22ee04dc8b781e50d1a03640358069212a045c2cd8411206a01ac034859b0002478482b80a1036e00441bb8cd48143098c2aa83cf002102062918080813b043c71a4081810200c2047c12f024d02161f984dc80f7077435d40778a4618e4018406d8a46129a013c027031101461ec879e809f21748d2403d91c61a74457403b8b560a92005c325001500de02c805308e900d61ba8970806700dc0e5402f88fe0142015c52f1c15007e2b18c56802332cc6aa81531c19000e16a8ad48003000c000864b0c7a0bca001c0010c9600040c381c50022065c076863d0006190c00f81c10056158c7c180770d4225c479b8b33011231a2015c4ff0bc247c200fc001030e071431e80031eba190c827810d0d421ca401791150ac6069c57740118002061c0e2863d00063d743218fef002241f40158129003e00d42b18f83035e01dc05286a1062e25c479b8bad09262cca00fc01f005604dc0948001030e0714008907d00063fbc31e8f5d0c86178c19e82191e36093c2b1803c8057007c0c381c5002241f40018fef209e491c01a80a0803f00040c381c5002241f40018fef0c7a3d74321802f0252007c015853d0682044a017c10d0d42158c0d78a8114a22bbc59992072372013a015c1870bc600040e2801120fa000c7f78f5d0c86007c29e8469005602f200fc0110002000c321823501f243bc0e281871fde1524224914f003d004600181c5030e3fbc000863d1eba190c2148523091600448278035007604a4886802f02f6158c7c181af00ee029402081090d420c5c0198f37175a1c64599402f8002061c0e2803b221a000c7f78011209e00d42a5863d0c86127c21f886d005e029201dc003038a061c7f780010022413c01a863d029e491c088826d053a194c0478274802307142a38003030e3fbc000863d0c8604343508011006a0d0400f8f1b0252158c0d840118002000c3218187038a18f408686a10a96119c7fc85471fde3d742f1802b003e443401d804501ee05f408c83dd0ac63e0c008403b893e06cc21c8168803f000432181c50c7a007c136802f8ac63e0a015d14f239e04fc302836c8007061c0e2800316d20c12001c1c5030e00040018199005605bc0178543093e1ca433a402f8002000c3218187038a065c076863d0e5200ba015c001030e0714001819701da18f40158643209e00ec2a081c1029500ee0c3802b209e000432181c50006065c076863d0382052c27f802f8ac63e0c03d402b80020714001819701da18f4321810d0ac61a847c18f37175a2bbc0d38d1e80233cdc6ac40038002190c0008187038a18f4001910d005612c425a801101d200ec27f853d016a01b41848563005e01ee03b86a116e23cdc6ad8b3280ef098c5958aa480db443408684030682)))) (q (q (ReplayFast.packedGroup 6 0xa4c8f686f10c8e1cc48178bea80e301c4009c00116d201ac48b872918a20cec83691e700060d8c099817300260a7405a913502b101c60a4800100d613ec038407d80fa000404a805c80fb02ec03e80010bb643647ff84fb09fe2fc423c808f014102ee000868f0bb643640478095021902be2598562812b176c86c85230179023e2ed90d90a46192c004407d8002245c03e80bb128101f62ed800121b2058c7ff84ff008e13ec022800b011e01f404a8293175102562f885eb0c762e7203ecfff09f6011427f8047011e02bc2f58ae680bb1a8408e868f013601f402e8001122e01ac394897109f62ccc149832d01da025406c812b15de081419d91c313cd047642a802500b901f60ab815b012a01f4347809b00ba000448b806b0e5225c40018b3301b22bbc86c906d023a31420adc15700ba1a9412f8001122e1ca480e80ff126a2d5455c80d915f5055e02e8fdf10a901f63478b7080bb1a6c35586430d5642d432286ab02ae017403e41578c821aaa03ec4370d561a844f28aa716de309c03e837b15da0af493c8367067203ba0aac68b186103ee0ba880b0892055431f811522ae03ea0aac49d0891054e6698ccd0a52333a0a8cd6d1ad614a46b8414f9d9605cc713414985f6158c34880bc80bf0004004808d0266017a016c2570059050e3488c568283000409ed06d02e63142096c1a1028504063248964800b41cc8469187000a0402093c511021d04760bf8c4e81ab452416682d103f2007c8aa403d807a167400740598a6e016406a41198c7a097a089d2c115f904462db88c482073b1420d826281d303a45a9850b169103a6288850d176903260898008816731ec66e849119b501ae074806b0166148c339833b00120324321864b117901ae03580b30a4619bc2dc8673067611147ff80090192190c26b80e901e21a8457780d917e903c64b889550ade249c0978559128103a6064856280d702cc291867306763f8403580090192158c5998ab30e26192c53640c98166148c339833b017b18f4004406b8166148c339833b00d502ce059806f80de0692059cf2d0c7219cc19d8fe11ffe18f431f86a520be1a443338aa5165e30645e98ba901ae0aac25187c481631a9403740a1965e2bac0918aa48127024c76b852b1da9024e29b852f1db102360648196800714f4001407f8a1e0c94307403f8fb6140a016c19d005a077401f80ad00fe161c38186b70dc21b9c0d4857d038d01fe0f380ad04ae161c14a4037806e45d4468841f21e501d60a0853900e739cc6898dab1d52040c760406f8c7a003a02cc48b001d015e1ec90a480ab217415240038a82000a029c0530d422642029c9930c722654347899080a3245c000404d8c8e2b82024c52315b22fc42858bd2808f2c0c05e868f1611011607480f0808702c470580b3193d004e0098110807b004c08e40038026000a008c013002100de0098092803f004c426401b8026054200cc0130881005e009806e802b457c006859a8027011432080370086012400d8449002a004c00b8019003e21ac43480010c8a42d480e8917104a1fd441d87d1051e0c9410b401f803e011c01e800e808f011400f80470a2201440398054808f01143208037003e006c029804700ae22240008645216a116c48b829f0ff605a43ea828f1cb501160c3803d800200dc48b80430092006c224801f002e148c026833b014100de00f80370062007c01b800f0086012400d844900a6015c02c8641007a01144438001009a01dc0cb807f1096055c8f082a302ce10ca01ec01f006e003c01e80430092006c224887300ee05aa022c01f006e003c021804900361124029804500ae0004322804d00ee065c0f2927900fe478480b82a302ce053c28b812d113e0b9c415405580360124021804508b6054c09340518086012400d844910de0114093801f008e1904322815511a620d473782d903863b4c1b58802807b238c00f8037001e01dc3bf40378a4600f200fc64303120464022804922fa006c021800100a6011c009801900ae016401b853f02b619bc7f084450b6e16ec046839f033e0a94141801f075900de0c48045009245f4000801b002a004c00b8043030a056c48b854909f604f443680a08037015402980370336006c8d9403780ea00dc0a480510a7a04620a4c0750a86046203ac037003601540298075033646ca03ac0010a463144004403780ea00dc291801b00aa014c024804500ae016400091b321c2150c2a081a7093e186c018807723c201fc14f87c70aae05240bd407580ea21bc00080370a46006c02a80530092011402b8059236643842a181a7093e186c44c8031111201dc8f0851700fe191417b829f11c901d601b8523003601240228075182e46ca01bc05300b211cc02e81bc8037014c02c801b08e600dc0c3401b8a46068c00d805500a60124022805700b2069c30d818b061205942378f63006245f435541658a46012402287ab02ca14f4338819882cb004c0298049008630140468055002a039c0b241a78a46014c02c813b001204647a3853d1df611ba0d1c1730037068c02a80530336068c02480450a46150c2a0849f0035068e02180450309061e0c385e511d10556444815510dd067e42c88650d12217a0ccc49f0061060e72181831afd065e1b3804c831701540298043008a015c02c81e50c35) (q (ReplayFast.packedGroup 6 0x173410482c30f9e021c13a400b80c20144002800300c600946ff8f4b032a2c6c4ac8ad700162f6a012c00300de0004035806100a206540338275162e0092033cf2d0d22000416180f70c7a0d24032c00100d6137c03180050c7e18e4552906315d601240718bd280c7014482c406180ca01a4043806100ce0ddc1c4837f000201ac26f8063025e40240984063800a018a032c001000a019418e8389070a01a4030806d025e018e0318f2d0c72418a036cdb518fe36cc11582c11b5d0186028800300c22564348863912d901a6028800305261a3c352811712b90196032829300cf000c56b8f2d0d2218e4575406580a2000c49186a51241018e02880050006253c1498bda80c30144001805d1ee501160288003008a315a02fc0510122022c2f0807880b701448e480c703fe3d2c397865f0c7a007a019c03316aa142c5a5405380060014280404b80060014280806a80770144897401f80a2000c00f40338a2214345db4005805a1a44002402d800601ba002c003000a045c002806900062b6c001800505f6003c32588bb0231007e786803a8037046c891911d017d00160758195003e000c0198eff08d602dc00d8e2100a200140258c99027621d200dc00100663bfc001801f005a02dc235800d22be050402f85e30036018c030824720860c740da8aeb15662b0c56f8053074a0e6402d406380023bfc00180c5030201f200dc003001a0004856801b0196041a030c5e30006007c77f846b2086210c26e863f02e600d4763405f800a2b940258cc51d9e3a14089851100be0a4c54c405f8c7a2532025c32d063a249a019cbb100020cfc1fa8032808f3c342ce40338066000400f8003016e0cfc0ca800308d632643528a9912d900ce016863f003e000419f800300c200b431e800d1062017c839833b006602141d8806315fa011c087804b0a22128c0bc8edc80c7000c04480b700c5017e4a0893700be24ba019d07301ae04a40b9804b0066250449b805f929a1154288839a80972bf40238ab3021e29b428884a3097d00ce0ca80891dda054c36b87371e0a29d41a58aba805b0654000801f000600cc112832d005a2ec432583f501ae017c81c815d01121154782873b0db63bb483b812901be1364025914100c2018e670852b19b9012e64c812d228611b2016c033065a08940ca801f00060a84036802d1dfe388c8398ed1198e02240938afc805b007c025800300da0a840ca802d00c6390a016c003054201b45d88001067600cc112801f001a41cc030802d076e192481c808908aa3372016c22520e601940ba86a3005a2f5c04484550165019676e80638d4614445eb403380021a8c48b8970805b1a4459940238cb60b3200fc03307de000c034801100e200b400f863d001e023c0338065013e018c3ae9197089a00d41b685fd0c5a18841da80fb018a008c0428153217a05440af814f1b3e3b241228ec680c7023c04f806300ce3bec008863d005a01c4034803309fa000c07a90b90d1a0db45718671022215d4793408f9df6000c008801f0c7a003c0388069006613f404780f508ea0f34571803506da0202047c0030002004400f863d001e00b4038806900660fbc3ae803506da18840cd811b0006188403ec1210599007e0168efb09fa0fbc00186710b6e111c00f8405214d007e1f78011005a19c42db84470002313c04f801f059a452417a402d80e200440348efb000200cc27e83ef000618f419f800f05ea423401681392292000c7d6889b0eba00d41b68192805b0bd409a8efb00020cfc27e908d002218ec001863d001e01c4034803307de10a403e803d011e018c06180cf108e039c346836d04a62b8c2928f2700ea042c32c82c1012614c42958c9b1bee33d46f78e45005a381a049c183013a14e446683c302c2026464f402d845600b2047c0711df6004400184fd000218f41f7803300d20cfc31d82f500fa00f4007866d1f160fbc026817f06da05f4571920b177e0eac139801f00eb01d4298852b015501360408035014601343f240818c6a38bc29c8ed880fb000c00781730102048432f86e50eba01f2040c0cd147a01f601a809280e318fc00840698002017e19d9194809b01a434640458d2249ca019c0030c7200ca015c831012500960158e048027000c04d40118066000e0128001008a01ac00180110a7e02bc038806b002214fc02280030e52245c00984c70a460024064813700be436483691e702fe44d462780b90b510046022868f011e148c0358011027a00240c7804509be1ca448b801300fa41640408abf155e248c044847d0c7a43d40264081869e0204495893d08f21af4091876f12361e2c31f810104c502062a782090102011c23c86331d62025c534408f80d6004409e818f008a137c3948917002601f42b7807116422b74040c34f029501c6347804580e2011448b801300fa148c0408009124e2b0c56f8aeb0112029431e8aee810301ac394891718a20cec83691e706c605cc008829d18ae45240ac4071808a01ac0018729122e2acc628833b20da479c1b0836302fe2cbc0b98011053a034402e84b701a90116394852305f6002404082fb122e004c263807d008a25044b68479015203c2022c3e301b22ea460c80e5240d004e7ef807100fa148c5f1801315aa0004004831d055e1ca495b8b19041201145f886330732) (ReplayFast.packedGroup 5 0x3cf40398537001d008e001800b002a18e40028515001e004400688a9106214dc6f18d7f028e339200fc00b0006003c008800d0055005e062805e802b005c001800b001a42c4007801122be0144572800500261904322801524d6040c019869f01d1005e07f80128023000c005800d0b3203fc00980030c7a003c3528003001603d4006859907d245c4000863f01fe033431e81210c76003c8a6865f0d86004400b836d257a0e9c1a48577000a012421380650f2a3d9407940178006002c028800100d62c5c006859901fe45348af8ae50fca00d40228dc480230144001800b019a0484006859901fe457c405917115ca05cc0b880f90321002e0088639000201ac01d800500061404005801701b644d40088f290cbe000431d82c7005a427c87c92630822167200bc02d001601440018053002e46f40239162802f014c00b801f005a00040288005000616a403f80251d9a04fc0fb9172803f00040088023002f014c00880050016100c00080170c7e009c01780370cb6195c1678f21007a000c00f909d0b56086c953403d8006233c02b403780a6005c002800b0806004431f8027005e312c120802d006e196c3268001059e3c8440b8001055e0014001851500821b6429d811f0592362c0698d3e806f195c0084027805a014414e803e802f014c01e8011000218fc029802d000a002c20186cb00a2005c0bf817d01c2042c01780270cbe0b048748e11109200dc9548bbe806f0014001851508d60ee402a402f8c760042013c003006e002c00b817d02fe004431f800500161b2c832802d0cb201d200bc00b000a19b400b8c3901ba042c041801100a618ec000863f005a100c3658051000602040138035009e028c0a280c30a2a11ac85784730086060c1fc841103aa0f6c29c809d230200ba00bc0110c7e014c0168003010200d402686050cbe233c85783db0d1a030c00b404d80a6004431d80010c7e00b4002800b0d96014400182ef0cb204941608e11108e042c346804d028a1454235804300ab060c1fc84110a720274017cdf11a7e00bc71b40538c7a004201fc03506da050c209403b9e96014a012c051000a000c1fb82930091002e0058001000a000c01f806a801700b4005803b00a2000c774802500aa04b40e484c280ab00940288003001600ec774856100b60004028816d019e0152012c00b004a0004035803b00a2000c14e85710cda1674143840d1f150096005800301360004161803b000615c432f80370b39002e0058061000a000c34786a5004a36c408b86d0804b002c352868f000201ac26f806100a200140018379070e0e0408b86d112ba2b6c6e190111b82))) (q (q (ReplayFast.packedGroup 4 0x4e0018aa28023000c5b5400f80062782006c0031861002e0018ae8800f000c61140058a6a000e001804b0001000e0009281000600143218012800b18f4001c0030016457c0068007001e001408a816f0032006c0114005800e007c00580150c72000c8af805115ca18fc01a801102e2001413f4011801e001c001800b22be0034028818d017e430408d8022800b000c005801522be00143658742801f001c00f800b002a18e4008800322be01445728a670211001e00580150c720044001800d02f2001c31f836d0c0a18ec0f640078006002c0bc817302ee005431c801122be0144572800d000a1454003811b033600640538831217a18fc31d802106da0edc0ea8253002e003c6478c7d00b23392007c0030016457c0288ae5002205dc0b98179002a18e40028515001a001c08d80190336029c418863b076e42f4010863f03aa0db41298017001e14dc001817902e605dc8af805115ca00046f18073029a0b0c768401780723a8c6d48d1119c2030476f8edb1ce200a43628105077e01ea003c0030016457c00681730046006407e80c50242014438d801d002e005431c80050a2a05e40bb801115ca18fc79e80251d4634440568006804b000c005915f00a22b940bb8179002a18e4002851502e6008c85580c502421c6c00e80170c7e) (ReplayFast.packedGroup 2 0x3fc008800b002a42d4007837b0c82001a004c691002d0016291801a8007148c00240018c860004291800880033dfc31c805d1ef6000c322864124f2098c34b801906ce478400040038c72190c02e82630d2e000c21b401f8006055200ec00300ed006e00180308033000c07740178006301a00ac00317a1)) (q (ReplayFast.packedGroup 1 0x2002c95b0007000c3218003003e2a82001c00300260014322800c8007000c002800d06ce00044b48016800b002433c80048007001c00d8003000f) (ReplayFast.packedGroup 0 0x4001805d003a18f402e400381620172000c0030d3a01bc002801b011a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23117 : (runProg 6 (evenMask 217) (s23117,get4 s23117 0) p23117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h79 h96 h106 h111 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23117 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4238 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1016 68),Z5332,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1942,Z5844,Z1942,Z1942⟩,⟨(R u117 Z2846 117),Z7425,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4585 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1177,(R Z5472 u106 106),Z1177,Z1177⟩,⟨Z2157,Z6767,Z2157,Z2157⟩,⟨(R u64 Z3265 64),Z7641,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u4 Z551 4),Z5064,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1471,(R Z5664 u106 106),Z1471,Z1471⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6979 u111 111),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3543⟩,⟨⟨(R u79 Z748 79),Z5217,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z5760 u106 106),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2672,(R Z7167 u111 111),Z2672,Z2672⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4310,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z5381 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,(R Z5863 u120 120),Z1973,Z1973⟩,⟨(R u57 Z2928 57),Z7447,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z322 79),Z4645,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5503 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2242,Z6791,Z2242,Z2242⟩,⟨(R u64 (R u32 Z3282 32) 64),Z7674,(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩,⟨⟨(R u68 Z589 68),Z5108,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1505,(R Z5694 u120 120),Z1505,Z1505⟩,⟨(R Z2426 u15 15),Z7058,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3593⟩,⟨⟨(R u65 Z849 65),(R Z5258 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R Z5781 u106 106),Z1761,Z1761⟩,⟨(R u53 Z2723 53),Z7260,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4405 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1117,(R Z5404 u120 120),Z1117,Z1117⟩,⟨Z2013,Z6249,Z2013,Z2013⟩,⟨(R u123 (R u121 Z3036 121) 123),Z7479,(R u123 (R u121 Z3036 121) 123),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4679 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1325,(R Z5548 u106 106),Z1325,Z1325⟩,⟨(R Z2292 u106 106),Z6839,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3359,(R Z7724 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u14 Z654 14),(R Z5156 u106 106),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5714 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2495,Z7080,Z2495,Z2495⟩,Z3686⟩,⟨⟨Z917,Z5283,Z917,Z917⟩,⟨(R u4 Z1831 4),Z5800,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),Z7332,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4510,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1153,Z5429,Z1153,Z1153⟩,⟨Z2046,(R Z6728 u111 111),Z2046,Z2046⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7584,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4714 u120 120),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1388 u89 89),(R Z5577 u120 120),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u14 Z2352 14),(R Z6871 u111 111),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3491,Z7838,Z3491,Z3491⟩⟩,⟨⟨(R u14 Z670 14),Z5180,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u79 Z1591 79),(R Z5739 u120 120),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2598,(R Z7125 u111 111),Z2598,Z2598⟩,Z3737⟩,⟨⟨(R u4 Z980 4),(R Z5308 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),(R Z5824 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2787 117),Z7386,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z4169⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4250,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),Z5339,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1949,(R Z5849 u120 120),Z1949,Z1949⟩,⟨Z2869,Z7430,Z2869,Z2869⟩⟩,⟨⟨(R u14 Z248 14),(R Z4608 u120 120),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1181,Z5479,Z1181,Z1181⟩,⟨Z2162,Z6773,Z2162,Z2162⟩,⟨(R u64 Z3269 64),(R Z7649 u111 111),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u4 Z560 4),Z5070,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1476,(R Z5671 u106 106),Z1476,Z1476⟩,⟨(R (R Z2400 u78 78) u106 106),Z6986,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3566⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z5221,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R (R Z5764 u106 106) u120 120),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2679,Z7197,Z2679,Z2679⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4337,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,Z5387,Z1082,Z1082⟩,⟨Z1977,Z5867,Z1977,Z1977⟩,⟨(R u57 Z2949 57),Z7455,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4653,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z5507,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,Z6820,Z2254,Z2254⟩,⟨Z3325,(R Z7679 u111 111),Z3325,Z3325⟩⟩,⟨⟨Z599,Z5130,Z599,Z599⟩,⟨(R u32 Z1511 32),Z5701,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2459,Z7063,Z2459,Z2459⟩,Z3613⟩,⟨⟨Z887,(R Z5264 u120 120),Z887,Z887⟩,⟨Z1782,(R (R Z5785 u106 106) u120 120),Z1782,Z1782⟩,⟨(R u53 Z2728 53),(R Z7280 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4418,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1124,(R Z5412 u120 120),Z1124,Z1124⟩,⟨(R Z2025 u111 111),Z6477,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u123 (R u121 Z3040 121) 123),Z7484,(R u123 (R u121 Z3040 121) 123),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨(R u68 Z373 68),Z4690,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1335 u89 89),(R Z5555 u120 120),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2299,Z6844,Z2299,Z2299⟩,⟨Z3422,Z7736,Z3422,Z3422⟩⟩,⟨⟨(R u14 Z658 14),Z5162,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1553,(R Z5721 u120 120),Z1553,Z1553⟩,⟨(R (R Z2504 u111 111) u128 128),Z7108,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3710⟩,⟨⟨Z944,Z5289,Z944,Z944⟩,⟨(R u4 Z1838 4),(R Z5807 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),Z7337,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z4125⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4536,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1158,(R Z5450 u120 120),Z1158,Z1158⟩,⟨Z2065,Z6737,Z2065,Z2065⟩,⟨Z3158,Z7600,Z3158,Z3158⟩⟩,⟨⟨(R Z490 u106 106),(R Z4720 u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1407 32),(R Z5582 u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u14 Z2357 14),Z6879,(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3503⟩,⟨⟨(R u14 Z676 14),(R Z5187 u120 120),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u79 Z1596 79),(R Z5747 u120 120),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R (R Z2611 u113 113) u122 122),(R Z7134 u111 111),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3754⟩,⟨⟨(R u4 Z987 4),Z5312,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),Z5830,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2807 53),Z7399,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4176 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4273 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1041 53),Z5362,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1961,Z5854,Z1961,Z1961⟩,⟨Z2878,Z7435,Z2878,Z2878⟩⟩,⟨⟨(R Z280 u78 78),Z4629,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u32 Z1191 32),Z5485,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2198,Z6781,Z2198,Z2198⟩,⟨(R u64 (R u32 Z3274 32) 64),Z7655,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z5084 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1497 u125 125),Z5679,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2406,(R Z7024 u111 111),Z2406,Z2406⟩,Z3572⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R Z5231 u120 120),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨(R u65 Z1692 65),(R (R Z5770 u106 106) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2707,(R Z7224 u111 111),Z2707,Z2707⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4354 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,(R Z5393 u120 120),Z1098,Z1098⟩,⟨Z1990,(R Z5871 u120 120),Z1990,Z1990⟩,⟨(R u57 Z2953 57),Z7459,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4668,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,Z5529,Z1299,Z1299⟩,⟨Z2273,(R Z6826 u111 111),Z2273,Z2273⟩,⟨Z3337,Z7689,Z3337,Z3337⟩⟩,⟨⟨(R Z625 u15 15),(R Z5138 u106 106),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u14 Z1517 14),Z5705,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u64 Z2464 64),Z7070,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3641⟩,⟨⟨Z901,(R Z5268 u106 106),Z901,Z901⟩,⟨Z1813,Z5789,Z1813,Z1813⟩,⟨(R u53 Z2734 53),Z7295,(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4493,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1128,Z5416,Z1128,Z1128⟩,⟨(R Z2029 u111 111),Z6513,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u64 Z3070 64),Z7508,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z384,(R Z4695 u120 120),Z384,Z384⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z5562 u120 120),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2320,Z6852,Z2320,Z2320⟩,⟨Z3441,(R Z7760 u111 111),Z3441,Z3441⟩⟩,⟨⟨(R u14 Z662 14),(R Z5168 u120 120),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u32 Z1558 32),Z5725,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7114,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3719⟩,⟨⟨Z964,Z5295,Z964,Z964⟩,⟨(R u68 Z1854 68),(R Z5812 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2759 53),Z7343,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4544,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,(R Z5460 u120 120),Z1165,Z1165⟩,⟨(R Z2080 u120 120),Z6743,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z7620 u111 111),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R Z514 u15 15),Z4725,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1441 u96 96),Z5586,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u14 Z2364 14),Z6934,(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3530⟩,⟨⟨(R u79 Z733 79),Z5191,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1612 32),Z5751,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2649,(R Z7142 u111 111),Z2649,Z2649⟩,Z3778⟩,⟨⟨(R u68 Z1002 68),Z5318,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),(R Z5834 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2817 53),Z7409,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4297 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R Z5373 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1968,(R Z5859 u120 120),Z1968,Z1968⟩,⟨(R u57 Z2917 57),Z7440,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z304,(R Z4636 u120 120),Z304,Z304⟩,⟨Z1211,Z5491,Z1211,Z1211⟩,⟨Z2224,Z6787,Z2224,Z2224⟩,⟨(R u64 Z3278 64),Z7663,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u68 Z581 68),Z5097,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1501 32),Z5686,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2413,Z7048,Z2413,Z2413⟩,Z3579⟩,⟨⟨(R u79 Z793 79),(R Z5254 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1729,(R Z5776 u106 106),Z1729,Z1729⟩,⟨Z2716,Z7234,Z2716,Z2716⟩,Z3837⟩⟩,⟨⟨⟨Z88,Z4373,Z88,Z88⟩,⟨Z1104,(R Z5399 u120 120),Z1104,Z1104⟩,⟨Z2004,Z6009,Z2004,Z2004⟩,⟨(R u123 (R u121 Z3026 121) 123),Z7474,(R u123 (R u121 Z3026 121) 123),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨(R u4 Z352 4),Z4672,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1310,Z5539,Z1310,Z1310⟩,⟨Z2287,Z6831,Z2287,Z2287⟩,⟨Z3352,Z7700,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z640 79),(R Z5148 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1531,(R Z5709 u106 106),Z1531,Z1531⟩,⟨(R u64 Z2473 64),Z7076,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3677⟩,⟨⟨Z913,(R Z5276 u106 106),Z913,Z913⟩,⟨Z1817,Z5794,Z1817,Z1817⟩,⟨(R u117 Z2740 117),Z7301,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4500 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1137,Z5423,Z1137,Z1137⟩,⟨Z2036,(R Z6589 u111 111),Z2036,Z2036⟩,⟨(R u123 Z3087 123),Z7569,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨(R u65 Z415 65),Z4705,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z5569,Z1358,Z1358⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),(R Z6860 u111 111),(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,⟨Z3456,(R Z7788 u111 111),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z666 14),(R Z5174 u120 120),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1566,Z5731,Z1566,Z1566⟩,⟨Z2581,Z7119,Z2581,Z2581⟩,Z3729⟩,⟨⟨Z970,(R Z5303 u120 120),Z970,Z970⟩,⟨(R u68 Z1862 68),Z5816,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2763 53),Z7363,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4162⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4573 u106 106) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1172,(R Z5465 u106 106),Z1172,Z1172⟩,⟨(R u57 Z2089 57),Z6752,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3211,Z7635,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z532 79),Z4730,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1446 u96 96),(R Z5659 u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2376,Z6967,Z2376,Z2376⟩,Z3536⟩,⟨⟨(R u79 Z739 79),(R Z5204 u120 120),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5756 u106 106),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2667,Z7159,Z2667,Z2667⟩,Z3787⟩,⟨⟨(R u68 Z1010 68),(R Z5323 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,(R Z5839 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2821 53),(R Z7420 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4214 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4240 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z5333,Z1023,Z1023⟩,⟨Z1945,Z5846,Z1945,Z1945⟩,⟨(R u117 Z2847 117),Z7427,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4586 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1178,Z5473,Z1178,Z1178⟩,⟨Z2158,Z6768,Z2158,Z2158⟩,⟨(R u64 Z3266 64),Z7643,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u4 Z554 4),Z5065,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1472,(R (R Z5668 u106 106) u120 120),Z1472,Z1472⟩,⟨(R (R Z2397 u78 78) u106 106),Z6980,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3547⟩,⟨⟨(R u79 Z752 79),(R Z5218 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1623 32),(R Z5761 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2673,Z7168,Z2673,Z2673⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4312,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),Z5382,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,(R Z5864 u120 120),Z1974,Z1974⟩,⟨(R (R u57 Z2929 57) u59 59),Z7448,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R u79 Z327 79),Z4646,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5504 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2243,Z6806,Z2243,Z2243⟩,⟨(R u64 (R u32 Z3283 32) 64),(R Z7675 u111 111),(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z5111 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u14 Z1506 14),Z5697,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2454,Z7059,Z2454,Z2454⟩,Z3594⟩,⟨⟨Z864,Z5259,Z864,Z864⟩,⟨(R Z1763 u106 106),(R Z5782 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2724 53),(R Z7262 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4406 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1119,Z5407,Z1119,Z1119⟩,⟨Z2016,Z6305,Z2016,Z2016⟩,⟨(R u123 (R u121 Z3037 121) 123),(R Z7480 u111 111),(R u123 (R u121 Z3037 121) 123),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨(R u68 Z367 68),Z4681,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1326,(R Z5550 u106 106),Z1326,Z1326⟩,⟨Z2293,Z6840,Z2293,Z2293⟩,⟨Z3382,(R Z7727 u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u14 Z655 14),Z5157,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5716 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2498,Z7083,Z2498,Z2498⟩,Z3689⟩,⟨⟨Z935,Z5284,Z935,Z935⟩,⟨(R u4 Z1833 4),Z5801,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7333,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4511,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1154,Z5430,Z1154,Z1154⟩,⟨Z2055,Z6732,Z2055,Z2055⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7586,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4716 u120 120),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1394,Z5578,Z1394,Z1394⟩,⟨Z2353,Z6872,Z2353,Z2353⟩,⟨Z3495,(R Z7840 u111 111),Z3495,Z3495⟩⟩,⟨⟨(R u14 Z671 14),Z5182,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u79 Z1593 79),Z5742,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2599,Z7128,Z2599,Z2599⟩,Z3738⟩,⟨⟨(R u4 Z982 4),(R Z5309 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),Z5827,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2788 117),(R Z7389 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4173 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4254,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1033 53),Z5356,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1950,Z5850,Z1950,Z1950⟩,⟨Z2871,(R Z7431 u111 111),Z2871,Z2871⟩⟩,⟨⟨(R Z275 u78 78),Z4612,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1182,Z5480,Z1182,Z1182⟩,⟨Z2189,Z6774,Z2189,Z2189⟩,⟨(R u64 (R u32 Z3271 32) 64),Z7652,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩,⟨⟨(R u4 Z561 4),Z5071,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1481,(R Z5676 u120 120),Z1481,Z1481⟩,⟨Z2402,Z7004,Z2402,Z2402⟩,Z3568⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z5226,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u32 Z1627 32),(R Z5765 u106 106),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2684,(R Z7199 u111 111),Z2684,Z2684⟩,Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4340,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z5388,Z1088,Z1088⟩,⟨Z1982,Z5868,Z1982,Z1982⟩,⟨(R u57 Z2950 57),Z7456,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4657 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),Z5508,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2264,Z6821,Z2264,Z2264⟩,⟨Z3331,(R Z7682 u111 111),Z3331,Z3331⟩⟩,⟨⟨(R u14 Z605 14),(R Z5134 u120 120),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z5702 u120 120),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u64 Z2460 64),Z7064,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3615⟩,⟨⟨Z888,Z5265,Z888,Z888⟩,⟨Z1792,(R Z5786 u106 106),Z1792,Z1792⟩,⟨(R u53 Z2729 53),(R Z7284 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4473 u106 106),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1125,(R Z5413 u120 120),Z1125,Z1125⟩,⟨Z2026,Z6493,Z2026,Z2026⟩,⟨(R u123 (R u121 Z3041 121) 123),(R Z7486 u111 111),(R u123 (R u121 Z3041 121) 123),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨(R u68 Z377 68),Z4692,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1336 u89 89) u122 122),Z5556,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2316,(R Z6845 u111 111),Z2316,Z2316⟩,⟨Z3425,(R Z7738 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R u14 Z659 14),Z5163,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u32 Z1554 32),Z5722,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2505 u111 111) u128 128),Z7109,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3712⟩,⟨⟨Z948,Z5290,Z948,Z948⟩,⟨(R u68 Z1848 68),Z5809,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),Z7339,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z4133⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4538 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1161,Z5451,Z1161,Z1161⟩,⟨(R Z2077 u120 120),Z6738,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3183,Z7601,Z3183,Z3183⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4721,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1418,(R Z5583 u120 120),Z1418,Z1418⟩,⟨(R u14 Z2358 14),Z6890,(R u14 Z2358 14),(R u14 Z2358 14)⟩,Z3505⟩,⟨⟨(R u14 Z677 14),(R Z5188 u120 120),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u79 Z1599 79),(R Z5748 u120 120),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2634 u59 59),Z7139,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3756⟩,⟨⟨(R u4 Z989 4),Z5315,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),Z5831,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),Z7400,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4177⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4281,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),(R Z5369 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1962,Z5855,Z1962,Z1962⟩,⟨(R u64 Z2879 64),Z7436,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z281,(R Z4633 u120 120),Z281,Z281⟩,⟨(R u32 Z1197 32),Z5486,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2207,Z6782,Z2207,Z2207⟩,⟨(R u64 Z3275 64),Z7656,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u68 Z574 68),Z5087,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z5683 u120 120),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2407,(R Z7028 u111 111),Z2407,Z2407⟩,Z3574⟩,⟨⟨(R u32 (R u14 Z772 14) 32),Z5232,(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨(R u65 Z1698 65),(R Z5771 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2713 u120 120),Z7229,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4355 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,Z5394,Z1100,Z1100⟩,⟨Z1995,Z5872,Z1995,Z1995⟩,⟨(R u57 Z2954 57),Z7462,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4669,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,Z5531,Z1300,Z1300⟩,⟨Z2274,Z6827,Z2274,Z2274⟩,⟨Z3339,Z7692,Z3339,Z3339⟩⟩,⟨⟨(R u79 Z637 79),(R Z5144 u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1518,Z5706,Z1518,Z1518⟩,⟨(R u64 Z2466 64),Z7071,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3671⟩,⟨⟨Z905,(R Z5269 u106 106),Z905,Z905⟩,⟨Z1814,Z5791,Z1814,Z1814⟩,⟨(R u53 Z2735 53),Z7296,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4497 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1129,Z5417,Z1129,Z1129⟩,⟨Z2030,Z6515,Z2030,Z2030⟩,⟨(R u64 Z3071 64),Z7510,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4696 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5563,Z1341,Z1341⟩,⟨Z2321,(R Z6853 u111 111),Z2321,Z2321⟩,⟨Z3451,(R Z7779 u111 111),Z3451,Z3451⟩⟩,⟨⟨(R u14 Z663 14),Z5169,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u32 Z1560 32),(R Z5728 u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7115 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3721⟩,⟨⟨Z966,Z5296,Z966,Z966⟩,⟨(R u68 Z1857 68),(R Z5813 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2760 53),Z7349,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4149 u106 106)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4548,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1166,Z5461,Z1166,Z1166⟩,⟨(R Z2081 u120 120),Z6744,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z7624 u111 111),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R Z515 u15 15),Z4726,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1442 u96 96),(R Z5653 u106 106),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u14 Z2366 14),Z6935,(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3531⟩,⟨⟨(R u79 Z734 79),Z5192,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5752,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2658,Z7143,Z2658,Z2658⟩,Z3780⟩,⟨⟨(R u68 Z1004 68),Z5319,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),Z5835,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2818 53),Z7411,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4298 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R Z5374 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1970,Z5860,Z1970,Z1970⟩,⟨(R u57 Z2918 57),(R Z7441 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z306 u15 15),Z4637,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1229 u96 96),Z5492,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u123 Z2225 123),Z6788,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u64 (R u32 Z3279 32) 64),Z7665,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z5098 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1502 32),(R Z5689 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2415,Z7053,Z2415,Z2415⟩,Z3586⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5255,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1734,(R Z5778 u106 106),Z1734,Z1734⟩,⟨(R Z2717 u120 120),(R Z7235 u111 111),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4380,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1113,Z5400,Z1113,Z1113⟩,⟨Z2007,Z6121,Z2007,Z2007⟩,⟨(R u123 (R u121 Z3027 121) 123),Z7475,(R u123 (R u121 Z3027 121) 123),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨(R u4 Z353 4),Z4673,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1311,Z5541,Z1311,Z1311⟩,⟨(R Z2289 u106 106),Z6834,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3353,(R Z7702 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z641 79),(R Z5149 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1533,(R Z5711 u106 106),Z1533,Z1533⟩,⟨(R u64 Z2474 64),Z7077,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3679⟩,⟨⟨Z914,Z5277,Z914,Z914⟩,⟨(R u4 Z1822 4),Z5795,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),Z7302,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4501,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1146,Z5424,Z1146,Z1146⟩,⟨Z2038,Z6716,Z2038,Z2038⟩,⟨(R u123 Z3088 123),Z7572,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4710 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u59 59),Z5571,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6863,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3458,(R Z7820 u111 111),Z3458,Z3458⟩⟩,⟨⟨(R u14 Z667 14),Z5175,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1568,(R Z5734 u120 120),Z1568,Z1568⟩,⟨Z2582,Z7122,Z2582,Z2582⟩,Z3730⟩,⟨⟨(R u4 Z973 4),Z5305,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),(R Z5819 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),Z7366,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4165⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4574 u106 106) u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1174,(R (R Z5469 u106 106) u120 120),Z1174,Z1174⟩,⟨(R u57 Z2095 57),Z6758,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3221 64),Z7637,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z543,Z4731,Z543,Z543⟩,⟨Z1447,Z5660,Z1447,Z1447⟩,⟨Z2377,Z6971,Z2377,Z2377⟩,Z3538⟩,⟨⟨(R u79 Z742 79),Z5207,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1617 32),(R (R Z5757 u106 106) u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2668,(R Z7160 u111 111),Z2668,Z2668⟩,Z3789⟩,⟨⟨(R u68 Z1012 68),Z5325,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1935,Z5840,Z1935,Z1935⟩,⟨(R u53 Z2822 53),Z7421,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4242,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u53 Z1027 53),(R Z5336 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1946,(R Z5847 u120 120),Z1946,Z1946⟩,⟨(R u117 Z2848 117),Z7428,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4601,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1179,(R Z5477 u120 120),Z1179,Z1179⟩,⟨Z2159,Z6769,Z2159,Z2159⟩,⟨(R u64 Z3267 64),Z7646,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u4 Z555 4),Z5066,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,(R Z5669 u106 106),Z1473,Z1473⟩,⟨(R Z2398 u78 78),Z6983,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3550⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z5219,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5762 u106 106),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2677,Z7179,Z2677,Z2677⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4328,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z5383,Z1076,Z1076⟩,⟨Z1975,(R Z5865 u120 120),Z1975,Z1975⟩,⟨(R u57 Z2947 57),Z7449,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z330,Z4650,Z330,Z330⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5505 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2245,Z6818,Z2245,Z2245⟩,⟨(R u64 (R u32 Z3284 32) 64),Z7676,(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩,⟨⟨(R u68 Z592 68),Z5112,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u14 Z1508 14),(R Z5698 u120 120),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2456,Z7060,Z2456,Z2456⟩,Z3595⟩,⟨⟨Z875,Z5260,Z875,Z875⟩,⟨(R Z1764 u106 106),(R (R Z5783 u106 106) u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2725 53),(R Z7269 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4407 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1121,(R Z5408 u120 120),Z1121,Z1121⟩,⟨Z2022,Z6449,Z2022,Z2022⟩,⟨(R u123 (R u121 Z3038 121) 123),Z7481,(R u123 (R u121 Z3038 121) 123),(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨(R u68 Z371 68),Z4682,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1328,Z5551,Z1328,Z1328⟩,⟨(R Z2294 u106 106),Z6842,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3385,(R Z7730 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R u14 Z656 14),Z5158,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5717,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2501 u111 111) u128 128),Z7085,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3691⟩,⟨⟨Z938,Z5285,Z938,Z938⟩,⟨(R u4 Z1836 4),(R Z5803 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,Z7334,Z2753,Z2753⟩,(R Z3959 u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4512,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1155,Z5445,Z1155,Z1155⟩,⟨Z2058,Z6733,Z2058,Z2058⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7594 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4718 u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1395 32),Z5580,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2354,(R Z6875 u111 111),Z2354,Z2354⟩,⟨Z3498,(R Z7843 u111 111),Z3498,Z3498⟩⟩,⟨⟨(R u14 Z672 14),(R Z5183 u120 120),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1594,(R Z5743 u120 120),Z1594,Z1594⟩,⟨(R (R Z2607 u113 113) u122 122),Z7131,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3739⟩,⟨⟨(R u4 Z984 4),Z5310,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1885 53),(R Z5828 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2789 117),(R Z7392 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4257,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),(R Z5359 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1952,Z5851,Z1952,Z1952⟩,⟨(R u64 Z2876 64),Z7432,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R Z276 u78 78),Z4616,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1184 32),Z5483,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2194,Z6775,Z2194,Z2194⟩,⟨(R u64 Z3272 64),Z7653,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u4 Z563 4),Z5072,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1495 u89 89) u125 125),Z5677,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2403,Z7005,Z2403,Z2403⟩,Z3569⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5227,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u1 Z1663 1),(R Z5766 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2692,(R Z7212 u111 111),Z2692,Z2692⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4345,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1095,Z5389,Z1095,Z1095⟩,⟨Z1984,(R Z5869 u120 120),Z1984,Z1984⟩,⟨(R u57 Z2951 57),Z7457,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4658 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1254 57),Z5524,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2267,Z6823,Z2267,Z2267⟩,⟨Z3333,Z7683,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z607 14),Z5135,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z5703 u120 120),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2461,(R Z7065 u111 111),Z2461,Z2461⟩,Z3616⟩,⟨⟨Z892,Z5266,Z892,Z892⟩,⟨Z1799,(R Z5787 u106 106),Z1799,Z1799⟩,⟨(R u53 Z2731 53),(R Z7290 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4481,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1126,(R Z5414 u120 120),Z1126,Z1126⟩,⟨(R Z2027 u111 111),Z6495,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3052,Z7501,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z378 68),(R Z4693 u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1337 u89 89) u122 122),Z5558,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2318,Z6850,Z2318,Z2318⟩,⟨Z3427,Z7754,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z660 14),Z5164,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u32 Z1555 32),Z5723,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2506 u128 128),Z7110,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3713⟩,⟨⟨Z954,Z5291,Z954,Z954⟩,⟨(R u68 Z1851 68),Z5810,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),(R Z7340 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z4141⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4539 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1163,Z5453,Z1163,Z1163⟩,⟨Z2078,Z6739,Z2078,Z2078⟩,⟨Z3204,(R Z7602 u111 111),Z3204,Z3204⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4722,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1435,Z5584,Z1435,Z1435⟩,⟨(R u14 Z2361 14),Z6904,(R u14 Z2361 14),(R u14 Z2361 14)⟩,Z3527⟩,⟨⟨(R u14 Z678 14),(R Z5189 u120 120),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R Z1601 u96 96),(R Z5749 u120 120),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2635 u59 59),Z7140,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3763⟩,⟨⟨(R u4 Z990 4),Z5316,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),(R Z5832 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2809 53),Z7405,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4286,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),Z5370,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1964,Z5856,Z1964,Z1964⟩,⟨Z2882,Z7438,Z2882,Z2882⟩⟩,⟨⟨(R Z302 u15 15),(R Z4634 u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1205,Z5487,Z1205,Z1205⟩,⟨(R Z2210 u59 59),Z6783,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u64 Z3276 64),(R Z7657 u111 111),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u68 Z577 68),Z5093,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5684,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2409,Z7038,Z2409,Z2409⟩,Z3575⟩,⟨⟨(R u32 (R u14 Z774 14) 32),Z5234,(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨Z1712,(R Z5773 u106 106),Z1712,Z1712⟩,⟨(R Z2714 u120 120),Z7230,(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4356 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,Z5396,Z1101,Z1101⟩,⟨Z1998,Z5981,Z1998,Z1998⟩,⟨(R u57 Z2955 57),(R Z7465 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4670,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,(R Z5532 u106 106),Z1302,Z1302⟩,⟨Z2275,Z6829,Z2275,Z2275⟩,⟨Z3341,Z7693,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z638 79),Z5145,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u14 Z1519 14),Z5707,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u64 Z2470 64),Z7072,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3674⟩,⟨⟨Z908,(R (R Z5273 u106 106) u120 120),Z908,Z908⟩,⟨Z1815,(R Z5792 u120 120),Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z7297,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4498 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1134,(R Z5421 u106 106),Z1134,Z1134⟩,⟨Z2032,Z6517,Z2032,Z2032⟩,⟨(R Z3076 u59 59),Z7520,(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨(R u1 Z398 1),Z4697,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1347,Z5565,Z1347,Z1347⟩,⟨Z2330,Z6854,Z2330,Z2330⟩,⟨Z3454,Z7782,Z3454,Z3454⟩⟩,⟨⟨(R u14 Z664 14),Z5171,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u32 Z1562 32),Z5729,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7116,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3722⟩,⟨⟨Z967,Z5297,Z967,Z967⟩,⟨(R u68 Z1859 68),Z5814,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),Z7356,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4557 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1167,Z5463,Z1167,Z1167⟩,⟨(R Z2082 u120 120),(R Z6745 u111 111),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7633,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u79 Z525 79),Z4728,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1443 u96 96),Z5654,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u14 Z2367 14),Z6941,(R u14 Z2367 14),(R u14 Z2367 14)⟩,Z3533⟩,⟨⟨(R u79 Z736 79),Z5193,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1614 32),(R Z5753 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u123 Z2659 123),(R Z7149 u111 111),(R u123 Z2659 123),(R u123 Z2659 123)⟩,Z3782⟩,⟨⟨(R u68 Z1006 68),Z5320,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),Z5836,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2819 53),Z7412,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4302,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R (R Z5378 u106 106) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,Z5861,Z1971,Z1971⟩,⟨(R u57 Z2926 57),Z7442,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z315 79),Z4638,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5493,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u123 Z2235 123),Z6789,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u64 (R u32 Z3280 32) 64),(R Z7670 u111 111),(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨(R u68 Z586 68),Z5101,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z5690,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2418,Z7056,Z2418,Z2418⟩,Z3589⟩,⟨⟨(R u1 Z814 1),Z5256,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R (R Z5779 u106 106) u120 120),Z1744,Z1744⟩,⟨(R Z2718 u120 120),(R Z7245 u111 111),(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4381 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1114,Z5401,Z1114,Z1114⟩,⟨Z2009,Z6125,Z2009,Z2009⟩,⟨(R u123 (R u121 Z3028 121) 123),(R Z7476 u111 111),(R u123 (R u121 Z3028 121) 123),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4677 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1313,(R Z5542 u106 106),Z1313,Z1313⟩,⟨(R Z2290 u106 106),Z6835,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3355,Z7712,Z3355,Z3355⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z5153 u106 106) u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1535,(R Z5712 u106 106),Z1535,Z1535⟩,⟨Z2491,Z7078,Z2491,Z2491⟩,Z3683⟩,⟨⟨Z915,Z5278,Z915,Z915⟩,⟨(R u4 Z1825 4),(R Z5798 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),Z7303,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4502,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1150,(R Z5427 u120 120),Z1150,Z1150⟩,⟨Z2040,Z6719,Z2040,Z2040⟩,⟨Z3098,Z7574,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z424 65),(R Z4712 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u59 59),(R Z5573 u120 120),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),Z6869,(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,⟨Z3488,(R Z7824 u111 111),Z3488,Z3488⟩⟩,⟨⟨(R u14 Z668 14),Z5177,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1571,Z5735,Z1571,Z1571⟩,⟨Z2583,Z7123,Z2583,Z2583⟩,Z3733⟩,⟨⟨(R u4 Z976 4),Z5306,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),Z5820,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),(R Z7367 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4577 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1175,(R Z5470 u106 106),Z1175,Z1175⟩,⟨Z2138,(R Z6761 u111 111),Z2138,Z2138⟩,⟨(R Z3237 u59 59),Z7638,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z546,Z4732,Z546,Z546⟩,⟨Z1469,Z5662,Z1469,Z1469⟩,⟨Z2382,Z6977,Z2382,Z2382⟩,Z3539⟩,⟨⟨(R u79 Z743 79),Z5208,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z5758 u106 106),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2669,Z7161,Z2669,Z2669⟩,Z3791⟩,⟨⟨(R u68 Z1013 68),Z5326,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,Z5842,Z1937,Z1937⟩,⟨(R u117 Z2844 117),Z7423,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4249,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1030 53),Z5337,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1948,(R Z5848 u120 120),Z1948,Z1948⟩,⟨(R Z2857 u120 120),Z7429,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z228,Z4604,Z228,Z228⟩,⟨Z1180,Z5478,Z1180,Z1180⟩,⟨Z2161,Z6770,Z2161,Z2161⟩,⟨(R u64 (R u32 Z3268 32) 64),Z7647,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z5069 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1475,(R Z5670 u106 106),Z1475,Z1475⟩,⟨(R (R Z2399 u78 78) u106 106),Z6985,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3563⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z5220,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5763 u106 106),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2678,Z7191,Z2678,Z2678⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4336,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z5386 u120 120),Z1077,Z1077⟩,⟨Z1976,Z5866,Z1976,Z1976⟩,⟨(R u57 Z2948 57),(R Z7450 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,Z4652,Z334,Z334⟩,⟨(R u57 Z1239 57),Z5506,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,Z6819,Z2248,Z2248⟩,⟨Z3321,Z7678,Z3321,Z3321⟩⟩,⟨⟨Z595,Z5114,Z595,Z595⟩,⟨(R u14 Z1510 14),Z5699,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u64 Z2457 64),Z7062,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3596⟩,⟨⟨Z882,Z5263,Z882,Z882⟩,⟨Z1765,(R (R Z5784 u106 106) u120 120),Z1765,Z1765⟩,⟨(R u53 Z2726 53),(R Z7275 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4409,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1123,Z5411,Z1123,Z1123⟩,⟨(R Z2024 u111 111),Z6453,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u123 (R u121 Z3039 121) 123),(R Z7483 u111 111),(R u123 (R u121 Z3039 121) 123),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨(R u68 Z372 68),Z4689,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1331,Z5552,Z1331,Z1331⟩,⟨Z2295,Z6843,Z2295,Z2295⟩,⟨Z3386,Z7735,Z3386,Z3386⟩⟩,⟨⟨(R u14 Z657 14),(R Z5161 u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5718,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R Z2503 u111 111) u128 128),Z7107,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3707⟩,⟨⟨Z940,(R Z5288 u120 120),Z940,Z940⟩,⟨(R u4 Z1837 4),Z5806,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),Z7335,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z4124⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4533,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1157,Z5447,Z1157,Z1157⟩,⟨Z2061,Z6736,Z2061,Z2061⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7599,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4719 u120 120),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u32 Z1401 32),(R Z5581 u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u14 Z2355 14),(R Z6878 u111 111),(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨Z3501,(R Z7846 u111 111),Z3501,Z3501⟩⟩,⟨⟨(R u14 Z675 14),Z5186,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u79 Z1595 79),Z5744,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2608 u113 113) u122 122),Z7133,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3741⟩,⟨⟨(R u4 Z986 4),Z5311,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1888 53),Z5829,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2806,Z7398,Z2806,Z2806⟩,(R Z4175 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4265,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1039 53),Z5360,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1959,Z5852,Z1959,Z1959⟩,⟨(R u64 Z2877 64),Z7434,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R Z279 u78 78),Z4625,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1186,(R Z5484 u120 120),Z1186,Z1186⟩,⟨Z2196,(R Z6776 u111 111),Z2196,Z2196⟩,⟨(R u64 (R u32 Z3273 32) 64),Z7654,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩,⟨⟨(R u4 Z564 4),Z5080,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1496 u89 89) u125 125),Z5678,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2404,(R Z7006 u111 111),Z2404,Z2404⟩,Z3570⟩,⟨⟨Z758,Z5228,Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5767 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2694,Z7217,Z2694,Z2694⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4349,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1097,Z5390,Z1097,Z1097⟩,⟨Z1986,(R Z5870 u120 120),Z1986,Z1986⟩,⟨(R u57 Z2952 57),(R Z7458 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4660 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,(R Z5528 u120 120),Z1288,Z1288⟩,⟨Z2268,Z6825,Z2268,Z2268⟩,⟨Z3335,(R Z7685 u111 111),Z3335,Z3335⟩⟩,⟨⟨(R u14 Z609 14),Z5137,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z5704 u120 120),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u64 Z2462 64),Z7068,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3620⟩,⟨⟨Z899,Z5267,Z899,Z899⟩,⟨Z1808,(R Z5788 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2732 53),Z7293,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4489,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1127,Z5415,Z1127,Z1127⟩,⟨(R Z2028 u111 111),Z6497,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u64 Z3069 64),Z7502,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4694 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1338 u89 89) u122 122),Z5559,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2319,Z6851,Z2319,Z2319⟩,⟨Z3428,(R Z7756 u111 111),Z3428,Z3428⟩⟩,⟨⟨(R u14 Z661 14),Z5165,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u32 Z1557 32),Z5724,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7112,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3715⟩,⟨⟨Z956,(R Z5294 u120 120),Z956,Z956⟩,⟨(R u68 Z1853 68),(R Z5811 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),Z7341,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z4143⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4540 u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1164,(R Z5454 u106 106),Z1164,Z1164⟩,⟨(R Z2079 u120 120),Z6742,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z7615 u111 111),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z493,Z4724,Z493,Z493⟩,⟨Z1436,Z5585,Z1436,Z1436⟩,⟨(R u14 Z2363 14),(R Z6914 u111 111),(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3528⟩,⟨⟨(R u79 Z732 79),Z5190,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1611 32),Z5750,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2639 u59 59),Z7141,(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3775⟩,⟨⟨(R u68 Z999 68),(R Z5317 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1911 117),(R Z5833 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2810 53),Z7406,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4293,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),Z5372,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1965,(R Z5857 u120 120),Z1965,Z1965⟩,⟨(R u57 Z2916 57),Z7439,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4635 u120 120),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1209,(R Z5490 u120 120),Z1209,Z1209⟩,⟨(R Z2215 u59 59),Z6784,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u64 (R u32 Z3277 32) 64),Z7661,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨(R u68 Z580 68),Z5095,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1500,Z5685,Z1500,Z1500⟩,⟨Z2412,Z7042,Z2412,Z2412⟩,Z3577⟩,⟨⟨(R u79 Z791 79),Z5250,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1717,(R Z5774 u106 106),Z1717,Z1717⟩,⟨(R Z2715 u120 120),Z7232,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4358,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1102,Z5397,Z1102,Z1102⟩,⟨Z2003,Z5985,Z2003,Z2003⟩,⟨(R u57 Z2956 57),(R Z7471 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4671,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1305,(R Z5538 u120 120),Z1305,Z1305⟩,⟨Z2285,Z6830,Z2285,Z2285⟩,⟨Z3351,Z7699,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z639 79),Z5147,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u14 Z1520 14),(R Z5708 u106 106),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u64 Z2471 64),Z7073,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3675⟩,⟨⟨Z911,(R Z5275 u106 106),Z911,Z911⟩,⟨Z1816,Z5793,Z1816,Z1816⟩,⟨(R u117 Z2737 117),Z7298,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4499 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,Z5422,Z1135,Z1135⟩,⟨Z2033,Z6519,Z2033,Z2033⟩,⟨(R u123 Z3086 123),Z7567,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨(R u1 Z404 1),Z4701,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1349,(R Z5568 u120 120),Z1349,Z1349⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),Z6859,(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,⟨Z3455,(R Z7784 u111 111),Z3455,Z3455⟩⟩,⟨⟨(R u14 Z665 14),Z5173,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1564,Z5730,Z1564,Z1564⟩,⟨Z2576,Z7118,Z2576,Z2576⟩,Z3725⟩,⟨⟨Z968,Z5302,Z968,Z968⟩,⟨(R u68 Z1860 68),Z5815,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2762 53),Z7358,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z4157⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4569 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1169,(R Z5464 u106 106),Z1169,Z1169⟩,⟨(R u57 Z2086 57),Z6746,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3209 u122 122) u125 125),Z7634,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨(R u79 Z526 79),Z4729,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1445 u96 96),Z5655,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u14 Z2368 14),(R Z6943 u111 111),(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3534⟩,⟨⟨(R u79 Z737 79),Z5200,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5754 u106 106),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2666,Z7150,Z2666,Z2666⟩,Z3786⟩,⟨⟨(R u68 Z1008 68),Z5322,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1919,Z5837,Z1919,Z1919⟩,⟨(R u53 Z2820 53),Z7418,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4213 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4309,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R Z5379 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1972,Z5862,Z1972,Z1972⟩,⟨(R u57 Z2927 57),Z7444,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z316 79),Z4640,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R Z1231 u120 120),(R Z5495 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2237 u105 105) u111 111),(R Z6790 u111 111),(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨(R u64 Z3281 64),Z7671,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u68 Z587 68),Z5107,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1504 32),Z5692,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2425 u15 15),Z7057,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3591⟩,⟨⟨(R u65 Z840 65),Z5257,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u106 106),(R Z5780 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2722 53),Z7248,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4389,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1116,Z5402,Z1116,Z1116⟩,⟨Z2010,Z6129,Z2010,Z2010⟩,⟨(R u123 (R u121 Z3029 121) 123),Z7477,(R u123 (R u121 Z3029 121) 123),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4678 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1314,(R (R Z5547 u106 106) u120 120),Z1314,Z1314⟩,⟨(R Z2291 u106 106),(R Z6836 u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3357,(R Z7720 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u14 Z653 14),(R Z5154 u106 106),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1544,(R (R Z5713 u106 106) u120 120),Z1544,Z1544⟩,⟨Z2493,(R Z7079 u111 111),Z2493,Z2493⟩,Z3684⟩,⟨⟨Z916,(R Z5281 u120 120),Z916,Z916⟩,⟨(R u4 Z1827 4),Z5799,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R Z7304 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4504,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1151,Z5428,Z1151,Z1151⟩,⟨Z2044,Z6720,Z2044,Z2044⟩,⟨(R (R Z3104 u122 122) u128 128),Z7576,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨Z440,(R Z4713 u120 120),Z440,Z440⟩,⟨Z1372,Z5576,Z1372,Z1372⟩,⟨Z2348,Z6870,Z2348,Z2348⟩,⟨Z3489,(R Z7834 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u14 Z669 14),(R Z5179 u120 120),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1590,Z5737,Z1590,Z1590⟩,⟨Z2585,Z7124,Z2585,Z2585⟩,Z3735⟩,⟨⟨(R u4 Z978 4),(R Z5307 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,Z5822,Z1871,Z1871⟩,⟨(R u117 Z2786 117),(R Z7385 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4167⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4578 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1176,(R Z5471 u106 106),Z1176,Z1176⟩,⟨Z2151,Z6764,Z2151,Z2151⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7640 u111 111),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),Z5058,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1470,(R Z5663 u106 106),Z1470,Z1470⟩,⟨Z2388,Z6978,Z2388,Z2388⟩,Z3540⟩,⟨⟨(R u79 Z745 79),Z5214,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5759 u106 106),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2671,(R Z7164 u111 111),Z2671,Z2671⟩,Z3792⟩,⟨⟨(R u68 Z1015 68),Z5331,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1939,(R Z5843 u120 120),Z1939,Z1939⟩,⟨(R u117 Z2845 117),Z7424,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4233⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23117 ok23117)
