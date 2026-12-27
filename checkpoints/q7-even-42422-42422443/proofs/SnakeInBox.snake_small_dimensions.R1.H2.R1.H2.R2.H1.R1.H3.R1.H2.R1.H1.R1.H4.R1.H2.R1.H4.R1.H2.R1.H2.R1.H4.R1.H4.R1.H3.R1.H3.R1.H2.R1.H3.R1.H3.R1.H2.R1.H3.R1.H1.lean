import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s26591 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 7046832169) (lf 119852807864396) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 140752723509296) (lf 14564335817) (lf 14564335817)) (node (lf 141303419314385) (lf 7674638256163890004000) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1253521) (lf 1105998) (lf 1253521) (lf 1253521)) (node (lf 7010555477762724118670) (lf 9371981933915436531796) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510599237843) (lf 7674512144379207122956) (lf 121510599237843) (lf 121510599237843)) (node (lf 2089207) (lf 8560226090190170095654) (lf 2089207) (lf 2089207))) (node (node (lf 14161191059) (lf 837764095402262572) (lf 14161191059) (lf 14161191059)) (node (lf 12819259543) (lf 124803965485068) (lf 12819259543) (lf 12819259543)) (node (lf 1810525) (lf 7305658328797149446158) (lf 1810525) (lf 1810525)) (lf 3416479)) (node (node (lf 87971266199692) (lf 9371783757939645825076) (lf 87971266199692) (lf 87971266199692)) (node (lf 12819308705) (lf 1022407285701640218) (lf 12819308705) (lf 12819308705)) (node (lf 9150666052579047833768) (lf 7674737328758622568468) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3260741))) (node (node (node (lf 1204359) (lf 11543814188) (lf 1204359) (lf 1204359)) (node (lf 3959808043) (lf 136347495727180) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 118753900298300) (lf 51132458639373) (lf 51132458639373)) (node (lf 811059) (lf 7305793446681575456800) (lf 811059) (lf 811059))) (node (node (lf 13624270987) (lf 819207) (lf 13624270987) (lf 13624270987)) (node (lf 11879702697) (lf 1080981565830103126) (lf 11879702697) (lf 11879702697)) (node (lf 9003002017000365523092) (lf 7674593209172499939340) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303956185273) (lf 1153042462697816112) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14295441557) (lf 126455380754476) (lf 14295441557) (lf 14295441557)) (node (lf 1405189058262794264) (lf 1022413881966198798) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 712783) (lf 8560145012202737745934) (lf 712783) (lf 712783)) (lf 3195157)) (node (node (lf 1812127759) (lf 9150539922645040398388) (lf 1812127759) (lf 1812127759)) (node (lf 13356277955) (lf 124805307662368) (lf 13356277955) (lf 13356277955)) (node (lf 1859787) (lf 7674566193072293806102) (lf 1859787) (lf 1859787)) (lf 3211609))) (node (node (node (lf 1613957) (lf 1144009971790233646) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 1144034160575987790) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16107839688) (lf 1022435875822960708) (lf 16107839688) (lf 16107839688)) (node (lf 1728691) (lf 7674638258362913259556) (lf 1728691) (lf 1728691))) (node (node (lf 783705509597364358) (lf 17046741118) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170915) (lf 136354877866086) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 1153042460281896972) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056411) (lf 972881979022753852) (lf 2056411) (lf 2056411))) (node (node (lf 3825475609) (lf 810743597149618222) (lf 3825475609) (lf 3825475609)) (node (lf 34638710399019) (lf 1022407285298987028) (lf 34638710399019) (lf 34638710399019)) (node (lf 57731273252903) (lf 1153003977911222292) (lf 57731273252903) (lf 57731273252903)) (lf 3227943)) (node (node (lf 11208532131) (lf 8855473082258443518004) (lf 11208532131) (lf 11208532131)) (node (lf 116561454579844) (lf 1022424878559035428) (lf 116561454579844) (lf 116561454579844)) (node (lf 16980517101) (lf 936831191234347030) (lf 16980517101) (lf 16980517101)) (lf 3539301))) (node (node (node (lf 598021) (lf 12482723847) (lf 598021) (lf 598021)) (node (lf 34637904994319) (lf 8486484175180238897236) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 1022438076188426328) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 1153025969217847332) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805715087) (lf 1144052852877934716) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025196665124454420) (lf 1144050653250650212) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136903762026697) (lf 1153003977508569102) (lf 136903762026697) (lf 136903762026697)) (node (lf 9445881521099734106302) (lf 7969930293024530235454) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12550627475) (lf 119858445107246) (lf 12550627475) (lf 12550627475)) (node (lf 1423205656064065580) (lf 1022405086409916438) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 62129454243881) (lf 1153012774004375572) (lf 62129454243881) (lf 62129454243881)) (lf 3211577)) (node (node (lf 10847144907794660253702) (lf 9371900854828492554298) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5436416071) (lf 1022431475763118118) (lf 5436416071) (lf 5436416071)) (node (lf 17114734831) (lf 1153022670011826202) (lf 17114734831) (lf 17114734831)) (lf 3359091)))) (node (node (node (node (lf 286727) (lf 3408255) (lf 286727) (lf 286727)) (node (lf 12416524455) (lf 116554944118860) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 1022425979412856888) (lf 5302231115) (lf 5302231115)) (node (lf 9445818464107210014928) (lf 8117396142730743578656) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1646745) (lf 14228185172) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715618958) (lf 9298276022413756923988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007239381) (lf 7010438364923710062604) (lf 134705007239381) (lf 134705007239381)) (node (lf 2039929) (lf 855780690384879664) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 1116987273641558060) (lf 12013756563) (lf 12013756563)) (node (lf 16577257623) (lf 1022431474018287628) (lf 16577257623) (lf 16577257623)) (node (lf 68725718556749) (lf 7674638246268285353998) (lf 68725718556749) (lf 68725718556749)) (lf 3227913)) (node (node (lf 120956615032972) (lf 12080218164) (lf 120956615032972) (lf 120956615032972)) (node (lf 17248542881) (lf 1130507970409906202) (lf 17248542881) (lf 17248542881)) (node (lf 892971) (lf 1153040261795479572) (lf 892971) (lf 892971)) (lf 3293511))) (node (node (node (lf 1597579) (lf 1080958477495304236) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 1117024657037197388) (lf 11611234443) (lf 11611234443)) (node (lf 44535523139655) (lf 17180680252) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007267) (lf 1153029267484344352) (lf 2007267) (lf 2007267))) (node (node (lf 9887652990688889487364) (lf 15435874311) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879686289) (lf 131956025983066) (lf 11879686289) (lf 11879686289)) (node (lf 5973401623) (lf 7674674273965792755724) (lf 5973401623) (lf 5973401623)) (node (lf 9445854497302812360888) (lf 936849882932019256) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10256777027746147745798) (lf 139649520484396) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622837) (lf 1022424877082640398) (lf 16711622837) (lf 16711622837)) (node (lf 827491) (lf 8560172033800502018062) (lf 827491) (lf 827491)) (lf 3326229)) (node (node (lf 221199) (lf 9371927873127721943092) (lf 221199) (lf 221199)) (node (lf 14161600707) (lf 1022425977802244128) (lf 14161600707) (lf 14161600707)) (node (lf 9224444023323630321834) (lf 7674584207470803320854) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3342681))) (node (node (node (lf 581639) (lf 954862082686615559) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 16643981390) (lf 130304007577765) (lf 130304007577765)) (node (lf 131955422724240) (lf 140754334285892) (lf 131955422724240) (lf 131955422724240)) (node (lf 8121131109) (lf 7674674287159932289060) (lf 8121131109) (lf 8121131109))) (node (node (lf 1187857) (lf 131950455947364) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 138554572243056) (lf 1466515) (lf 1466515)) (node (lf 66526426882133) (lf 7674512145478718750734) (lf 66526426882133) (lf 66526426882133)) (node (lf 14020088513050675347516) (lf 936856480001851452) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805780631) (lf 102266258800686) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550600218) (lf 124804502355988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 128108608413863) (lf 6789122476433113088020) (lf 128108608413863) (lf 128108608413863)) (lf 3522861)) (node (node (lf 55528894341157) (lf 9298276004821570879540) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 1022435873675477028) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 7231979443291280621590) (lf 1957999) (lf 1957999)) (lf 3309929))) (node (node (node (lf 335897) (lf 1080966174076698682) (lf 335897) (lf 335897)) (node (lf 91277957943850287122169894) (lf 126458065109076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1744981) (lf 1044959922884509788) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 8560226089090658467876) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 810742496027377708) (lf 11879456909) (lf 11879456909)) (node (lf 828761849185206420) (lf 9372081023002843512934) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1117012018962530456) (lf 8117261024846317568014) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 141304359002353) (lf 1153049060707205182) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14698373275) (lf 136351119769646) (lf 14698373275) (lf 14698373275)) (node (lf 8523341883) (lf 1022418280549646358) (lf 8523341883) (lf 8523341883)) (node (lf 66528037642313) (lf 7674674278363839266836) (lf 66528037642313) (lf 66528037642313)) (lf 3326265)) (node (node (lf 15503515811) (lf 12483067962) (lf 15503515811) (lf 15503515811)) (node (lf 5973286981) (lf 140752723427366) (lf 5973286981) (lf 5973286981)) (node (lf 17114718383) (lf 8117423161029972967450) (lf 17114718383) (lf 17114718383)) (lf 3375481)))) (node (node (node (node (lf 548875) (lf 3539327) (lf 548875) (lf 548875)) (node (lf 15637749925) (lf 819276) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 1022438074040942648) (lf 14698504331) (lf 14698504331)) (node (lf 9445818464106941382832) (lf 936836688792485920) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1006739467) (lf 1144030862041055239) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688745) (lf 9298140915524447191126) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704738771093) (lf 7231844329804901122060) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872496543863466164280) (lf 7969849220534656024624) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182836929063844724740) (lf 7896161321232462676012) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107986675349635222) (lf 140752723214348) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 138553297944788) (lf 855761998687207438) (lf 138553297944788) (lf 138553297944788)) (lf 3195149)) (node (node (lf 4228128795) (lf 12080234548) (lf 4228128795) (lf 4228128795)) (node (lf 17248428193) (lf 1022435873004388378) (lf 17248428193) (lf 17248428193)) (node (lf 1958125) (lf 693636810013884438) (lf 1958125) (lf 1958125)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 810743599364210734) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1135023662652096590) (lf 1417261) (lf 1417261)) (node (lf 5302181903) (lf 936853182742134846) (lf 5302181903) (lf 5302181903)) (node (lf 2023651) (lf 8117504229121800667168) (lf 2023651) (lf 2023651))) (node (node (lf 9731940491) (lf 16107044871) (lf 9731940491) (lf 9731940491)) (node (lf 16174686353) (lf 1117012562409193562) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 140746884087820) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854496202495295672) (lf 8560145035292481929272) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1253401) (lf 8855473077860397006892) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 1022435872199081998) (lf 16711622825) (lf 16711622825)) (node (lf 1892579) (lf 8117504219226196017166) (lf 1892579) (lf 1892579)) (lf 3211553)) (node (node (lf 516119) (lf 136351522422836) (lf 516119) (lf 516119)) (node (lf 55530505183301) (lf 1044959918857977888) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584194637) (lf 792716001816215574) (lf 7584194637) (lf 7584194637)) (lf 3539291))) (node (node (node (lf 1630343) (lf 12080701492) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907596) (lf 131948912345166) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 1044959921408114758) (lf 6107603027) (lf 6107603027)) (node (lf 8389566549) (lf 855774093315112996) (lf 8389566549) (lf 8389566549))) (node (node (lf 5435957263) (lf 139646903238756) (lf 5435957263) (lf 5435957263)) (node (lf 31339638579237) (lf 139654889193596) (lf 31339638579237) (lf 31339638579237)) (node (lf 103972048106303450790821912) (lf 5903633721598635327502) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1153060609606975724) (lf 140750776483900) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14563877013) (lf 963865983540903982) (lf 14563877013) (lf 14563877013)) (node (lf 1126004372998078618) (lf 936830092997951508) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076870068535266394278) (lf 8117288049742616723476) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244337)) (node (node (lf 6641602578041397330052) (lf 12482871354) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118210990497987) (lf 140754334023716) (lf 118210990497987) (lf 118210990497987)) (node (lf 7584210991) (lf 8560226081394077073430) (lf 7584210991) (lf 7584210991)) (lf 3506539))) (node (node (node (lf 1106053) (lf 622599) (lf 1106053) (lf 1106053)) (node (lf 97318524510375) (lf 139652204838996) (lf 97318524510375) (lf 97318524510375)) (node (lf 51133264076869) (lf 5903597691702104670220) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800679) (lf 6789194543922755797030) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 98967589650476) (lf 14027202705) (lf 14027202705)) (node (lf 1098977826827436180) (lf 1022398488668962828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1794139) (lf 720654009731645454) (lf 1794139) (lf 1794139)) (node (lf 17249067249) (lf 1153049061109858372) (lf 17249067249) (lf 17249067249))) (node (node (lf 14832378011) (lf 1135002771931299886) (lf 14832378011) (lf 14832378011)) (node (lf 17114325179) (lf 1022431474689376278) (lf 17114325179) (lf 17114325179)) (node (lf 136905372803303) (lf 936830091722719252) (lf 136905372803303) (lf 136905372803303)) (lf 3473723)) (node (node (lf 2751782949) (lf 138550948364346) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 1022424879364341808) (lf 7047159881) (lf 7047159881)) (node (lf 62129454063665) (lf 6789140497428692369440) (lf 62129454063665) (lf 62129454063665)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 810742494416699399) (lf 1138821) (lf 1138821)) (node (lf 8560118009301034123428) (lf 16912449612) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132458688525) (lf 124807320944700) (lf 51132458688525) (lf 51132458688525)) (node (lf 958515) (lf 7674701306558673305632) (lf 958515) (lf 958515))) (node (node (lf 11476770955) (lf 14630838362) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914795094032) (lf 131955757547606) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9003002018649834406084) (lf 738667308729532428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775325369) (lf 1153030368069730352) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12147925139) (lf 9371900847131911159852) (lf 12147925139) (lf 12147925139)) (node (lf 66524279119913) (lf 1022401787338113038) (lf 66524279119913) (lf 66524279119913)) (node (lf 8523571279) (lf 7231979438893234110478) (lf 8523571279) (lf 8523571279)) (lf 3326221)) (node (node (lf 270359) (lf 1135006070466002996) (lf 270359) (lf 270359)) (node (lf 140750240481440) (lf 1022407286104293408) (lf 140750240481440) (lf 140750240481440)) (node (lf 1958115) (lf 6789122477532624715798) (lf 1958115) (lf 1958115)) (lf 3244369))) (node (node (node (lf 565253) (lf 1035923580733145134) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 1144031961552699470) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843418185) (lf 1044959920871243838) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056403) (lf 1153042461624074272) (lf 2056403) (lf 2056403))) (node (node (lf 1171471) (lf 16912449541) (lf 1171471) (lf 1171471)) (node (lf 3959840787) (lf 16643981412) (lf 3959840787) (lf 3959840787)) (node (lf 135804116066455) (lf 1153029266142167052) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007707) (lf 8560226100085774745656) (lf 1007707) (lf 1007707))) (node (node (lf 5972893719) (lf 9298276000423524368428) (lf 5972893719) (lf 5972893719)) (node (lf 16711622837) (lf 140754333843470) (lf 16711622837) (lf 16711622837)) (node (lf 59930162274341) (lf 1153049057485979662) (lf 59930162274341) (lf 59930162274341)) (lf 3260709)) (node (node (lf 1319065) (lf 1080962874132430900) (lf 1319065) (lf 1319065)) (node (lf 97926681115941660810297348) (lf 1022413883442593828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693613) (lf 7010591492808599076886) (lf 7315693613) (lf 7315693613)) (lf 3391845))) (node (node (node (lf 598023) (lf 1116991671687872519) (lf 598023) (lf 598023)) (node (lf 26941189349415) (lf 1135043453861691470) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295916739) (lf 1044959922079203408) (lf 14295916739) (lf 14295916739)) (node (lf 7852433461) (lf 1044925280483246116) (lf 7852433461) (lf 7852433461))) (node (node (lf 3288604689) (lf 1144046255808168048) (lf 3288604689) (lf 3288604689)) (node (lf 33538661720085) (lf 1144040757645852772) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762043093) (lf 675618013457858574) (lf 136903762043093) (lf 136903762043093)) (node (lf 2089087) (lf 140751984590908) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 8043735274921919152174) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 1044959918052671508) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454243941) (lf 7674584206371291693076) (lf 62129454243941) (lf 62129454243941)) (lf 3375413)) (node (node (lf 810742502202318980) (lf 12482887738) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486466154191170060422) (lf 1022421580158320678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735119) (lf 1153011674895384602) (lf 8523735119) (lf 8523735119)) (lf 3408241))) (node (node (node (lf 1646727) (lf 117656804573262) (lf 1646727) (lf 1646727)) (node (lf 131403519221927) (lf 1135023662652227668) (lf 131403519221927) (lf 131403519221927)) (node (lf 102762974726248130400632900) (lf 8559928838321111941132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130775) (lf 1153022670817132582) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422724115) (lf 9371756731943835041836) (lf 3422724115) (lf 3422724115)) (node (lf 12819308711) (lf 1022407284762116108) (lf 12819308711) (lf 12819308711)) (node (lf 1126020867820241050) (lf 738668408241160206) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1157564759124410608) (lf 1153049061915164752) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 10805747853) (lf 837768491972378676) (lf 10805747853) (lf 10805747853)) (node (lf 17114325179) (lf 140752723296278) (lf 17114325179) (lf 17114325179)) (node (lf 1117024664621465800) (lf 8560145015501272629268) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3309885)) (node (node (lf 3288670245) (lf 1144016568390025274) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 936845487771353136) (lf 15638012103) (lf 15638012103)) (node (lf 132507192074417) (lf 8560027928508030550048) (lf 132507192074417) (lf 132507192074417)) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 7046897705) (lf 639052) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 140754334122032) (lf 15638077641) (lf 15638077641)) (node (lf 141303419314353) (lf 8560081971703559094304) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1384593) (lf 139646903238734) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651750) (lf 9150666041026793046100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530437) (lf 1153002877862707212) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 7674674293757002055728) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 9150422824656682041388) (lf 10403111059) (lf 10403111059)) (node (lf 12013854871) (lf 1022421578413490188) (lf 12013854871) (lf 12013854871)) (node (lf 51133398294605) (lf 7674593210272011567118) (lf 51133398294605) (lf 51133398294605)) (lf 3383707)) (node (node (lf 990879889287708812) (lf 98961281613876) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17248542905) (lf 1022408385213284378) (lf 17248542905) (lf 17248542905)) (node (lf 1117024664621220008) (lf 1153030366190682132) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3342661))) (node (node (node (lf 1335431) (lf 11543085063) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 138546787418188) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 124809065988156) (lf 59928551661581) (lf 59928551661581)) (node (lf 111830139851395718072385586) (lf 7674728328156437577760) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7453250302387237781643) (lf 1106020) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702673) (lf 9372081014206750490710) (lf 11879702673) (lf 11879702673)) (node (lf 9003002018649834291348) (lf 1153012773467504652) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303956054201) (lf 1153049059767681072) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 117110136316053) (lf 131952938975276) (lf 117110136316053) (lf 117110136316053)) (node (lf 11511308765289616048152) (lf 1022418280012775438) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1040471) (lf 1153025967741452302) (lf 1040471) (lf 1040471)) (lf 3227925)) (node (node (lf 4228079639) (lf 9371900851529957670964) (lf 4228079639) (lf 4228079639)) (node (lf 13624713411) (lf 1022421579755667488) (lf 13624713411) (lf 13624713411)) (node (lf 1859755) (lf 8560009908611962896406) (lf 1859755) (lf 1859755)) (lf 3227993))) (node (node (node (lf 122887) (lf 837768495663366196) (lf 122887) (lf 122887)) (node (lf 90673421238057828838834188) (lf 819278) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027391120) (lf 1022438074846249028) (lf 14027391120) (lf 14027391120)) (node (lf 9224480056518695862450) (lf 8560081973902582349860) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 79174434898054) (lf 17046683655) (lf 79174434898054) (lf 79174434898054)) (node (lf 12148170899) (lf 138553901154406) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270018969750) (lf 1153049057351761932) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2056379) (lf 990896377800671292) (lf 2056379) (lf 2056379))) (node (node (lf 5972959257) (lf 9150395804158429397038) (lf 5972959257) (lf 5972959257)) (node (lf 34638710399003) (lf 1022408384810631188) (lf 34638710399003) (lf 34638710399003)) (node (lf 108203214782563847118798918) (lf 8559982885914686996500) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309863)) (node (node (lf 11476967587) (lf 9150620987438333214772) (lf 11476967587) (lf 11476967587)) (node (lf 116561655931012) (lf 1022425978070679588) (lf 116561655931012) (lf 116561655931012)) (node (lf 16175177901) (lf 972859988790181910) (lf 16175177901) (lf 16175177901)) (lf 3359079))) (node (node (node (lf 204817) (lf 12483354682) (lf 204817) (lf 204817)) (node (lf 61027123601455) (lf 8855419056655101018196) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698569923) (lf 1044959922616074328) (lf 14698569923) (lf 14698569923)) (node (lf 16980549813) (lf 7674728330355460833316) (lf 16980549813) (lf 16980549813))) (node (node (lf 11879456911) (lf 6641611587432091074604) (lf 11879456911) (lf 11879456911)) (node (lf 99517816152213) (lf 1144052852273938532) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762026649) (lf 5903651735997144842254) (lf 136903762026649) (lf 136903762026649)) (node (lf 1153061709118619838) (lf 8560226103384309628990) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14698111123) (lf 11677761582) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 1022407285433204758) (lf 1564735) (lf 1564735)) (node (lf 66528037642341) (lf 7674638249566820237332) (lf 66528037642341) (lf 66528037642341)) (lf 3227961)) (node (node (lf 11342766243) (lf 117660227125306) (lf 11342766243) (lf 11342766243)) (node (lf 5973286983) (lf 1022435873809694758) (lf 5973286983) (lf 5973286983)) (node (lf 16175194287) (lf 855768595756974106) (lf 16175194287) (lf 16175194287)) (lf 3424627)))) (node (node (node (node (lf 548871) (lf 3441023) (lf 548871) (lf 548871)) (node (lf 15637749927) (lf 1135023662652096588) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 936849884207251512) (lf 6107537483) (lf 6107537483)) (node (lf 9445818464107210014896) (lf 8560118000500578123808) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1646761) (lf 1080980467862077524) (lf 1646761) (lf 1646761)) (node (lf 8781505959233624260750) (lf 9372062998708729348180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510599237781) (lf 1153003977374351372) (lf 121510599237781) (lf 121510599237781)) (node (lf 66528440295513) (lf 936845484885508144) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161240211) (lf 1135001672419475500) (lf 14161240211) (lf 14161240211)) (node (lf 855785096216887446) (lf 1022435872064864268) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14832853205) (lf 1153018271159943182) (lf 14832853205) (lf 14832853205)) (lf 3260681)) (node (node (lf 120957017686156) (lf 1135006070465986612) (lf 120957017686156) (lf 120957017686156)) (node (lf 12416589985) (lf 1022424877887946778) (lf 12416589985) (lf 12416589985)) (node (lf 909355) (lf 1153042460818767892) (lf 909355) (lf 909355)) (lf 3342663))) (node (node (node (lf 1335443) (lf 1080958476085460999) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 963886874261880910) (lf 12550791339) (lf 12550791339)) (node (lf 5436465223) (lf 17181728828) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 8560181050895361425440) (lf 2007251) (lf 2007251))) (node (node (lf 9887797105876965343236) (lf 15436144742) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686381) (lf 136354072559706) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 1153022669072302092) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854497302812229816) (lf 990893079265771576) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14429659287) (lf 1080958476085919788) (lf 14429659287) (lf 14429659287)) (node (lf 1515689) (lf 1022425976594284558) (lf 1515689) (lf 1515689)) (node (lf 843875) (lf 1153029266276384782) (lf 843875) (lf 843875)) (lf 3162391)) (node (node (lf 516123) (lf 12080414772) (lf 516123) (lf 516123)) (node (lf 8338874188302428700867) (lf 1022431475360464928) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941613) (lf 8560027923010472411158) (lf 1941613) (lf 1941613)) (lf 3359067))) (node (node (node (lf 1171591) (lf 12080021509) (lf 1171591) (lf 1171591)) (node (lf 792728653582860428) (lf 16912449614) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131955422724240) (lf 1022431477910601798) (lf 131955422724240) (lf 131955422724240)) (node (lf 8121131093) (lf 8117396144929766834212) (lf 8121131093) (lf 8121131093))) (node (node (lf 1140973581) (lf 136347495727111) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 139654083887216) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 8559955861018387841038) (lf 66526426865737) (lf 66526426865737)) (node (lf 14020088513050675216444) (lf 1044942872669356092) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12416393367) (lf 9297996778346138517550) (lf 12416393367) (lf 12416393367)) (node (lf 94905178115550791936065562) (lf 1022421578950361108) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 131407143297191) (lf 720657308266528788) (lf 131407143297191) (lf 131407143297191)) (lf 3359023)) (node (node (lf 88253503491431971867082756) (lf 9372062981116543303732) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 1022438072698765348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211047) (lf 7674701301061115166742) (lf 7584211047) (lf 7584211047)) (lf 3359083))) (node (node (node (lf 598041) (lf 1144016568860000314) (lf 598041) (lf 598041)) (node (lf 91277957880799342247591950) (lf 131955623329876) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48933972369477) (lf 140752723869788) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 1153035864822644772) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 810742496161595436) (lf 14026940557) (lf 14026940557)) (node (lf 1098979476296319140) (lf 9372081032898448162936) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9150562459341049888920) (lf 1153006176531857422) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 17249067261) (lf 7674737355146901635140) (lf 17249067261) (lf 17249067261))) (node (node (lf 981886983751221386) (lf 138550143057966) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523341871) (lf 124804636573718) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642281) (lf 8117396136133673811988) (lf 66528037642281) (lf 66528037642281)) (lf 3359035)) (node (node (lf 15503581351) (lf 126456320278586) (lf 15503581351) (lf 15503581351)) (node (lf 7047028805) (lf 140754334040102) (lf 7047028805) (lf 7047028805)) (node (lf 1974385) (lf 1153025968546758682) (lf 1974385) (lf 1974385)) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 139646903238663) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 15435874380) (lf 12416589993) (lf 12416589993)) (node (lf 44535388921925) (lf 1044959920468590648) (lf 44535388921925) (lf 44535388921925)) (node (lf 9445818463007429755056) (lf 972865486348320800) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1812045835) (lf 14362402902) (lf 1812045835) (lf 1812045835)) (node (lf 62125695672361) (lf 9371927891819419615318) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510330671253) (lf 7674566187574735667212) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872496543863466033208) (lf 8560145030894435418160) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10182981044251920580612) (lf 8043735273822407524396) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1107989974287171734) (lf 140754333827084) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6107619407) (lf 936826793187835918) (lf 6107619407) (lf 6107619407)) (lf 3244301)) (node (node (lf 270363) (lf 98962758025268) (lf 270363) (lf 270363)) (node (lf 104465954111648) (lf 1022438072027676698) (lf 104465954111648) (lf 104465954111648)) (node (lf 1941731) (lf 7010456384819777716246) (lf 1941731) (lf 1941731)) (lf 3490125))) (node (node (node (lf 106501) (lf 837765197128482862) (lf 106501) (lf 106501)) (node (lf 33538124898341) (lf 14362001486) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364581849158054887438) (lf 1022431477373730878) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2023635) (lf 8560226086891635212320) (lf 2023635) (lf 2023635))) (node (node (lf 11610988683) (lf 16107233392) (lf 11610988683) (lf 11610988683)) (node (lf 8855234388183685070992) (lf 9372081016405773746266) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441649815) (lf 7674701295563557027852) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 1153025970560024632) (lf 2056315) (lf 2056315))) (node (node (lf 1677910037) (lf 9150620983040286703660) (lf 1677910037) (lf 1677910037)) (node (lf 16711622809) (lf 1022438071222370318) (lf 16711622809) (lf 16711622809)) (node (lf 1859779) (lf 8560226076996030562318) (lf 1859779) (lf 1859779)) (lf 3244321)) (node (node (lf 516111) (lf 138550545711156) (lf 516111) (lf 516111)) (node (lf 55531042054213) (lf 140752723378208) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584194605) (lf 7674638250666331865110) (lf 7584194605) (lf 7584194605)) (lf 3318163))) (node (node (node (lf 57349) (lf 98964972798004) (lf 57349) (lf 57349)) (node (lf 1062944631225090188) (lf 136347495727182) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107586579) (lf 140754334302278) (lf 6107586579) (lf 6107586579)) (node (lf 8389566517) (lf 882795691481989156) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214731789) (lf 1144040758115811430) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 1080990361923141732) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691900403601495359512) (lf 6124994650483552600078) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153060609606975708) (lf 990906273405468732) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12416458905) (lf 11677581358) (lf 12416458905) (lf 12416458905)) (node (lf 1126002723126591642) (lf 1022431474555158548) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8781695141208057757862) (lf 8560009907512451268628) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260721)) (node (node (lf 774711505958748292) (lf 1135009369000869946) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023060679) (lf 1022413883576811558) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735143) (lf 1153035863883120662) (lf 8523735143) (lf 8523735143)) (lf 3539307))) (node (node (node (lf 1187975) (lf 1105996) (lf 1187975) (lf 1187975)) (node (lf 97318524510351) (lf 1035944469373681748) (lf 97318524510351) (lf 97318524510351)) (node (lf 51133264076821) (lf 7010402336126691033100) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986798679) (lf 8560081975002093977638) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 810742497637990444) (lf 1204243) (lf 1204243)) (node (lf 1098979476296204436) (lf 1022399588180606988) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6241869851) (lf 7010483402019495477262) (lf 6241869851) (lf 6241869851)) (node (lf 17249050873) (lf 8117504250012521594950) (lf 17249050873) (lf 17249050873))) (node (node (lf 10403094669) (lf 9371981913024715604014) (lf 10403094669) (lf 10403094669)) (node (lf 1564847) (lf 1022435872735952918) (lf 1564847) (lf 1564847)) (node (lf 132506789404873) (lf 990873288056471572) (lf 132506789404873) (lf 132506789404873)) (lf 3522875)) (node (node (lf 3288670247) (lf 139650460008506) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 1022425978875985968) (lf 13490512069) (lf 13490512069)) (node (lf 13577312605488510992464) (lf 738678303845810208) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 810742499986800684) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 17046683724) (lf 1400875) (lf 1400875)) (node (lf 51132727140421) (lf 124807723647036) (lf 51132727140421) (lf 51132727140421)) (node (lf 974947) (lf 8117423164328507850784) (lf 974947) (lf 974947))) (node (node (lf 13624254603) (lf 1144034161046044762) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914660876304) (lf 136353804124246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8117540287063797563540) (lf 7231862344203410636812) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641238745) (lf 8560226095687728234544) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14295408787) (lf 117659287601196) (lf 14295408787) (lf 14295408787)) (node (lf 66524279119897) (lf 1022405085873045518) (lf 66524279119897) (lf 66524279119897)) (node (lf 745551) (lf 7674701296663068655630) (lf 745551) (lf 745551)) (lf 3162383)) (node (node (lf 4228128783) (lf 116560312827956) (lf 4228128783) (lf 4228128783)) (node (lf 1153025970560958624) (lf 1022408385615937568) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 2056431) (lf 720658407778156566) (lf 2056431) (lf 2056431)) (lf 3424597))) (node (node (node (lf 1155205) (lf 1080959577006932014) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 14630469710) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418129) (lf 140754334236734) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056371) (lf 1153049058693939232) (lf 2056371) (lf 2056371))) (node (node (lf 3154255887) (lf 16912523388) (lf 3154255887) (lf 3154255887)) (node (lf 11289668610479358230546) (lf 16912449636) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1108004270019068102) (lf 7674737324360576057356) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1007675) (lf 1153042463234687032) (lf 1007675) (lf 1007675))) (node (node (lf 2214797333) (lf 9372080991117006307372) (lf 2214797333) (lf 2214797333)) (node (lf 16711622825) (lf 1022399588717477908) (lf 16711622825) (lf 16711622825)) (node (lf 107598678076773038304280644) (lf 5903633724897170210836) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309861)) (node (node (lf 1319057) (lf 1116991671688265780) (lf 1319057) (lf 1319057)) (node (lf 97926681115943860034904068) (lf 1022418281489170468) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8389501005) (lf 855766396733718550) (lf 8389501005) (lf 8389501005)) (lf 3424613))) (node (node (node (lf 139269) (lf 1135006071204577332) (lf 139269) (lf 139269)) (node (lf 26941189349391) (lf 1144052852273938510) (lf 26941189349391) (lf 26941189349391)) (node (lf 14295916691) (lf 1044949471014486096) (lf 14295916691) (lf 14295916691)) (node (lf 16980582645) (lf 140748494700580) (lf 16980582645) (lf 16980582645))) (node (node (lf 5436088337) (lf 1144050653720461432) (lf 5436088337) (lf 5436088337)) (node (lf 64324987297813) (lf 1117024657037197412) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441764505) (lf 7010438366023221690382) (lf 119311441764505) (lf 119311441764505)) (node (lf 14093884496544902529086) (lf 140752253059132) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3959644179) (lf 116559910174766) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860077) (lf 140752723279892) (lf 68723570860077) (lf 68723570860077)) (node (lf 66527500755045) (lf 8117306064141126238228) (lf 66527500755045) (lf 66527500755045)) (lf 3424565)) (node (node (lf 1368103) (lf 1080966172667134010) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 1022424878693253158) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523735087) (lf 7674638252865355120666) (lf 8523735087) (lf 8523735087)) (lf 3441009))) (node (node (node (lf 1187973) (lf 119855827861582) (lf 1187973) (lf 1187973)) (node (lf 105015240155279) (lf 1144030862041186388) (lf 105015240155279) (lf 105015240155279)) (node (lf 102762974726248130400632852) (lf 1152999579327774732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2040055) (lf 936839987327369254) (lf 2040055) (lf 2040055))) (node (node (lf 5570207763) (lf 837764093791649836) (lf 5570207763) (lf 5570207763)) (node (lf 12819308695) (lf 1022408384273760268) (lf 12819308695) (lf 12819308695)) (node (lf 1126020867820175514) (lf 7674584203072756809742) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3162371)) (node (node (lf 14832378005) (lf 102266661453876) (lf 14832378005) (lf 14832378005)) (node (lf 140200551866543) (lf 140754333909014) (lf 140200551866543) (lf 140200551866543)) (node (lf 1117024664621465768) (lf 1153025968144105492) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3350935)) (node (node (lf 3825541157) (lf 9372026955618059157562) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 1022435874480783408) (lf 14027399365) (lf 14027399365)) (node (lf 132507191877809) (lf 1153011675298037792) (lf 132507191877809) (lf 132507191877809)) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 11342766245) (lf 963886874261880908) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 124806918275128) (lf 15638143177) (lf 15638143177)) (node (lf 132506789224625) (lf 1153018272367902752) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1646737) (lf 14227767301) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 9298239993616737894484) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311307530389) (lf 5903633720499123699724) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023655) (lf 8560118009296671146032) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 9371783753541599313964) (lf 12013723795) (lf 12013723795)) (node (lf 12819161239) (lf 1022424876948422668) (lf 12819161239) (lf 12819161239)) (node (lf 68725718605909) (lf 1153012773601722382) (lf 68725718605909) (lf 68725718605909)) (lf 3178761)) (node (node (lf 120957017735316) (lf 954862082686812212) (lf 120957017735316) (lf 120957017735316)) (node (lf 12819243169) (lf 1022418280818081818) (lf 12819243169) (lf 12819243169)) (node (lf 909421) (lf 8560226080294565445652) (lf 909421) (lf 909421)) (lf 3162439))) (node (node (node (lf 1204363) (lf 94566926286892) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 1080990361923141708) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 124809334456380) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023669) (lf 7969876233336327274528) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 15435874309) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 14630551642) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 7674638245168773726220) (lf 1761367) (lf 1761367)) (node (lf 136904835801273) (lf 855785088431390776) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14295670933) (lf 136350985551916) (lf 14295670933) (lf 14295670933)) (node (lf 1515701) (lf 124804099702798) (lf 1515701) (lf 1515701)) (node (lf 1040463) (lf 7305793436785970806798) (lf 1040463) (lf 1040463)) (lf 3277077)) (node (node (lf 221207) (lf 117659824472116) (lf 221207) (lf 221207)) (node (lf 14161584323) (lf 1130507970812559392) (lf 14161584323) (lf 14161584323)) (node (lf 2056363) (lf 1153009475603660822) (lf 2056363) (lf 2056363)) (lf 3277145))) (node (node (node (lf 188423) (lf 98965106819124) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 15435874382) (lf 97318390292645) (lf 97318390292645)) (node (lf 131955422724240) (lf 1044959921273897028) (lf 131955422724240) (lf 131955422724240)) (node (lf 2007157) (lf 1153018272636338212) (lf 2007157) (lf 2007157))) (node (node (lf 95667176464518) (lf 17046757502) (lf 95667176464518) (lf 95667176464518)) (node (lf 1532083) (lf 139653412798566) (lf 1532083) (lf 1532083)) (node (lf 1108003719927611542) (lf 5903624714399380570126) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072701) (lf 1044939574134423612) (lf 2072701) (lf 2072701))) (node (node (lf 5973155865) (lf 9297969756748374245422) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 1022413882368851988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 108203214782563847118798886) (lf 6051252713483388846100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440941)) (node (node (lf 12013838499) (lf 9371981916323250487348) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 936838889090973732) (lf 1630279) (lf 1630279)) (node (lf 16980484269) (lf 1044917583901851670) (lf 16980484269) (lf 16980484269)) (lf 3424615))) (node (node (node (lf 335889) (lf 102263507681338) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 9298140914424935563348) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569875) (lf 140752723837016) (lf 14698569875) (lf 14698569875)) (node (lf 16443416757) (lf 1153029267752779812) (lf 16443416757) (lf 16443416757))) (node (node (lf 14026940559) (lf 95669054717996) (lf 14026940559) (lf 14026940559)) (node (lf 101716973625493) (lf 9298276032309361573990) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117012018962530504) (lf 693632411967373326) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 1153061709118554302) (lf 1153040264614051902) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12550627467) (lf 126455514972206) (lf 12550627467) (lf 12550627467)) (node (lf 4228341807) (lf 1022408384944848918) (lf 4228341807) (lf 4228341807)) (node (lf 62129454227497) (lf 1153018271562596372) (lf 62129454227497) (lf 62129454227497)) (lf 3277113)) (node (node (lf 11745435815) (lf 119859250413626) (lf 11745435815) (lf 11745435815)) (node (lf 7047028807) (lf 1022438072832983078) (lf 7047028807) (lf 7047028807)) (node (lf 17114718439) (lf 936833390257602586) (lf 17114718439) (lf 17114718439)) (lf 3473779)))) (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 11879653541) (lf 14362001484) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 1022431476971077688) (lf 6107553867) (lf 6107553867)) (node (lf 8892402629997261095088) (lf 1153022670414479392) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7379454317793767374980) (lf 1117009263874179079) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 9372081013107238862932) (lf 1450033) (lf 1450033)) (node (lf 134704738771141) (lf 6051252709085342334988) (lf 134704738771141) (lf 134704738771141)) (node (lf 66527500640313) (lf 1044931877553012784) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7748434236364146507923) (lf 11543363628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287270054) (lf 1022438071088152588) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16980353243) (lf 8560117990604973473806) (lf 16980353243) (lf 16980353243)) (lf 3293449)) (node (node (lf 2214813719) (lf 1144013269854945332) (lf 2214813719) (lf 2214813719)) (node (lf 17248493745) (lf 1022425977399590938) (lf 17248493745) (lf 17248493745)) (node (lf 811051) (lf 1153049057888632852) (lf 811051) (lf 811051)) (lf 3375437))) (node (node (node (lf 1597587) (lf 1135001673023848492) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 981901273039798350) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 17181925436) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007219) (lf 1153030366995988512) (lf 2007219) (lf 2007219))) (node (node (lf 9887797121270128132100) (lf 16107044869) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 132503030833297) (lf 138553095848026) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839052823) (lf 855760899175579660) (lf 5839052823) (lf 5839052823)) (node (lf 9187586568371679461560) (lf 1044936275599523896) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14429642899) (lf 1135001672419672108) (lf 14429642899) (lf 14429642899)) (node (lf 1515673) (lf 936826794463068174) (lf 1515673) (lf 1515673)) (node (lf 811075) (lf 8117459183229922230286) (lf 811075) (lf 811075)) (lf 3211543)) (node (node (lf 4228046863) (lf 126455917625396) (lf 4228046863) (lf 4228046863)) (node (lf 1613893) (lf 1022435873407041568) (lf 1613893) (lf 1613893)) (node (lf 7584194661) (lf 1153011674626949142) (lf 7584194661) (lf 7584194661)) (lf 3440987))) (node (node (node (lf 1237127) (lf 12080685108) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 17046683726) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 1022435875957178438) (lf 1728595) (lf 1728595)) (node (lf 8121131061) (lf 8560118002699601379364) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214731791) (lf 138547391594596) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 138555109113976) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 1153002877996924942) (lf 66526426865689) (lf 66526426865689)) (node (lf 114852565098911132447113276) (lf 140750642249788) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14563877015) (lf 11677564974) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 1022424877485293588) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135805189808295) (lf 7231844334202947633172) (lf 135805189808295) (lf 135805189808295)) (lf 3457327)) (node (node (lf 99517413499043) (lf 9372080995515052818484) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 1044959919126413348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523751535) (lf 8560145016600784257046) (lf 8523751535) (lf 8523751535)) (lf 3391851))) (node (node (node (lf 598057) (lf 622597) (lf 598057) (lf 598057)) (node (lf 91277957943850287122169870) (lf 136353669906516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972369429) (lf 140754334482524) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 1153040262869221412) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 7822230229749414133804) (lf 11879587985) (lf 11879587985)) (node (lf 1098979476296319124) (lf 124805308178464) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1117012018962432152) (lf 6493974567954688507918) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141304358969585) (lf 1153035866970128452) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10805797013) (lf 139649654702126) (lf 10805797013) (lf 10805797013)) (node (lf 1564859) (lf 1022424877619511318) (lf 1564859) (lf 1564859)) (node (lf 108807751488355205487591464) (lf 8560117993903508357140) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391803)) (node (node (lf 8486285992611741450374) (lf 131953878499386) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 1022418282294476848) (lf 5973352521) (lf 5973352521)) (node (lf 62129856913489) (lf 1153035864151556122) (lf 62129856913489) (lf 62129856913489)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 783720902088310828) (lf 548883) (lf 548883)) (node (lf 15637815465) (lf 16107044940) (lf 15637815465) (lf 15637815465)) (node (lf 51132458688581) (lf 140752723574840) (lf 51132458688581) (lf 51132458688581)) (node (lf 974965) (lf 1044923081459990560) (lf 974965) (lf 974965))) (node (node (lf 9597722763) (lf 14630469637) (lf 9597722763) (lf 9597722763)) (node (lf 11215841098488869093392) (lf 14362116182) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134705007206549) (lf 8560009903114404757516) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872496542763149099064) (lf 1153025970023153712) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 83418980840614172431630340) (lf 116559775957036) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107989973884518550) (lf 1022398488803180558) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8523571287) (lf 1044913185855340558) (lf 8523571287) (lf 8523571287)) (lf 3260685)) (node (node (lf 2214780943) (lf 1035926877187457076) (lf 2214780943) (lf 2214780943)) (node (lf 140750240546992) (lf 1044959918455324698) (lf 140750240546992) (lf 140750240546992)) (node (lf 1941707) (lf 1153006177068728342) (lf 1941707) (lf 1941707)) (lf 3457359))) (node (node (node (lf 172037) (lf 963865986829303854) (lf 172037) (lf 172037)) (node (lf 24741897609229) (lf 117654455763022) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 972881979761164350) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 1153035864554209312) (lf 2023603) (lf 2023603))) (node (node (lf 11611021453) (lf 16644087928) (lf 11611021453) (lf 11611021453)) (node (lf 1466419) (lf 15435874404) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 8117423153333391573004) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024123) (lf 7674728341350577111096) (lf 1024123) (lf 1024123))) (node (node (lf 2214797335) (lf 9298194935630231552044) (lf 2214797335) (lf 2214797335)) (node (lf 12416622761) (lf 1044959917650018318) (lf 12416622761) (lf 12416622761)) (node (lf 1859747) (lf 1153035863346249742) (lf 1859747) (lf 1859747)) (lf 3178789)) (node (node (lf 1318945) (lf 139650057355316) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 140754333990944) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389501029) (lf 1153018271696814102) (lf 8389501029) (lf 8389501029)) (lf 3514795))) (node (node (node (lf 139271) (lf 98962757812231) (lf 139271) (lf 139271)) (node (lf 1062946280693858444) (lf 1080990361923141710) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 1022435876628267088) (lf 14430150867) (lf 14430150867)) (node (lf 7852564565) (lf 936838887815741476) (lf 7852564565) (lf 7852564565))) (node (node (lf 3288473613) (lf 1135039056419192944) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 1117019159478976612) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900403601361141784) (lf 6493929531958414721038) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1153060609606910172) (lf 1044949469739221052) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14563942553) (lf 95664223141934) (lf 14563942553) (lf 14563942553)) (node (lf 9224227823600260169882) (lf 1022435872601735188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870067985174806694) (lf 1153009475469443092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309873)) (node (node (lf 810740302977712260) (lf 954865381221711930) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 963880284776317062) (lf 1022418281623388198) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927759) (lf 7010483408616565243930) (lf 7449927759) (lf 7449927759)) (lf 3285391))) (node (node (node (lf 1253511) (lf 131950455947340) (lf 1253511) (lf 1253511)) (node (lf 105015240155303) (lf 1080980466318475348) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933972254741) (lf 7305550241306580729868) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800375) (lf 1153018272770555942) (lf 17114800375) (lf 17114800375))) (node (node (lf 1543675923) (lf 9150395803058917769260) (lf 1543675923) (lf 1543675923)) (node (lf 12416606375) (lf 1022401787203895308) (lf 12416606375) (lf 12416606375)) (node (lf 104576584816600607743361050) (lf 7674566188674247294990) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249050865) (lf 1153035867104346182) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832328853) (lf 9298276001523035996206) (lf 14832328853) (lf 14832328853)) (node (lf 2089151) (lf 1022438071759241238) (lf 2089151) (lf 2089151)) (node (lf 136905372803273) (lf 1044916484390223892) (lf 136905372803273) (lf 136905372803273)) (lf 3244349)) (node (node (lf 3825541159) (lf 1080966172667314234) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 936845486160740400) (lf 14027399367) (lf 14027399367)) (node (lf 13577312605488510992432) (lf 7231862355198526914592) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 837764097616855084) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 126450683117644) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 114355853721660) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 8560145022098342395936) (lf 974899) (lf 974899))) (node (node (lf 10403045515) (lf 819205) (lf 10403045515) (lf 10403045515)) (node (lf 11879702701) (lf 138552827412566) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406036) (lf 7674584201973245181964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641107641) (lf 1153035865627951152) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117110136283283) (lf 119858310889516) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405154423310975000) (lf 1022407284896333838) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1040475) (lf 7969849201842958352398) (lf 1040475) (lf 1040475)) (lf 3244303)) (node (node (lf 270351) (lf 954862083760619572) (lf 270351) (lf 270351)) (node (lf 140749837828256) (lf 1022413883174158368) (lf 140749837828256) (lf 140749837828256)) (node (lf 1958091) (lf 7010483406417541988374) (lf 1958091) (lf 1958091)) (lf 3473749))) (node (node (node (lf 1220741) (lf 1116988373152940039) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 1080983764853276750) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396576851988690042896) (lf 1022425980218163268) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 1153012775078117412) (lf 1859795) (lf 1859795))) (node (node (lf 5301985295) (lf 16912449543) (lf 5301985295) (lf 5301985295)) (node (lf 1482931) (lf 17046683748) (lf 1482931) (lf 1482931)) (node (lf 972895731106496662) (lf 8560226075896518934540) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2072827) (lf 891817184522125372) (lf 2072827) (lf 2072827))) (node (node (lf 3825410069) (lf 810743595673223214) (lf 3825410069) (lf 3825410069)) (node (lf 16711622809) (lf 1022401787740766228) (lf 16711622809) (lf 16711622809)) (node (lf 107598678076773038304280612) (lf 6789077440436839301140) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162407)) (node (node (lf 2617548835) (lf 1135006070466183220) (lf 2617548835) (lf 2617548835)) (node (lf 109964384813188) (lf 124805576097828) (lf 109964384813188) (lf 109964384813188)) (node (lf 8389500973) (lf 882787994900594710) (lf 8389500973) (lf 8389500973)) (lf 3457381))) (node (node (node (lf 204805) (lf 1144013270325116980) (lf 204805) (lf 204805)) (node (lf 34637904994343) (lf 117661971955796) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698602707) (lf 140752723771472) (lf 14698602707) (lf 14698602707)) (node (lf 16712114389) (lf 7674701308757696561188) (lf 16712114389) (lf 16712114389))) (node (node (lf 5436219409) (lf 1144050653250650119) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337380) (lf 1135039055815114852) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136903762043081) (lf 7674521152677973508110) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304358953151) (lf 140753058463804) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3959644171) (lf 9298113871936450363438) (lf 3959644171) (lf 3959644171)) (node (lf 68723570810925) (lf 140754333892628) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731273498665) (lf 8560027921910960783380) (lf 57731273498665) (lf 57731273498665)) (lf 3473717)) (node (node (lf 10846892702916925472774) (lf 1135009369000886330) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1646665) (lf 1022425978204897318) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 8560081968405024210970) (lf 7449731119) (lf 7449731119)) (lf 3457393))) (node (node (node (lf 1384581) (lf 638981) (lf 1384581) (lf 1384581)) (node (lf 131403519221903) (lf 8855473099850629562452) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974726246480931749908) (lf 5903624713299868942348) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 140748628918310) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 837764093925867564) (lf 10134659219) (lf 10134659219)) (node (lf 12416508055) (lf 1022413881831981068) (lf 12416508055) (lf 12416508055)) (node (lf 9224362949183415074970) (lf 8560027918612425900046) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195139)) (node (node (lf 14832377997) (lf 837768493448773684) (lf 14832377997) (lf 14832377997)) (node (lf 17114325167) (lf 1022405086678351898) (lf 17114325167) (lf 17114325167)) (node (lf 1080992019110232232) (lf 7674728321559367811092) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3547567)) (node (node (lf 7046766629) (lf 9372062984415078187066) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 1022438073504071728) (lf 14564270277) (lf 14564270277)) (node (lf 132507057856689) (lf 8560036935707285307424) (lf 132507057856689) (lf 132507057856689)) (lf 3441021))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 14227767372) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 1022424879901212728) (lf 1663051) (lf 1663051)) (node (lf 141303419117745) (lf 828750296393383968) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1384601) (lf 14227767303) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651726) (lf 9372026969911710318676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510599237829) (lf 675616913946230796) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023639) (lf 1153022671488221232) (lf 2023639) (lf 2023639))) (node (node (lf 14161207443) (lf 11543347244) (lf 14161207443) (lf 14161207443)) (node (lf 16577454231) (lf 1022425976460066828) (lf 16577454231) (lf 16577454231)) (node (lf 68725718605901) (lf 792711603769704462) (lf 68725718605901) (lf 68725718605901)) (lf 3211529)) (node (node (lf 120957017735308) (lf 981883680853688372) (lf 120957017735308) (lf 120957017735308)) (node (lf 17248542897) (lf 124804905009178) (lf 17248542897) (lf 17248542897)) (node (lf 893027) (lf 1153035863748902932) (lf 893027) (lf 893027)) (lf 3260743))) (node (node (node (lf 1335435) (lf 94567060504620) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 1117019159478976588) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939107644646129676) (lf 127558583386172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056437) (lf 8560172043696106668064) (lf 2056437) (lf 2056437))) (node (node (lf 42334217707533) (lf 15436128358) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686313) (lf 126458467762266) (lf 11879686313) (lf 11879686313)) (node (lf 5973401671) (lf 1153018271025725452) (lf 5973401671) (lf 5973401671)) (node (lf 9445854497302812360920) (lf 882806686598266936) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7822230218758660702340) (lf 138550008840236) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 1022421578547707918) (lf 12416622745) (lf 12416622745)) (node (lf 1859683) (lf 7674728318260832927758) (lf 1859683) (lf 1859683)) (lf 3293461)) (node (node (lf 4228079631) (lf 119858847760436) (lf 4228079631) (lf 4228079631)) (node (lf 13624729795) (lf 1022424878290599968) (lf 13624729795) (lf 13624729795)) (node (lf 1663147) (lf 738672806287671318) (lf 1663147) (lf 1663147)) (lf 3293529))) (node (node (node (lf 319495) (lf 98965106835508) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 16107044942) (lf 97318390243469) (lf 97318390243469)) (node (lf 16107839632) (lf 140752723673156) (lf 16107839632) (lf 16107839632)) (node (lf 8389599349) (lf 7010591500505180471332) (lf 8389599349) (lf 8389599349))) (node (node (lf 95667109314694) (lf 126452763508836) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466531) (lf 136355548954736) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 7231790287708884205582) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347548) (lf 140750239547452) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10268893333) (lf 9371756733043346669614) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 1022418280415428628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131407277777063) (lf 6493974571253223391252) (lf 131407277777063) (lf 131407277777063)) (lf 3457325)) (node (node (lf 1351717) (lf 9150666023434607001652) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1022431475628900388) (lf 56630687899719) (lf 56630687899719)) (node (lf 138554573168812) (lf 140747555176470) (lf 138554573168812) (lf 138554573168812)) (lf 3457383))) (node (node (node (lf 598033) (lf 102263641899066) (lf 598033) (lf 598033)) (node (lf 61027123585039) (lf 14227898452) (lf 61027123585039) (lf 61027123585039)) (node (lf 8043744303020015894674) (lf 140754334449752) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135043461982617780) (lf 7674737337554715590692) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10805715085) (lf 9371729710346070769708) (lf 10805715085) (lf 10805715085)) (node (lf 134702322458773) (lf 9372063008604333998182) (lf 134702322458773) (lf 134702322458773)) (node (lf 977398781112287384) (lf 7010456380421731205134) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1148555360443678910) (lf 1153042463637340222) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14698111115) (lf 131953073193006) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705583) (lf 1022413882503069718) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500738601) (lf 7010591491709087449108) (lf 66527500738601) (lf 66527500738601)) (lf 3309881)) (node (node (lf 11745419427) (lf 9298140900131284402234) (lf 11745419427) (lf 11745419427)) (node (lf 5436416069) (lf 1044959919260631078) (lf 5436416069) (lf 5436416069)) (node (lf 16040911023) (lf 140747823611930) (lf 16040911023) (lf 16040911023)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 3506559) (lf 286731) (lf 286731)) (node (lf 12416524453) (lf 14630469708) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 1022435875017654328) (lf 14698504387) (lf 14698504387)) (node (lf 9445818464107209818288) (lf 855771894291857440) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1138699) (lf 1144030862511161428) (lf 1138699) (lf 1138699)) (node (lf 62125695688749) (lf 119861129461846) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307415701) (lf 6493974566855176880140) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872496543863466164312) (lf 140749300006960) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220629) (lf 1135001672419491884) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270038) (lf 1044959917515800588) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 16980353237) (lf 1153022669206519822) (lf 16980353237) (lf 16980353237)) (lf 3326217)) (node (node (lf 2214813711) (lf 981883680853704756) (lf 2214813711) (lf 2214813711)) (node (lf 17248493729) (lf 1022431474957811738) (lf 17248493729) (lf 17248493729)) (node (lf 109412288176133264657432618) (lf 5903651740395191353366) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3440973))) (node (node (node (lf 1597603) (lf 1144008872278605868) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 14227767374) (lf 12550758539) (lf 12550758539)) (node (lf 5436465167) (lf 1022424880303865918) (lf 5436465167) (lf 5436465167)) (node (lf 2056439) (lf 7969930276531855818784) (lf 2056439) (lf 2056439))) (node (node (lf 9887797121270329483268) (lf 16107217008) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686377) (lf 139652607492186) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748167) (lf 936825693676208140) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302006923448) (lf 140749836877880) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 963853893275631750) (lf 1144008871808630828) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2039993) (lf 1022431474152505358) (lf 2039993) (lf 2039993)) (node (lf 811043) (lf 1153030365788028942) (lf 811043) (lf 811043)) (lf 3326231)) (node (node (lf 188431) (lf 131953475846196) (lf 188431) (lf 188431)) (node (lf 55530505150531) (lf 1022438072430329888) (lf 55530505150531) (lf 55530505150531)) (node (lf 8389533805) (lf 747680005542428694) (lf 8389533805) (lf 8389533805)) (lf 3473755))) (node (node (node (lf 1368199) (lf 12080021511) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 126450683117646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 1022438074980466758) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 1153022670682914852) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473615) (lf 138547525812324) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 139654620758136) (lf 1482805) (lf 1482805)) (node (lf 12691760790363645214744) (lf 5682272792713718054926) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9445872513900345131228) (lf 936857579513495612) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416393365) (lf 954858784151945262) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998078634) (lf 1022425976996937748) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076870068535266394310) (lf 7674566191972782178324) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211569)) (node (node (lf 99517413531813) (lf 102259816497210) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 140752723410980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211023) (lf 1153025968278323222) (lf 7584211023) (lf 7584211023)) (lf 3457387))) (node (node (node (lf 79791760605869320014184452) (lf 1089612) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943849737030778894) (lf 138552693194836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 46734814781461) (lf 140753059471464) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 1153049058962374692) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 8043591158634331406380) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 1022395190134030348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117012018828214424) (lf 6789122473134578204686) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 17249067257) (lf 1153042464039993412) (lf 17249067257) (lf 17249067257))) (node (node (lf 10805797005) (lf 1116988373153382446) (lf 10805797005) (lf 10805797005)) (node (lf 12819325103) (lf 1022425977131155478) (lf 12819325103) (lf 12819325103)) (node (lf 108807751488355205353373736) (lf 855765297222090772) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440955)) (node (node (lf 1384489) (lf 136351925076026) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 124806381404208) (lf 7047094345) (lf 7047094345)) (node (lf 62129722499121) (lf 6125057710773940551712) (lf 62129722499121) (lf 62129722499121)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810742499852582956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 16643981388) (lf 15637881001) (lf 15637881001)) (node (lf 42336231399437) (lf 140754334187576) (lf 42336231399437) (lf 42336231399437)) (node (lf 958563) (lf 140748226265120) (lf 958563) (lf 958563))) (node (node (lf 10403029131) (lf 14630821978) (lf 10403029131) (lf 10403029131)) (node (lf 91882494582086001678942224) (lf 126458199326806) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134704470204565) (lf 1153009474932572172) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775456473) (lf 1153029268558086192) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10182981059645284720644) (lf 9298113870836938735660) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1515577) (lf 1022399588314824718) (lf 1515577) (lf 1515577)) (node (lf 745559) (lf 140747018305550) (lf 745559) (lf 745559)) (lf 3293453)) (node (node (lf 4228128791) (lf 1116991671688085556) (lf 4228128791) (lf 4228128791)) (node (lf 140750240546976) (lf 140752723329050) (lf 140750240546976) (lf 140750240546976)) (node (lf 1941675) (lf 6493974572352735019030) (lf 1941675) (lf 1941675)) (lf 3211601))) (node (node (node (lf 303109) (lf 95666437914670) (lf 303109) (lf 303109)) (node (lf 33538124898317) (lf 1035945568885194830) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434573) (lf 1022438074443595838) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056419) (lf 1153040262600785952) (lf 2056419) (lf 2056419))) (node (node (lf 774698310208405636) (lf 16644104312) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959857203) (lf 16107044964) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 1153025967607234572) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040507) (lf 1153029269094957112) (lf 1040507) (lf 1040507))) (node (node (lf 3825410071) (lf 9371981911925203976236) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 140752723230734) (lf 12416622745) (lf 12416622745)) (node (lf 57731139018789) (lf 1153040261392826382) (lf 57731139018789) (lf 57731139018789)) (lf 3195173)) (node (node (lf 158331889188880) (lf 1035926877187637300) (lf 158331889188880) (lf 158331889188880)) (node (lf 97926090784102505085681668) (lf 1022408385884373028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693645) (lf 828744798835245078) (lf 7315693645) (lf 7315693645)) (lf 3375461))) (node (node (node (lf 204807) (lf 98965107015732) (lf 204807) (lf 204807)) (node (lf 1433647) (lf 1135033558256894030) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1022438075651555408) (lf 14698586323) (lf 14698586323)) (node (lf 7852564533) (lf 990882084149493796) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957261) (lf 1144046255673950320) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 1135033558256894052) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441764553) (lf 6789077437138304417806) (lf 119311441764553) (lf 119311441764553)) (node (lf 1139548161054703836) (lf 140751447654460) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14564139161) (lf 1035923578652573742) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504365) (lf 1022438071625023508) (lf 33539064504365) (lf 33539064504365)) (node (lf 1908841) (lf 7010501419716539875348) (lf 1908841) (lf 1908841)) (lf 3162419)) (node (node (lf 810742502000967812) (lf 981886979388588090) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035937878814244998) (lf 124805710315558) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927727) (lf 1153009475872096282) (lf 7449927727) (lf 7449927727)) (lf 3375473))) (node (node (node (lf 1384583) (lf 139646903238732) (lf 1384583) (lf 1384583)) (node (lf 97318524477583) (lf 1117009263874310228) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995510293) (lf 7674485122781442850828) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 8560118003799113007142) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 9297969755648862617644) (lf 1812111379) (lf 1812111379)) (node (lf 12416606359) (lf 1022405085738827788) (lf 12416606359) (lf 12416606359)) (node (lf 1126020867820241098) (lf 1153009475066789902) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17249018097) (lf 1153042464845299792) (lf 17249018097) (lf 17249018097))) (node (node (lf 14832328845) (lf 9372080992216517935150) (lf 14832328845) (lf 14832328845)) (node (lf 17114325167) (lf 1044959918186889238) (lf 17114325167) (lf 17114325167)) (node (lf 136905372803241) (lf 140747420958740) (lf 136905372803241) (lf 136905372803241)) (lf 3277117)) (node (node (lf 7046766631) (lf 1116994970223149114) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 1022431476434206768) (lf 14564270279) (lf 14564270279)) (node (lf 13577312605488510795824) (lf 7674584212968361459744) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 11543085061) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 131948912345164) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140365) (lf 124808529051708) (lf 51132727140365) (lf 51132727140365)) (node (lf 811091) (lf 1153025968949411872) (lf 811091) (lf 811091))) (node (node (lf 11476787339) (lf 1089636) (lf 11476787339) (lf 11476787339)) (node (lf 132503030849709) (lf 139652339056726) (lf 132503030849709) (lf 132503030849709)) (node (lf 9002984002601856041108) (lf 1153011673955860492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303956185305) (lf 1153040263674527792) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12147957909) (lf 11543543852) (lf 12147957909) (lf 12147957909)) (node (lf 1405189058262892584) (lf 1022408384407977998) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 8523538511) (lf 8117423154432903200782) (lf 8523538511) (lf 8523538511)) (lf 3178773)) (node (node (lf 516129) (lf 8855392017465150701620) (lf 516129) (lf 516129)) (node (lf 4765294659) (lf 1022418281220735008) (lf 4765294659) (lf 4765294659)) (node (lf 1958059) (lf 7231844335302459260950) (lf 1958059) (lf 1958059)) (lf 3490133))) (node (node (node (lf 1351813) (lf 1135002772535476270) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 1135026961187029070) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716465226405969936) (lf 1022431477776384068) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1859763) (lf 6789194542823244169252) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723237347941498886) (lf 16912539772) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550840499) (lf 131956831289446) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068054) (lf 1153035863212032012) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2089211) (lf 936853181466918972) (lf 2089211) (lf 2089211))) (node (node (lf 5972893717) (lf 98967723868206) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 1022405086275698708) (lf 1531963) (lf 1531963)) (node (lf 107598678076771388835266596) (lf 675621311992741908) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211559)) (node (node (lf 3422855203) (lf 1144013269855141940) (lf 3422855203) (lf 3422855203)) (node (lf 954873085387358340) (lf 1022421580024102948) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315497005) (lf 891795194289553430) (lf 7315497005) (lf 7315497005)) (lf 3506533))) (node (node (node (lf 335877) (lf 12482723845) (lf 335877) (lf 335877)) (node (lf 26941189316623) (lf 119860995244116) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 140754334384208) (lf 14430134467) (lf 14430134467)) (node (lf 16712114357) (lf 8560145024297365651492) (lf 16712114357) (lf 16712114357))) (node (node (lf 9731956877) (lf 1144052852743716988) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 1135043453861691492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136903762043033) (lf 8559964868217642598414) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153061709118619886) (lf 7674728344649111994430) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 6107389979) (lf 117659421818926) (lf 6107389979) (lf 6107389979)) (node (lf 1423205656064114732) (lf 1022401787874983958) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 66528037642343) (lf 1153011674492731412) (lf 66528037642343) (lf 66528037642343)) (lf 3178809)) (node (node (lf 10847144904496058220550) (lf 116560715481146) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4899528773) (lf 936839988602601510) (lf 4899528773) (lf 4899528773)) (node (lf 16175194343) (lf 1153018271965249562) (lf 16175194343) (lf 16175194343)) (lf 3482023))) (node (node (node (lf 1646725) (lf 1089614) (lf 1646725) (lf 1646725)) (node (lf 105015105872015) (lf 9150621005030519259220) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400518164) (lf 666609714691473420) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783959) (lf 8560145025396877279270) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403094675) (lf 102266124582956) (lf 10403094675) (lf 10403094675)) (node (lf 16577405079) (lf 1022418279878557708) (lf 16577405079) (lf 16577405079)) (node (lf 1126020317460381850) (lf 1153011674090078222) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227907)) (node (node (lf 14832279693) (lf 9150422829054728552500) (lf 14832279693) (lf 14832279693)) (node (lf 12819308721) (lf 1130491477735243802) (lf 12819308721) (lf 12819308721)) (node (lf 1117020816129196200) (lf 1153029266679037972) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3227973)) (node (node (lf 3825606697) (lf 9372080998813587701818) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 1044959919931719728) (lf 15638012101) (lf 15638012101)) (node (lf 132507057660081) (lf 1153012774809681952) (lf 132507057660081) (lf 132507057660081)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p26591 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c4c59c8143006602440218c6d1f821b1c3ff87df0f7a14f429d81f904760fa403780a91f872a443834fc188d2319c0a186390c4e140424c8f5118a60f8c26a87a38f461f9c7b4c733036d31b636083c30a22312463684710842281a4dec6c11ed203ac4de84d9078614446368c49162610847de8a0e9ed31a942bb8f689f7f297c2848a0e9f7b141c2828a069ed33da47ddc04f009a18bc31d83109ed302347a7c4df137b1afc4de8a8f951e305e5268513153d2a3e28a8519146526f636086bf12fb2abc51d851f151d0e6e41385710aee215c2cd897d0c1e0cbc1cd48cd955a28642818a6e87370e6c1b9862f0c7623344b58f6913792d767a78710937b18bc1cd863b119a26f45f58b3904be300a4dec6390c5e0c140f6802f07ae13144de439b8c5e189c3558c3b06c62d7460b808d02aa0e6a60bc36301de0e6a5aec3630c7618bc559c04d009e0c52551c6570fc71fbc3f1862294b71f9c3d1471b8fe61c6a4dec6c10d7e26f452d8ab292fb25f43178627065e1aaa4bec97d0d7e2b4252dcaa30a26296a3cbc79715231fd438849bd937a2a4428f8a3e92fb1b04556885712fa137c4dec515153925f645f8fb4925b0554480c0ed01192336026804f0621219e1ad8359102d209e313862f065e1aa219ec8570b36209c19e82130aee182a42bc62f0b36189c2ba860908021a9a19ec827067a219c46686c3185a0ac442b4867904e0cf42d2859b0d86183c55d8c2d10ae03ac128833910ce24044be486786b226f242bc33910ae3cac432835910a5215e433835910ad233e077808c904f0cf431786270d5215dc2ba8826919b23344678fb4904f305c6168fbb104e0d5c1ac82d5125a3ef45ae4fbb8b361b0c43388651f763efc04648278c7616942cd8627137a0bb401e8827119e02347da8fbf8c1e03bc1ce482786b600f47de8827011a3ed40dd839c9f7b1694155839d02f209424dec857137a214c1ad808d1f6a23cc05a8250867b18ec31786c30c4e30b419e86ab182e05540a882ed16ba0b544de897d073a0d6c15588f292030d744804fbb90ce21947da4fb98e6e1c1a385c70b02261f543924f5580de3d543d242ad855a02327dbc15701193ed615882af01190d2610f835b06913ece14f8fb18bc60a1a251c6bd0a1e3c0a24dc49b0c56128a7d2c6c109f613e42ce8fa49f5f1afc33e85e50dc10d3e1a786e09f5b03c40464fab8efa1dca7d4c29d05053dbe14e82868f8f1f7c3e348058b1e3dbc3b846db900a1dac30ec6b70db618741a24fa7888e1fda7d2c6330dcd3e8e2d0863d09f93e861e485429e331b0c1158f189f3f038c0614f018b821bd43684eff87fe02321a9c6c31dfe0d4c78082cb059a3e22791c6c30da61b543168f229f3b3d540374eff8d86169c116822f1dfd3e6e39987638fce1d8a3d3c7a70ecf1ecc3b34f998a9215fa1a7c635069d1f3e3e7858e9f2f178436f4f878cfe1b7a4d0c6c30c820b2c1668f8709fd1fe632889a08e031c043fc47038e061fdc3644f958cc2143c369435186da1b0c16283509eaf01bc7ab83228f570c5c146839289d3123c0c244e589ca0224274445988b2116c01844c38f561c0c3eb85f6897b130c31984bc9f271adc3638f791f231adc33885d30db51ba637486e09f1f14c429a81ec8f971c0c3e5858e9f1b163c3fb88070f953e2e36183529f1310447c3c40f00613e16299853500613e0e3ff87918fbe1e4278cc36f1e313e062fa87f90ff61f627bfcf050fad3dd62d98f750bea1d2c40387d69efb17347bdc6b70db53de67b288049eef02f41374f6d858a3db23e2c7ef0f893dd610e828f04d13dce2cf859b069d1f363e6858e9ee3163c3d78f6f8fbe1f3a7b6c59f0b360db41a74f6b855609327b4c0e501893d9e3d58f65900e1fda3a6c7df0e993d8e3a687df10193d8607e81269ebf19ec7aec32f0d593d6e1908f5980de3d5e3b28f558faa1c2a7a9c2c90c86041c1874f5187420f5a13cc04f0a8e09e40f642f3807e08140e081d485d30ba431682f29e9f1fd43984f4d88ba13e27a5c06500be024c0544f49857e0d3a7a3c687025d3d1615e830e9df71a1477d4f438382074a1d3c051074d3d0629983bc9c57081c102824c9c4f3d0471383e71c6538867108e2b07be389a710c3e507d638821d3c3a707a93d061f783eb1c4537be6f78dfd03e237e26f7c1f703fa37ba79fc04f0412023279ec1ff06390006007800103f6072a79dc7f50e9d3ce6300844a9e6f01441fc808c9e6b0e0c1bf8e049e6705e41784f3188061a8430085808e6f1fd439b47858fe61e12797c6bf0cea3cb62f483770dc13cae19d833d01193ca6201808c8b0f161c36687f70e061dac3f083450b1a188a2c3c5870b12188c1a287e30fde1dba793c67909ba12ea223c8070ed5078e163832b03c60c32220c441010a111a77ecefd09fd3c962e282509e2714a432b85b91e253c8e2cb834e9e431a1c3214f1d8cb61af42868f1c9e3f057c1a64f1d8de61b4a78dc6530b7a0d743644f19858a0d3a78bc8090edb1fec3b64f15856e0d12789c1c90a7d3c461628f0f8d860d3a786c58f10121f363fd87cc9e17191c2dd86c89e130e841f9865d077d3c1e35c815f06913c1640388049e07198436b4f0189fa19041a94eff89fa3bf6231846500613bee29885e703d615522bdc6810dcd15e62bc808b0af5) (q (ReplayFast.packedGroup 6 0x170c63347d1809e24023e7c21310691f0e162882686931aec1a446e98d7e1ba23dcc3811e6914ee294853a822300d408845438a56150a0e5c03703950ede01c83b6877300e41dc40ad806602b2054c033015102ae01980aa815f00cc0574129808a04a208ac035022902fe02180be83bf011c0ef41dd808e077208bc035022d0eee01c83ba83c3011c0f04113806a044a1e6c04907990f3e02483ce879701241e545458a5615123dac7fb0f711c3e403870e8f0f201c3e147818faa1e0239cc7d50e711c563ea87148ea71f543a9477f8faa1e1a00bc7e7002d1df63f3877e8e831f9c3a047238fce1c8a3a4c77d0e911e7e3da879e8f271ed43c947c98fbe1f3a3ddc7df0fb91ece3f787ec8eb71fbc3ad479b8fde1e6a3c1c7ef0f751dee3bd87828f531dec3d4478b8ef61e2a3bcc7b30f911d5e3d987788eab1ecc3aa47438f661d0a39dc7b30e751bf63fa86fc85771fcc15d46fb8fe61bea39ec7f30e79188e3f286228e1f1f84311458f8fa6163a386c7d10b1d0aee3ab82ba80df1c3c03747078e1a01ba382c70700dd1bfe382806e802f1bfc00b46fd8dfa005a7e1c3b50b6e195421380a504a6071c29f43458d760d121a6c6bb06990d1e35d834686971aec1a546c78d6a1b1a366c6b50d993c2e35a8f0a89eb1ae427a453d8a5214f229fc5290a7d028602580a090431afc4104f9f80963e7a7d9c2231f653c0635e8f009f2f1afc7cb4f878d7e3e1a7a3c04d1e8d09e610382789e071af47814f958d7a3e527b0c03d1ec13d460288f509e9b1b047a64f498d863d227a1c2051e853cc610b8f309e5b1afc79641ed809e07b21ecc05107b10f6e02883da87af01441eb43d580a20f52371c6bf0dc51b8635f86e08dcb1afc37246df8d7e1b7a373c6bf0dcd15ee35f857a83a700fc0e944fb8d8213ea27cc6c109f10d56361835489ff1b0427f44f78d8213da27ec6c109f91b4e35e86d2875714cc1d540c78096031a2aac5310aa904be026812e818b012c06240c180960302061c04b018502de01d80b6824f00f409345538a62154a2a8c5310aa1153e298854e83a300fc0e841d9807e07620eac03f03a9075e01f81d6877b01041de43c180820f021dfc041077d0f0e02083c29e371ad478d46d78d7a1b5a36ac6bd0da91b4635e86d08d9f1af436748538096214a419c6b51065008e01f80229f471b047d14f8f809e3e3a7a0c0411e813cbe3778f2e9e1301047844fb9847a08e464f46fb8df6005a7b2c06f02221acc3834f4f87b214cc1d4864298a7190c08688ba88c3168c117822d0c86117e22f8461006122ee2d188ba93cf04fc01c8f4e917716840518f8490cf062c0c28097016d21962e9854490a7039405048438c5218c435340a18142030a419c6b90d76279a418c5b90392090240ec05109792056294852b15ad0cce199812b06211ac633c865d09b21aaa357c6af0c4a1ac2408c65d08ae190a3b9cab30056040c0f68314804701dc01181d48e071dcc3be881080e301c4152832f06e60e5219ecf050f6d01c601e803f18a60cf445d807110ce3d947dc87031062214c421885d0b6a193c110881c8e070cf47b28fb9117601c443386530e0616f440a883710ca234410e881d86ce3f2a40ac33d117601c44338f650e0607247dc8815106621041b48fc2902b0cf47dc881506ca0dac4354815807e07247304703807600fc40a80710e060d9440e4f65917601c44338f64902b319c40a481d807600fc633881c90cf00ec01f8c6710ce210c1ae881c9ecb0d8c0388fc70b7a3d94418885310860874327837510ba3f2e2ed86db8d6a1b6a7e4c13d1eb53d961978f649f8f00ec01f8fc718ce205a7e3c3630e0701c401d803f18ce194c35a8815103a20943ca85b50e0515c631584b10d5501c6038807d003601fc00e85709f8700fc73047598a521edc3ac853d05ba155c18b86a89f77193c2da86c98d6a1b222b8c67b065e0b141b68827061e3e3c0f685710bbe1abc2a784b307a93ee633a88208e8f1f7c3a34f65807a00fc78ace5b1aee0b5c75746cb8d6a1b2a3cac2211e291b6e3648f650db51dae3ef87948e071c0c3b54f4f88ea3f1a633c2ab04a920464088f9098bf115c25047bd85ba1d763de87df0eb91d163dd87ef0e89314e19c82e898930fb442b474b900e1d2a5bdc53718dd26f60f88be690af3f0c0374827865e0db418648218bc21b822d2c32f0cf61aa219ec33d007600fc41385a510ae18141278605104200ec01f89bc96271f7c3de49bd98062f4411d8b1290af0cf4437803b0082317c624841d16251c263f3870900dd189e0378fb90395166e3dd87ef0ff90e6e0a5808c867b209c19e839b0b36183c42b862f0c4e0ac47da8f2b1e9e1aaa480c27503d91cae3f9872a906b054c480439b809601447dd86a5073620d462f8c53085a2ce241ac639009a014431784c110f2319c2558c52873701345bd433d8736209c42b833d0c5e189c4de86ab0c0a20d47954beb88ea1c2e385806e906b319c60186390c5e16942cd804d0096013c0288b7b16722fac1428c530982097c25588349f8f31b408987218f421ace3fa8720867b215c19e8827073626f430285710aae1a2403980c901d603bc07286b29e77141c50d47118e223cec14d4fc586b223fa7e0c8f906b22412636c3e909a91ace32785b50a521acc6018c67176a) (ReplayFast.packedGroup 6 0x82c7cc48cb8d1a14dc465510987420efa882ccff212b0b5c29b8854907b011c68280491a5e2ce441e814d09660fdc275804d06120c0c17e86a90a923d3a25cc4b70972190a41ec0471a0a01246978b39166e20f446ec4b70972425241ecd37008e34140248d2f221215248828d39060a0bf40f58d231f5e343c346883d06d62372884c0471a0a01246978b39166e0c24181864307520f6a883c08907b20ea41849094a20b15242a686a6a2073d1c84a4f61828e3d8287dc1c103a1403e1628685061d0b2e165900ea1b7192486d49a18cea43ea3f2c0e11fc108be32089a0845b169c116822f0fc9184e01581d48c23184c2c88610a203196c78050ff829204ba87ecf6709e943ee1b890f98dde1b823c3c5cf0a56157c3c350f78ffe1eec2f949a189fe10444d04f698e123da287ac5630d1d411e3619046a1e707b4186446d81aa0a540548a910e9d0b7e3ad87b30fc60b7c2368692a1e31a443d987da8f5f2c4c3d750ef8f261efa876c21103b143ae1ff83c2a1d30ffc1de50e78d7e1a04872c2bd0c85438e10f8344a1c31a143214f7f8b9a19ac2b18f7f1ef5437e20783bc9fc720344058b130f6614f434881c71fc5435686a880c8f6b1ed43ec5073a0e6202a86ec4030891436e2b1853aa0972c4c82550d985860464176422984aa09440e682290061435e22b850b202943563dd85f4a1a7194c1ac86c89eff3dfc2f950d18aee01c404650cf922a247428289268d2f1a6c34b86428d331a9434c82fd0aa1041e08381050c85179e2f38282a19b430c37f5099829a4262810c57d2042160a865c11121930c74863c7670e4d42ce1ef839f022642cc1db50c5805e0ef2861c73d03ba095c06050c18066035c37f47a380da01a403287a3099d42fe1728126a17b1a94202857e8e5f1e2c39747558bca1b9a14bc7070eaa0a5a3bdc3b70ef61c6285dc0f1089542e604084eca16f03ac22450b58c4a18cc24e50b38ef61ca2858c15509d942be0458083089142b63528580a15705fc1294f818b5e3e02854c3e50e11429e34285e703d61542852c5950b4e0932851c5c50627198c36b430b862618d418550a189061234321507581be41d284fc1090c85427607a8112838b07140ea473b80d6019c03681cb0e761c9c38b909b82220034054508f80d6019c0078013211d4266259812ea12f0bfc17b8642a12b0c0c32150938e761c5a848c7130151423e0549059a0b2044a846c0f70225422e3598112a10f421c08b508983be1cf439a50878e761c9a842c091017d420e04a80df0185187678284470c39420631f8631062141fe7bd8f179e2e0d1283ec20d03a93e067c086c6a0f7199409282ed05e241e610781d2a0ef19ec1864eff80823bfa83ac095016d41ce3d98690a0e3166c29d4ced81b6034467641e183e60782837c3ed18b141b66268be30a82318a2b7c7070ef215ba835c5bd0ca21b22834c22104d91fbe1f987eea0cf06f40e55065848e074a831cb5905b22f32830c6c3058a3c8282fc0e1018941760d08cf2a0b716dc81750598e2a1c9282bc40b084d41564d78ab70392248a812c67b2049414e0f58314a0a3040c097504f8d020de43704f0784423c1a823c2c50c85267e2e286d08cb31964823899ea09b0b141b68f0ea097071c29e50498392195c29e50478caa26e27b9c3590f290d3e37583711ee60d3c3685045865e196c35550438cda1f8a820c6630da140fe16381eca07b0c9415e90108fbf0d9411087b11f561f7a81dc32f0d6140e615e832905d540de1118250a06b088c1435033839a07b2818c1c905b924ae2da85bd125540be1da853ea0230494808502d8ea21d8c19150238ca616f4811502b8b762852814c6ef0cea1b8a813c0950061401e2f49006a04319dc2aa436f86de4082812c65f06721aaa811c35d0d991fce2ee87f2a04308ac7a4501f8ca61b2a80ec0bd0bba09b280dc7750e46044280cc08b010e13ba80bc3a1093d0d3e2c88597069d3dce312862d1ee61b8280ac665024a1272809c3f30779404633282eca01f08b4787500d857e0bb2805c67f0dcd40261c386e6a00f0ddc37350058d661c12801c08109dd400610f82b706953ffe2e286d69ffb089c7874ffb8b6a193c363409f813e031a7fcc2271e913fde33e85e50dbd3fd61b78fd09fe719643f14f799ef21b227f8c16906a53fbe1d083d49fdb179433e83f7080a153a7f5c5e50cfa15542a7820b0b053fa622a84989fcf06346e74fe582063d1a3f0c3b70ef601ba3c3c7e10d1e1e1c3f44fe3862e0baa7f0c09d01813f7e32d8865080a1aaa7eec65d09c21aaa7edc6490ab61a427ecc2271f153f5e0e487589fab02740634fd39c7638dc3468e0c85331c1c3aa82988ff716dc3fd4fd184563c3a7e7c1290e561bfa7e6c09d1f3d3f2e04e80c29f8f19d436f4fa185460a840464f7588ae13da372c3770bd21b9279ac2b706991e7e23c879f0f7d3c7e2dd86c69dfb03940624c6783fe3d6a480c20d03b1219632d86a8906b08542be482785520a9c04648118e0e1d5414d480788ba13da3fdc3b50a751fd607180c48fe708743e447ef87420f623f6c4c90d1d1d6632b87588b0f1ad42c3477385921dca3f3c28f1ee91f963608efc8fc319cc7d0434f8d7e0d3a3efc6bb1e3d1f762958864866719e419945718c6615c23eac6c110211e5635d87948fa7))) (q (q (ReplayFast.packedGroup 6 0x13ac2e286290da21b5c3628a2902fa05fc5d08b3f01ee0d7c5cf901b85aa04f4088435f97421c5c3ab823107060d7c1a18ba29453406c38b875709d6171431486d115ee0e3c514501b8e2e1d5c2e286290b461b440528251071a28a62e285a304a2094c83e82cf0c5218fc27586d704621b14176817b09870d845d0446f880242ea211ca250a62444456a8ab114422b6c23785cb081613d420e8423098528962988a2522220ed45148a278ab2289a512c5630ab628941da8a7c89d7171431486d1203613aa896c531224726dc4dd855f1371443e3b0831ca03718fc29886310a6a0e3414e82a7070e43ca5dbd12d188a0f9c62c49bd976e26f45e64beb85b2419a5ebc6030af113ae2e286290dae14cc28783c10b46450c368853104621b14128824d02ee02cc0bf912f09d61bd42bc4a55828604ec5aa44eba21e2f5c5e984eb17d6304c5ac820f203513ae2cc8131028604d409d8b55167613bc27584010c1a29525f5d12317d62d1c5a68b43168a1e9c1f5804701b20b3c384877506c12fae891901b011601dc043820f1f0a13bc5f68c0717aa03cc5f58c0ea03714d40ea82cf226a406c07b80f516bd44d60268f8501e6406a897c5a3228618f431f8629009e0bcc7c282ed05fa04325ebd123184e2fbc6028b871692306c10080d90f4e04ec07b83eb059e04443928f9d008e01145eb82fd16d5443e891863f0a6a18a418b814105da075401182f30116021c0f78f8509de03cc8878c2717de2d2460d8bd718462fae06c83eb008e2faa887c141062e448c8a2914705aa44bc8878b45008e0fc406c88110bd642dc89a514786c21dd43b18723064604443468b54a28b05048918bff188a2d645f38c6301b20b54088804707d2401288ec0df2239450e01f803b04a5406e80d8360a26f168c31f85350c5209441268699226d45067ce868d0eca0c8a89fc0d3227b024c054507d8a6a41f289dc151091613ba89cc0dd019e2cba89bc2ed03a944d689185310af205148978047226a2d4c5ac8b4507de03742f88810a26b14c42bc82d5184e306c34684752221443e6078c2305aa2d524e3c5310d1a443a4e1c9c7138544ce16c899ca26344c45a482d3168144c616a82d7177944be5eb82d516852ede0fe81f7176d44b61f783eb187d189e0de8626a24f449c382512b81a6036c58451298e121c14389909b8d66426a893c6b3022d449624983c0a24700d401c8b4c9ecb00d47b24a2b8c6218f425d8b3f17562ea45d68f551455448617287a6a23f011c0218b1ea23b025406042978be20a5a5e9cbd317fe07cc5f34bd3840207dc5e9511b808e21545f34a558a622d645a98b45168617c45a7842b0a82295288ccb4f09562cea4f3c0f713cd445e3e487710695445612f8b34a227315c2f88bfc9eff16b47bf4a2b8856129c51551118a622a0c53fca770ab229fa887c9c31376271e2ac89c68f4f14d43d3510da21a2ad42b18abea21b156c2af8ab6a21314dc5d35107809201145b7510581b2204284ac6310c7a14c429983d709813f7629a8f9984220752632cc4708ea31927aacba708ea2eb246ec533090e0efa3bcc7790e0d0a5e12f829691970fec1de4699807a1a62458c55911532f345ac82d71825229e16b8bca913f0fec85b488d8a6201e403b857c8e070d9c381879490b314c403f807d007615f42988041114e227c457855910de31a458784211889215629888a111521564458484985e60a0a41ec0eb08851fbe2928a328f4f083c0ea477f973e2e6416b8b3e8d3303fc04b8f848a9b14c404480870af9152e0b38163006112e62e6866b1ef5125e1fc8f9880b3011402c8ce086133d54267430386421e9c26842e78b22165c14341238efe1e9202cc049008e34bc68281230a92152c2a6849700b21a9c34c86a880b301640238d0505fa343c0248d2f0246152469c82f319fe0b9c69b868d10b20b4c68b42e7808e341402c82f319fe2cdc59c80491a5e048c2a684970a9234e417383030c8642842428308892f012469780471a0a048c2a48d390a9a01641738b39166e18b417e82f31a1e33fc24b8d3721421244184cd2b212a3332091c05905ce011c68280491a5e013459c8b3706120c0c17e8d0f024612cc25c86b11a6e0bcc41e8cff092e34e2091cd0f008e34140248d2f0fde34ac424865d05e633fc41e8d39092e14dc69b88550922048a41ec20b107921260248d2f0fde343c0238d0516723d3c1fb83f91fba34dc1798d391a56232c67f483d87f215fa24bc65d11961a346958859092e048e16b8ccc80b3011c6828b371672012469782e70cca23741738665008e34140248d2f16722cdc02c883d029605348838d0f1a6e15243468d3880b30b9c1678469000e015c41e812300b233343d086b3022920f61738665008e341459c8b37060a0c2417e8f53025d0166173846900ae01640a684d51a6d0b9e0238d05009234bc41e82fd1a1e212432f84eb1a6e22341fc83f31a720b9c695488d8cbe011c68280491a5e44246958f991a720b9e34688cb111a33fc23a82e7199913ae0a684b307ee13aa424c0471a0a0bf4687883d009234bc7b08ccd109234dc0a684b307ee13ac784869b1a560bcc8828d3890933d8466680471a0a0bf468780491a5e212423a8d2b07e64432424c0471a0a212416b82f319fd443602491091a5d442e07784429f33) (ReplayFast.packedGroup 6 0x4342786c6b71e19134609f84d0a12707c484950cb8b2644da361c13d2195118636184609e9f01447a74dbd828a36f2845cf8f211542f610b90bc8fcf17443f34db187e236c2643c13d190d233e02688cea2af0c948e150b9842642e28a9c13d22ad151e105854697d707c45f550db8276044a856c217215919662348658a08b1bcc8224fdb8cda3f6a85fc14722e9423e1089152a0cf07c483350878b5a436a275c59309d542160a790bea0cb032c8425037841a4192676c0dd19d924ae2d7892a8fbb19c43ee47d1840e1f423e1c67b0f851ba62f086e880b3010c02c48dd87fa23723aac67d0ea93d461f98f509e8700fc7a14f0d8a563c347c84721827e1c8214fc29f206d3ede7d588030d951bb633a86ec9b8b111c1a2458994ce16dc50345858b0a162483f4dc384263eda0e8c20d03a136fe1f680dd0dfd048e2538dbf0246133a6dfc4a708560f2a6dec68d064104e602281390e1102fe00880be9b6f03947e54db1828a466a6d7c0390efa1c2400583b69b4f038c7f044e989d236f41f38dc107ba110c2748dbd07ce47446e0473ba11e1cea643c2d7022d2d765ae81b689d347346df83e107ca37046e291e1239a36fc1f08dc109d203bc1ee844a89d3321c8ee91cd1b7e0f8c6e1848709d134fe108806b0d6634fc11890ed03a60b3c0179193022d34fe108806b00ce0f7484d82cf218a0752643d1cd1b7e0f946e283e11b820f8c6e1806b00da4774234848f1a7e477c6d391d9042e082c10a8db71b5e36c416b81bd239e321c04b91d70462421c83351e18c02371a8ecd1cd1b7e0f8c6e183e51b8a0f846e083dd23b1477e8e68dbf07ca37141f08dc107c6370c1ee821123b147761ee83c2a3b719e426251d99b8e180434f8582a3af03ac05b4f29842a3ca28e8c0ef01ca47428eac0f1042a181415951d387420ef28e8ccd9033a366a8e7c23b0e7547361d083dd0779472e01781d2a39303942214f978b76102c2838424919f052446748218cfe2082376c6ed1f2d471e0b281611f0947162048424a3870af41754a938c5618cc3554571897a19e42b884ba94830fd41eb4a39948228e428d8a929483148428b8a40a173083c1254289810a42e2140c2890b3e0a028e0c52b0b961f2a8dfc96d1df62b128dec6d30cb6198c4d842e784460a7417382509ffb0b141b68ffca3770d9476051b98ffe2c4c29f43bf8a660efa8dbc0e11f9546d61928f44a36718b418751b1872218323c3c67309921e1a8d7c5af21a54276099909ca35b1bc441051ab9f3a1e9426951a98462075a84fc10b213d469e20f91a58122032c05551a3837a07728d0c03907ce3e728cfc3f7011946760248f68a3371a3426a51998bd611028cbc093231509560aa84ee8497092c2cb8254a1c31014277472f82521cbc1e7508b805607b416490e08a8f151c0f685e30b011346268908b0f4146562a483f907ad464e2349162a3230fe41ec518f87f20f528c6c3a107e60efa8c5c0d7083a02aa8c4c0930155461e1f083caa30b085c04651838a16460622b84fca2ff0384061517d820e04ba8bdc401107945e618083070c8545de39881b6a2eb03f4097517384223cda8b8c6810dc542a602490a8803f006400f808ca1372a4484d4f3d827a0b5479e90c7a18e045a8b7c015001a10843bd80aaa2db1084055516b8802442a1d1c3a307793ce62018f38a2d3085c2bf516794222a942838aba813704ec84640998132026c2d45165806a06dc39887330d661c240038112a2c70ffc1df50fb840a43ea8b0c087011604bc276867b020d1c2e01a870aa2bf00d409f83ed0e15457633086d2a2b70534828515988aa1312073c03b01ce02327dfc40108953ef632386c8919b3ef47df88cc9f7b3ef4466427384e609f42d45093815a424c833515781ee0b5c0885155810e02242a48580a2a70ffc2c15151808e453e383876706391d0e3a181dea29b00bc0ea472182261c84267514b83f60c728a4c45509b2197424f4fef87e63fba794c0f11e51451e01c83e91f39451633181d4a26b2d0c2a08b4ea26312ac5bb512f9c561f4418751118be244127b2c09d1f0929ce1da8c4489d7168c275432986521e9a512c04d009e42023bbd1311776301416c8b468eeb0334597475787ba42dc5db47178de61b42275c25320fa0942261c5f11755108e59f8361827e2eb21afc5c50c521b4437985c50c521b4436b85a30a6608c428783c109d60d7c2618ba706c205fc1288af70e2e2eac303844086c313ac2618ba106be171431486d70a1e14343688b3f08460d8416782d905aa2e643d38b9e884714cc1e08ba70a02168c298823102b205dc1288af7051a2f5c5d887171756181c85d8a25084610047aa8a750ea7157c5394717883a035c057436189d6130c59f85c50c521b5c299850f07822e9c36885a30a622df40c080f701660d845d885790c022f5c5d5824d173a0f9c897821101ba2e6c2bf804703e610145d6813f1ec90d862618181016613ac59f8b7d01ee171431486d70a66143c1e08ba717421b4431f82310d8a1bd41b08a250eea1ddc89687230ea60bc41768111048e44bc1c1806900c62e745cd8ba304ba0a52261c5c50c521b5c2d186d102fa0e44128435f89d6171431486d70b461b4411886c50e2e1d5c1af8a2904a6094483e8391059e130a514c17702fa2df21afc7130e46)) (q (ReplayFast.packedGroup 6 0x26441b28f729477146c52342b593ca2aa451d89a706b223342888441141e10dc76941bf8eaa0ad40df837d057a1a042bd8325236a16442cf830d1c5607b401581cd025e047c17441bf8eaa06fc553caad0a36292a134c5ad0f9106fe23482b524ba0df434082bd15660b3c325857b064a46d42c8859f0b920c340958e2b2286076c0f681cd05d20934087828d104e233491783dd0ffe1ff43a687c70f36497c345845108f613340df822106ca09a215ac37505691f9e07b86c28f0f2b245258a9d0f0e2b0a2a2d2190ff90ad63f3837d0a8a49743408755056920ce1b28e88856b20cc325926124ca16bc93384510a0a1b1c55387fd0fee0c5c186868b056a410c49089eb06b649a2553c5af0c961b1c3fe87b323c22a9c28d8a44a4d706140c5809702d549a6223822106ca0d122a2c37d0a89499e4f2896124c6269a932c92313da26bc4b385bd24c70d948c95261955a249c4f889b31592292c4b58ac306ae0adc2d9815f081a14ac2eb4f8d81da081c1594f078c523d0c17547e786fa0af4192868106ea0c342a2c1db24ba20cc32584690fce151423e892b06b6433c48e8923121a247c47286c70ba2103429482211f191f9e49389f115922aec4b583650ac61f9a2a2c64b12561b243ff87f70f8e111c3aa925f08fa49842a28f0712c949867838966a4bf2aa42a28aa6a4bb1a0492dc37523593c1e1b28f06a4b328645258437159149369268988a4af142478f520b858e482a92ad08304a13e1e403859d1f0d494e76c8edd0d1a3aba928c5a7081e10448a18030a49f1434851524d935e10dc4c8524b8cfe190a924cad10a4a292a923ca1b0a4a280a922c9e313d921663608ab30c8614cc29a8fa310b2152a921c45d09fd48fe360845d0d0e48fa920c03f007a0bc291fc66321c948f62f4900a88ff0c5c1da864b0f061e6c81787fb038e1a34174810f08fd1eb63d6840914751eb63c88b130a5216dc3d68fc2867b17042e28923123e12e419e9208a47743ac1e183fb0c1148e64b3856312c51fbe29187eea467176c91952378b9a16bc7bc5235a46a149428e8a3aa46b2abc28d8a4ca46717644a94fb79f6e1e52918cd17033a385a916ced91d9a11d46bb51cd8bc64732860c3fd09dd278e4f189d90f0e27aa7cbcd17035e371a430c9a50a422642345c9610a36254a23ec9e506f7146c4ec42bb857e0dea0dfc4510c9627c44e8886113d248b42dd83b50ffe1ff458987910f361a2c3fd902f1f2e415c23e81bf01f20aec2b390c0a45f1b1c7fd85bb142148b64f88ffb13d148ae3c389ac9fa3155c2af90a715690dee1bd8fd0864f0af408f832705d948a62f2854ea44f19fc25d52258496488e0bf82e8a4431a3470a5035844640d47cf90830382093a821c52b20851a2e3cd86510d6a14a43fd83b50fc61a2c23c521f8d0e1182161c2c3243b1684321521b87e246aa161c2c1058545d608f9174a433194435a844f1ee124de4978559126d485e2ee87c888d71a3c23590868aab013c0288554845f172c11747978abe1fb221ec797087948560e081ec8a8b172c2af866d0a89484e07b8110a42300d401c847ca3c3157c336869086f30de48f05053a0a60f5a7b8c52b1ee117b621b91c4884b0ed432a85290816140c2d88b130f221f243fd85ed084940e632f9038a1df43bc82b520f9e860ba2906c45d0c85415e2819056a4170b2401847ed8c961fb28f6c64b23d948261da9086a40f07ac18651dda14e477477d47ed8cde1fb2902c4370be5480e2e785630b5a0ed421b9201a10e1ed63da85f29ee319cc3f147b183b60c5c186458d88a2174411086bb0b6213d47b8861b0c4216322a8c5e50cfa15423d6c21b0f91163635d87ad0f621f8c7d5858d06990b7e32582de89eb140c27a4f718a06102c7b851ff8b2a169c12951fd807e00ec12551fb8eaa15e21bec5e906fa15ea8fcc4070f910e961d29162944716c42d68a22a3ef00b40b551f581d202da7b8cf7109e947ce2df87c899df33c40d78d9a99af335c6cc81af19dd335e0cc819d19ad331669d81af198908be2af85f4845b08b41178f8a95cb158c57247af8caa0ed43d784f588a2102c27a47af8f5e14fa8f8c5d10be947be0c580e910cd47b633784c90d2547ae0a88126a3d3156457451e78f6a41228f2c14d025d179e0f585e6a0a71a148294ad98abe2b627cfc2831f3e0a2a8f1c0290185478678891df8b3e15ea3c3c64b0f0d0d56116822f06a9412e2b186490b5a435425c828d101a412c12651dd842e0fe42c151d98556170c30751d796261eec29e82390be9463e0f5918f062a0c34016814b025d47460f58685214e0c342ab83170d213e262da864f0a790b0e32082c31f1213fa27dc4630a9613e427d8465082200c2231c463081e13da8e7c5ad0ac62c4c3dd9087083617ca852c2e9214a092c0b984fca22f158c839d0730971175e11085d7222d1ba62e086e90c4a1b4288bc6bb222d43562e685ad0972158c86a4dc59ef2162e3fb858b1b89089e1138f10a39b088c2e185a8a31f3bec8c790a6a3871b5436985910c4a1b82878d0f10be945961ab9164a3370d7410e828f1e3620c43a488029ef33de47bd5193a1a63e9c7b950e3856e0d5c8715165856e087c1a287710ede1d1c3ad8657039220c416e828d062e0e523a9c5630ea544de09d91648607051418150d18aea) (ReplayFast.packedGroup 6 0x428c15e866306260c9419383190b264364175923f1e8604bc18886850df6158c7f146fb952a1e5c55a46cba3f213f2296c1bf0b1a1a4c29686cb06d20adc2e685eb0d6e12e4406880908d61eec50885b10df6290c20484370f9a17cc1108fd124711bee50885eb1486110421b8c308d9726ac4c4920313211a4e0df850d0f5e1634297c525148d14b628687af0e1e1eaa18cc5b30b62241a15cc51d0b1909be25c880d0e9a202c2e6866b0d6e1f8c821852d0a5e1bec37e873f057215ac2b481df0e0a02ec13742b98972202c3d9880d0f76173433590730bea17cc34783191b7d08962c6822515521a4c4d382b7154a0ae4235c5630a5219ac35b864b101a202c58987b308d61f8a349c58d044a2aa40df866b0c960af43318a0f0b622a942b18fe305730da425c4225837e16342e086f50f5e410428089a7154a283c112836306e625842ed866b0d6e3dec40688090eda438c3d6891c844b1bd455285c12082269c3d78f0106d2459448e82ab05720e540be90b90fa63c9411291448b1b1a4c365836d13e606fc1b9896d06c61634557850d0f5e2b2c55e85ad0a52088435d8a4d143648242a287b68f5f170437a86d48b1b192c0af87af1596163450d47af82be170437a9041136a286c15b87df09e91b2e34988c1118a06fc36589f3058a3ff41a48ff506a241344948aaf12da05643d7921f182d1ebe33189b5157a16e40e487af0dea2b2c14785d10ac6479c2fa47af9e46286c28087ae8f570af41928663249e0bb417591751e860c2a365c693037e1b2c5658a4d157a480c50d479b86961e1e22387b68e1f1174343850d057a198c42c46e3857a0c9418646cb8b821bd482086d5136a2af4280850d155e286c0af85b70f5e071c0e4892905560ae40be824a8d2706fc337c68106ea1bac37145e7a016167440345d7833a34422b3c8090eda438a2a2c5dd08121f2a266c40d242d0ae61558398837f0ae40df924885730ae41b684cc8a57167c12844cd837e0ae4266866b0a562024325870124ae491a295c3631ef60dcc91944cd93e60dcc4b682210d6a192c55e85b5099a495c50d44cd957a14a43ff8a4d0bba1f242048a1a8993170c12741e783ce0c32214c64b099a0c6c34942b988520d2415c447f82ce104427f42df83ce3e7a15cc2b905be11f629289d888f7156c3ee42df857219ac325836908fa0b7c292899085bf0b7c15c866b0c960af491787fd0fee1ecc7828f7b1f221494335923323a2291216fc1bf0a12491a15cc429037e0ae41a489f2857306fc16f8a9f0d1211a427285d70d6a192c15c89b506b20adc36585450ff90ae6264844f0d6a192c1678abd1ff61ff43cd87b30a8a11ec8f687ed0572159c36142df8c96175c0df847f136a0d6436587f70ffa0adc35a86890bce24a43378a1b0b76498c4b68223053a0ad4562852b0cda0b7c18b839507261be40be868b8b860942337cec31db60d9437c896d0556170c7d9822324a9179e22382b706b2087c87181ab069511fe21485d7037e192c1928abd0b6a3fec3ff8b1308fe24a42f38a1b241240bc56581c724461f4a2f3cffb0ffe2c4c3c888071436165420385a71f8511fe55e8ffb0ffa1ecc3ff85b50a521ad4234835b149a286c204847f076a1fcc7ed8ea7231a46fa2ebc1bf0a12286a2a2c66f0992113c32587b31ee21f8c3f68ac5186a155c1b290a712d911f61b48359056e16146e290d2885306fc91a434982d20d420dfc379037d07362b18ab4837f0dd40df86810c961a2423481cd069213948d684290a8611f44b589f113662b2454e8a4b06ca02f435d82b7089e13243378c351a3a1c3c3fa8efd0fd23a4477085f10fd911f63aa8681235a491434091ad0a86175c2d7847d0a8a1ff4869922b1321151635a868908d213944308359056e15122ebc68908d213944d78a9912ce0d6426491ba8a87088c2f4829d050e0a0c84181e503ce075412544298d0206fc0e6864b069246b421487550f0d10a63aa842888fb2694931895e88531ad434091ad08fa49942d789e30bae1ffc3fe87f70f8e1eec344846909ca192c2148861089e132433782b70fc6410c61a836512c911f634091ad0d1211f40f5918f214e3bec16483f923ba160c1858087025d11f6922847d0b5e150c2ebd0d30d1623c22a1c5af0d6a1a2423484e50ffe1ff43fb87c70f7621841ac82b70a8a10a6519891b152e173c10f866d0abe47042f984290a851516325844f099219bc61087e288fb248c4d78a99157e1a2c15b854486931a041be900b0eaa46b42c8859f0b3a172440392430a0205c40bb81591faa11041a48251051a11f44f88ac912d6292c50c80bd06ca10dc68d447d88fa27b44f5855f1f0111f62eb85af0d8e175c2d787ff0ffa1eec3d985f70bce493423e89648baf26bc4b3847d86ca11f21a4c349124e27c44d98ac9158625ac5258a1906ae0adc2d9852b0812175a1a4d26512561b1c3ff87fd0fee1eec3d984470bce0d244f545e78abe47843d585f4869324844b28365069107360df8681057a179c19291b5061a45d490782e9039e07343aa837d03d91a2e1ad906a8bcf0af4340837d20161d5419285910b3e16741868807248605d490782e91c5640ca0dfc375037d11f61ac8fb6856b088c14e85e6837f192c0df925d08d22a9c15a850506fa28ec2d786c70fee1a2c23e84470a36)))) (q (q (q (ReplayFast.packedGroup 6 0x1b944b4440d86c617a42bd4407846a00fc01e82ee80af0dd48da40178e46005c02b8110868306f484490668577011c3134235846a056c20386650576497453542bb857619944ef865f081a08d42f5896f0b6a1ad42038529140e198c51784410b9e10dc20488970fe6473c3ed87d9122a1ffc3c187cd04463eec843834108420ddc37e90831965198e3328a07081a08d44b785b51ff61ffc3dd8897145d197e332896f046a103432f8663140e16d4322895a8cc71994517465f857619944ef46458a5211ac3eb8896881b198c3328a6e85772a2420382bb12de14a432f86630cca275448986b90c8a2a143bc895d0b5a17441b88f491ff2086c48b828f0bea1f6420687cc8c8b275420382bb0cca0dc47fc895b0cca29ac3328915046a25bc33186650c8a1ec2489c9d5080e0aec11a896f0cc619943228a6514c625641b88ff912261ec646687b093ab411420348978b9e28b214fc5c3053d11ae35d846a88f711ec3fd4407880e199444b8a709237182448d860a929f3a5c29b8e44923703c4221489782b608d23d8c5630ba20a3c7c04407846a056c203447b8b36346a203c2350cd625bc29486650c5611ec51885b5123627544a785db06ce3dec4068809112e1c0420387b11ff5253e292894e93ab246c332834913a9246e332891a946319943318525146111ee53b866506e63d9c534847b1f2129de1b783690cca275629289d4945b158c902491b8a3a149451647c58486035412047b18a0213da23dc80b0f661f1411a896f0c5a189423d87b11fb51e560a081b71f360c7211ac65f1f062b3c32f82351556197c56d42358cbe285c3328a6d1562346c32f823514ee0aac50b866514da25bc31587ff162634740e383250f2908d6558865f0cca29b450b8d1b0cbe24943328a6d12de285c1da8ab10a1216d435a85290ffe2c4c68e8a490f22102411a891a9e3f3c7c53650458c4a0dc48d64f83a4ba29da7bbc3b521de34723b2c7390ec93c7e68d8a1694f316b428483b514f2346a56dc51914911fce294835b0fe61ffc7dd4a7794ee2ac6331865f159929de53b865f0cca29b253bc96f0cbe191453b85b5142e292428483b51e3e29e67c185ec94ef197c56349f782be13d24b7c62d208a197c82d8ae106ea1894192830d03b6497456d8a7915620d2453b89f70ffe294c3a685cf200e25bc1b282211eed29e6822865f0a36294a53bc65f208a199453b904914f1416e32f90450a4a294a824cd1b14414116332815b14cd410e1bb91ac9ecf0c941b98ade89eb13d47b38d1a95bf18b431292068b5317f42d44a898c5a18ac0b48f8b0b4e13fa53cc6630cbe2b7c332815b14f12a0e09b914e94ff1d9418e4a7d94ea2a0c2ad8a7c8ea71d4c53f4779950a2a242b18a788e831d443a081dc884f157c2ac8ade846b08d4213456d8ef215b2819c3f707b140be1d684988d170aac345500b85ee0e4a801c49902f6127a7fac6f31f291b7e2c886de9fc7040c7e8c09d02d53f0e1018f689f6f420c68b4fa786ea45c27cfc40323093dfe197867b0d553dbe22a84d9097d189e0f886269eb3196c3674f2587fa010402580e31b853c8e74f8d6508ea3a5a783ce291c6e11d46aa4249827e03dc124412387c6048a770cf890b363fea753c857227d3a463dd87709d1303d43854dc58c7e3c1a6dfc655205d36f61018dbc856b0dcc15a4d1d8caa416a68dc65124ad1fee32a87fa944716bc5114c358b724122610c4052159305e33d9044956b011c8664ab3806e45423dec5b9209207243de4aa78a1e2a5e2e28f02952b04ec3854a3d8802110a519c67d2451278e1ab893a8bc317848ec4965841a0e72311c0852005117e22f862292bf166c363492b8b9a17ca490c5b11215246e2ec8428881b103451848978d76176c11087c890c3198c78048598cc61b4a3f9c6bb043e16cc3e447eda10e1fa41d684c709311fa632490f48fc70ff425047df875a12823eec5c520811f1e3308f008f5f12fc3418f508493401408a4245848a09242d445538bbe154a2b9c5730d06177c1e9854e8f5b149451e47ab8b0a3de236cc0210db11e5e1a28fa70d991b562e286d48f2b4894852475d8ac648023a2c56323ad1c3e2868ff08dfb17a47b746fb8b5e1b1a374c3fb08911b6603a81268d97020415946938dd6470a2b3c5670971192e37586e88b1b10dc4ec452d8806110a235c2210a89117e35d821f085310248f9434d86ca1e5219ec5310af231ba168c5ad051e412415cc745106109be0e490490eba0b820dfc36921c505761b385db044241fa0adc2b90b1a056c0df815d04de0d247fe82c51fea24744b0836b051e4352137c9d124062762112c53d05a21a420dfc58d0a3a056c0df8225069214343d789ec844b06fc0ad858d0db211a44f28899112e2aa48268f6d06da0d440b2816105961bd42e087af0b4e25f40b8845f00620e5c1cc923b065a3ed41e883aa82bb2a941a489e882b7056c15c822482b71634335864b0a5a0d8c34984b9101a202c58987b30df6056c2b1911721aa3dfc23590870d1e07fc06e82b700720fa40a2831d109e3d620adc6930b1a14b41b184b9037e143437d837310121db440587b3101a173433586b70c96228444e89ab12c60adc21490e3044228441a685b1067a05640ae815b0dae09bc315861f0d951bee0df850d10161ecc2c6866b0c96) (ReplayFast.packedGroup 6 0xc3c84083731249285e37c833c93f72b2c31485571ebe203a4f7cc4b187a107458349db8fb21c043ed87830c7a18a43278ffb0a76140481749d5828646aa4d8c1431ed10b7615b835905b925be5a2847517e125a62c9862902fa1b5a4aec07f00f218c431e863f0c6e18a40bd817118a525665e78c0104762c4249bcbcf182a0b5c5ad492584163e3a409cbbb181e2e7c606803702860fb426a87a51f3a0124023881318122f541058f36922f14c4489c085010615f246cc0fd0061203e298880e916f152c7d148b58a6224da459c3fd077d203e40785630ab22b9a407c53115b22b82400c5f118011fce318863f04f609dc18647d581fa22ea3dfc20d03a51ec68898c6889872ec42618b9c8f272f2c29b8c428e9b18f4299862907fa12741e04723974e2c145c580d302763a9a38ed0d901663e12386c29d1f1d1bf6355840510691b6e0818f648dab10142be4693a22a2f9a33ec2d505ae395a325c64b00ad0b4610e82d08ccb100c2bf465f950e2a2c2b18a7a8c97056c538462782b6015a310d20b1e4115de2ba85770119187e69a861b88623bd230ac67f08ba174a2f0c03f22e5161e6508cb305f232a21aac6f70b4908b62c383550459174e0268051098908b629788d911ae08b22c3c35513f614944ed435593da0dc44f688af11660d5229fc67b0fa91036028919e845b05a4116435582d20d521b7c14b20a10c9e3758f94817f01bc384878b0e3a02fc1e642c386b6087c1b381db8bb613c20b3c5d3043e16fc786416387ea0f6204fc2b70ca61e5a02bc36f159a027c4f78a170b76015c4d890d30fee111c15f926312d2103487181db1249015e50b82c3116a22dc3d88aab02c6059c7c2823506de2b3415f809f13de1a0415e90e70ef2115c536837d1a3625a43fb8365088e015c193812e858729243d88aab116a22dc1b78acd057e0b0c30a450d8d82487427f42c3846a1b0422e867f0586490a1b7c7230f622aac04f89ef0c360dbc566850d0daa249455c85b90b0e285c2f082b70cae438c0e487710ede2c4c3ad8dbf0a7e0b8453683ad021e198462f45e18f622aac1b78acd0a1a46f22c3c35723790dbe3d88aab0c3e285c2858a6d0a02186c52482bf06de16ec328809f13de1b342c387f708d6189a1b7c5bb06de1e4c04f89ef06b6249432591c50bda10d42f08ac68c3f0afc3d88aab14923e1c30ac5211535015e340809f13de3dcc02b89b083b70afc16781db0c2a0ddc4b4461b813e27bc1b4865f159d185e2288ff284d314a413445878c3e185c30d86210b0d198e0758f388aff14c42bf4615813e27bc30a919283b7076c524464b876a2ae230ccf9b036d0afe15f86158b76285a15fc2bf013e27bc1ac89b1046a198c8ab8a6d1572071c50b858b9a36166c68e42bf959e162c15f4453962630d215fcacf057e2b3c04f89ef09e2088410f8969124a114c3fb8f051f2219f2278c6db09e2186478b44f19ef6185436d436f813e27bc1b78acd09e220043318f1e89e30dbc566880108a50dbe3328acf06de2b1c4078a170c963df430d84f08c9719942c58ace89e3192c1b78ac70cca2b3c2e6809f13de1aec2d884f10e19192e3df809f13de086c110821f12d2249414e85c5154e09343258a6c8cfb0ad4560466586de2b1c3df809f13de1aec3758f95142e29b455c85b10ff614a42ac8ac10cfa3cb4278896904421744386464b838e199455c458b813e0da44f744f58b5e1b22278c4091491114e7dd8ab886df49742c542bf8bb229220edc9b124ba2b1c0ed836f057e1ffc3b586eb159a16bc04f89ef06b21fdc35d85cf142e110421b8409183a1f2c235821b12d21bf42f480b908661b9c3aa867f15820f2454d436f813e197c4f741db9362027c4f781db06de2b3434986eb0c963ebc5638ab90af22b042ac91651d8a39fc49282f30b8a267c72f862505b21b846bc859f21550dbe04f89ef13620dbc49290e31f56200c78d436f813e27bc92e8ac70b5e26c48c9854312d1076e4d8809f13de076c1b7892524ba2b1c229896922e21bac56685af232511663a6901c88a7088c3f9436f93620dbc92e8ac686df027c4f790e31f56200c1ab8ec7057f027c4f786eb235e2b3204fc09f06a109ae10881d2813f027c0b48aaa8457371c0ca8d16813f285c28e8acf069e2b341b884f1013e3ff445b88b50a0e05840b28f8504d608ac0b7817720ea386c0ce8d1e84d714745678371069e2b3428382cb02b2027c7fe892504d63b0c1ae89b1057e41ec27a8a6c84d73ff449280a70a3a2b3c1b884f1069e2b3428382cb116a22dc0b081651f0a102c0ac809f02e205d4288846908b20dbc1ae826b046a26c21b7ce0f1ade04ec0db87310d66045c089902308a643f2135cffd124a0d7487389b084570dc4165834f159a027c7fe8925116e22d465a8cad0a220d7422c89b1046a439a04fc363116e22d404f89b1046a0afc7a4836f12d20dac5678681064a487c8da90bf2019027e4898a49013e0d8c788409f922e2b347fe892506ba0d8c10d859f0456027c4b485dd017a0b14340925d209e2b1c1478f1b0ffe1d3413581db061a0e346834917869e244e5678f1906d625a23f9c5e91f511ec628d8a488f57025c01847798d824832391c6eb0b17162c56746659a3a285a2c5c525149116162c287ab0b161b22331c359207a26c232fc3650c4f)) (q (ReplayFast.packedGroup 6 0x2c023a8cbfd179608ec586471797da2eec11d8afe8d2707ec0ff8bb8843314c429a82188a770eb424f4219855e0a940f6409f857e289410c81cf0c6218f42d1863f0c520bac82686930a9a0abc15582a505623e3c18683630a7624bc49d882f11f2239c48285b50eee08841ac8f61028e027c6138fb50a023bfc20284988a7718fc31881cf0d260a941578f8f061a0e1c1b182ab0b46413415f853b0c520afc31f82eb139a1b164c0835b18551a4e2d1904d0c520afc31f82eb0b2609341c9836306e619b44da853b8d2627fc29d86c48d273c6c1ae87f7177a111c0e490e313f119b6497893b11f2239c48285b523250afe5128219039e17ac31885990c7e164c29a8533007e19b483e81d503ae0bcc7ee81ef04620c341888c130c162ffc1c484eb184e2ec415f81410ea21d8c18e82d5016623645ac466d839e14d438b863f0c520bb401f8a2504321a4c61388a901fa3e143368ad1144a071c770803f102519b62d1904d0b262b8c4fc835b0cda24ba469c6310c521ab430086aa86ab18141ce42bf83fe036414d4219839e18a42ab8355057d07960f28218855b14d401f820d055a074a459c5310a6612cc1ec42bf857e2af2458c48f11651c5e10682ab03a50afe38b88b10ab60afa458c531158922a68408a2d05e5229e78d90d31209203e540855b15151f0e8e38f8a8e2f073c314855715c614c4574855b06aa2baa2a6c6310c7e14c429a830f0fa2420223fd109173111ee0bc816d1175073e2988629159611ec0e78557101e169437991e915c5073e23f8535039e0b3c2a68c130e2e0d7c0eb87448e2f11fc2a68c13039e0b3c318863f0e2e0c341798745979a0b4c613471788f60db44ff847b11be11fc2a68c13039e0b3c51286310c7e14d42998c2705aa0b4c1ab8b59179a24ec17984eb062202cc46c454d839e0b3c23f847b0c62168c31f85930a6215e44928fdd0a9a0c343e187771ec229dc251838713fe0934386c53b12761b161ab8bbc8a9b0b3c7ee847f124a1ddc7b08a87217d073e23f86310c7e14c431481cf0af215343628215106a10143558387061a1c346e246c588fe1a4e512863f080e168c2c985350c520bac86c826b1f0a19b605982508a9b14c42bc847b0b2618a438b89cc839f11fc23d86310c7e14c429a86290a9a273417682eb0cda073c349829d03da0c341c385a5142d1a4e23d85a3209a27fc46f8c2708fe2894318863f0b2614c429a8bff04a2432c5ca834318720dcc0f6897706221a4c07e80951f0919b6314847f0c7e0bac23d8acb0c6214d449d8dc503a60c34106837317fe0a3c4bb454d88fe304c318863f0b2614d4299862906be1b4436b86f3136a0bb41758dc503a60c345f3808b03de08341c48047077a44ec5ff8bb1188a318c06c8141228e29fa23fc47b1596164c2988629065e0c943d38579101e2f3423f89cd06be23e461386d104720e345ff447f8a620cbc2bc8acb101e0c943d38bcd08f6168c2c98629209a309c831847f0a761b4436b8383071a05d461c8bff172a08e41a189048a772b8c0e4893a88ff309c2d1859306be093412988e113fe0dfc34c8c3906862e5223dcacb0b46164c29885af08f60c5c19783250f4e15e4407847f0ca64134613835906ba27ac4fe89050b9619b4126828d21e111fe40785310af21e9c18b85af0b46164c4df89c51396193c2e5833d23c20e343f88c27049a1d1447c447b959614d42998a250a7622d423d847f0a9a304c5ac813d0d8a22a45e681fb063a1b0c3b080f301ee2a443598f85172a045c2a58165012e02744d48981161e2cd44fb91a48d8b14d4299907d03aa2ffc0458c271e7a0b541de898d14e626fa2a6cacb0a7622d423d847f144a18c42d1863f0b2614d42998629101e27ec2d286c50a9a41f40ea81d705e6022c0438251061a0c440598389006204b408184e712e60612362c5311461153629d877688ff14c401f885d11a222c4469447b8a6211ec03f807d0af911ee29d88b51fba24942a685310af2155c3188629122e1aac20289db09ce2894362863d025a3e1423f847b0a22298c5ab88a7182128e616b86c293b718c429885790c521aac202903b0c7a14cc31483bd094225ce2858a38922f14c42bc853b0c7a14cc314869f122e43a424f49178a7622d47ee85570eee11ee4df89a308f6263245ac63f0c520bb229dcabd007a289456585af0c6218fc29888b508d204844b985570af2245c492868914ee1a7c4ed90bf094a2a1c18683730712292429d87830ffa3fec409c501116e298a29dc5570b5e17d42f980dd086a193c7c4853b03f20f9c4098c0f18462eb45f182d302822aca543c9170a6215e401e81210c7a082c2be8f371e4d29de49285310af240ec85f4973916a1b144b98a77142d2a1601b81fb1ed129de01e8a250c523d7c24588b718d2298e79d8aae92e72b2c2988559158922d65318acb0c62168c31f85930a6214d47b0830f210224941b987d105e607b40418087024e009407f80c1049a29dc2ac88b5138a466c4b94a7796ee2e540d08b3494c740f45318aca916f14d429988b694db05d4532c50d0a21298e2988ac514e2156423d8a1a949317442e58972946326fc2ac89c492bf257c29d4a2d864a18c42d1863f0b2614c429a830f21020dcc6e28e2b03d9204e0e384c70be617d406e81f90606204a492c6310c7e) (ReplayFast.packedGroup 6 0x140e04980d501510c560728951180d07860728c0712a207845d380e5021e18f431f85350a6618a43508b05062a2f041778c1b09d608fc40d881702e2152c62184a111de23b428188e8862b1a84072810f0b46164c29a8a77062a09440eb46a183c205bc5d341e183c20334350495185aa306a396c53103de080c0ff8c4517e21814201857c83c30394603813d03c206da18ac0e5021e22d20f0c0e5180e1ccc0f08bc1062a0b3c396431581ca301c0878a7717e207fc09e80350a6214d42998fdd03aa311404590a906291cb60728c07021e07845e08a7717e207fc3998763027a0c720f0c7330ec6077609e81fb05ae0c72072c1dd03c203945d38c47070630bc0cd86a08413024405440e584122fc40f081dd01ca2a440b78c1b160a08f406a80a901221a866db8b288413078407286b30a6a0824582803b012e40dc5e08c1b05b205bc5d3813b022203cc07a8f85009a2db2104c0e515221a841048b29012202a411887bf0e462f02104c6a1041203945408bc107162e9c09d909b0e4708fc60d46a181a61a82104c2cf0f4e0822109c27b1fc107861098ba701ca2a445c581e1160a1c8c1c58bf08e4703544a8913c84272e2c09d872c83c32e2c0f0821317e21c8c396cc1b01ee03943598111059e0b643d38bc08e47054c0ee80eb0076039439b813f026631045b684011e7e233c5ed820f1782306c11c8bea8427077401d80f701ca1acc1098723022204fc0998c4116da100446747238a6a40dc104cbc105b2306a0f0cba71716420c0c78b2883bb039439b803504122f6c023873f0e5a2fc40f98973174e04ec0ee825704be2ca488e8a9b12e608245ed872d17e207cc02381e1006a2c144a8872295371cb45f8820917b600d402380e50e6e1cfc0f98973174e04ec0ee825f1652095c7ea41dd987e07740f0829883bb077462349738e5a2fc4072873704122f6c39f8a91021e18f43148973160a05bc4b4817d188612847d188cc92e702944a8913d015e2e2c4b981711885254629a8231047641e45e0472d81ca1cdc1048bdb0e7e2a443968b2915362c1404880a904621efc4a88bc0953714d481b8bc104122f6c07287370d66306c16c8beb046247d404b8b8b01ee044409d86a08e5b039439b820917b61cfc540872c95170b640884a818096084c0728a910a6a00fc3d381d3206e0b3c1188b05213644f40998b8b0db62db2396c0e50e6e08245ed8bc10e5a2c144a8cc1b047e2faa396d0750e5a306a39fcc3f0a6a037406880d717e22ca4582903720ea306c5e0872d84622faa0f0c3dd03c1082617c8c2f05fa2db41048f8f0b32168c545872c81cb16642d180e504120bf417c8a8b1f1e2db4617872d850e065c0d18ba7236e2e2a350c38b174d0f1e07a813302510c561eb8c3c842f085c352866483c314c461f83ed176e3104352916883bb14c42f585f1188a1a842bc40e597b61cfc07282fb03c231140fb831503ba06f45e083250f4d0c566178c4704ba0e345f841e1985e18c42cc8c4717b618f42d185310d423cc48b48bd7187e0fe42028bf1050630f425d8c4104ba129c215895081cb2f6c023873f0e5a00d4318863f0c6e14c43148b6d062a04cc07a8129094a0dfc5f881f31502021406480e51e9e1c145948c3d04be0f1c0f04a8195360e045948195174d0396318863f0c6e14c43148085019203947a78a810e092a6e1c08ba7031a3f2c5c54a8b84260be47c782fd04ee30bc5b681ad16512a2602381f70e092a1e1c88c46950330fc1f08c3c94ff22cc61e4a778c7e18a4176907c94e70f744c68bb694c70854301857c8e8b1d146094a49819a0364590447b807a11ea518c55b00ad27364e6818d031e2c5a4ffc5cb1f01278e2cc85930c1e03bc86846fd8c6214c431486fd0d5127365b081a116351f5601e85350a66027407f8030880f18fc29a8629080e0bac17690370fa924ee49d89ff13c6273238ec63f080e18a438e4115a0da13543d086b3022a44d45ac4a2d93f6312a4fcc9f91751285e50b83f107de315250bd06f18c527f629988ca93f731642a08be093f32e6c2a08bb093ef16d432791b91ff5276e298853307ad272e7aa8b3e92df31bc6238537179d11fe23f8bb08f8725bc5fd41cf8b4618fc3e1409f839e027c3148f00938b1d241214787986a1e1c87149bf880a26324d4c2170cc9263610a857e8f7f14d43df4977978e2be420e8bc092e72c1420f8c3e8d8b2e7411c8ba0813f027c0e785a3064a1e9c4b9904d0d8a24ec3d38bbd12e62af44da81c912511b1604f8325139a1e9c0e785a312e64134362493b92763f024b9c5a30b263daa49dc35d06b62602497cb011836107460f49258a660f0248bcc6516b524165bb818d1729239e57b8b9d04762e62470c25103a523665af8b19032a2df2454c20b03d91c365cc8b9f05a62e82336c4050afd0afe1038f8e84330214041857e813f073c04f82190cda0afc2d1863f0b2618a4175904d049a2734362c70d13fd0866318863f04320e14186466d813e0afc51286310b4618fc314866d061e0bac82686c5115226d2362c5930b460934314863f05d623e4482892f105e1ddc1ac85b501fa05e45de8c0517de498c7c28b0103f6023c236466d813e0afc2d1863f0b2618a41b1838906e60db4175824d0cda18a431f82eb0d8a22a63bb835d02f2204e5de8bef0476))) (q (q (ReplayFast.packedGroup 6 0x2bdc06b8b3f17620fbc1248b9903fa00dc02580410b32168c2c984c30c1a239c127882b03061b6c5b08533079a03ea0c1c82b15ee2cfc5be913d0e26060c38488dd06c1057e59f85330e7204fc0af8bac8e73012c29985350082025401880f3167e2eac5d88249173207f448780dd173a276c5cd81bd12e604443928739039608c483a4973871a1dfa4aecb9913b62e6c0de80f3012a037c59f90c317421c7c545490f921e012c29985350082025401880f3167e2ec45d583ef04922e640fe83c108d21c2a487c5330092404c5d4424992ba09244af48ed973e2ec43188629098e23b2124c249173e2ec431886291162243a4aecbb104922e7c318862911ba243e4768bac84932ec44fe8bab07de14d4299820f0f4e44840e982cf167e00d44238bad027e257c487903707820ef45ce846907e628a406e820117520124124490f806a08c41f785a30b262bdc12880d721362a244b98b9a8173039442380e512a202e448749558a62270c896490f8b26166447ec60910861c8c63748cb8c6203148219234802b232c00a475d8b5a1d72465c0e5017214c47a887d4908f14cc0afc3fd077903e662c842d18a102e64fe80e4802b0394298801501723d445d440b981ca14cc46580e512a202e441a80f902fa257a07cc0b910022d3c07c80d1008601042998b0701220ef44af807901160ff4626813f12ba05c445d8b8d039e03cc1e084690a1e423447e872504621c5405440f98a623d4462540158172039400a80f902be20d60bd847a82bf25444fe83c50b3202e42d1853102be30cc41a8847145a2f84145826512ad211e17e81ad16e120d66198b53006a31641f285990172010c2d18c0d040604f441a8bf7050e44e413080bf053215644aa4835981a2d4c62c80410c6218fc298862914ee2f1c17782d7132a264c42389fb0ab6081c4cb86ad07fa24b21e6c4690781057e1c48c5c81f704cc744406f8a6201ba07cc53311962eaa037c605106900561e2804301ca18c431e853101a20f840af890f175e23745d68951176224942348493002a2cfc5b084c1027e12ac7448a350aba28da00ac90f01ca057c5d783c512a22ec446e8bad0c6214c43148015149e27e417e8b9f0d5a1a34529401581ca0f140af890f175e124c59f850f08d223744a88bb1175a2bb406880430c6214c4314801514ae27e42ad8a5905fa1ab200ac13f006a0f843278ffb13ee1ff40fe915f00de005407d80f90f160f347b8918692a314cc874490f81ca168405c80d1008601042d1863f0b2614d4299862912a211ec46e817102f6028c7c583c1077a143c03c808b07fe257401880f311fa13ac4eb825091fb11a431f853503a641ec47e890f177a2f244bc915f0eee0bf44de490f939e308c61381fd22bd23f65788b49168208fc4bc890f06b223f24ebc38b05d925460be89d682bf02e41f080e50a02057c23d895093af05e44af49cf85b225e64bc899906b623aa4afc63d0a6618a41e083bd07fa127223dc53307820ef403c874d023611ea4a8cb7d12a2034457b8091083e10f405549518f5606bc5b0415f81722544280863d0a660f0431483bd07fa127403c815f023611ec5d0415f8a0218f42d0815909fa168c31f85930c523e2c36b895f13ba057c51f495f8a0e275c0928359131d2546280863d0b42056427e85a30c7e3e2c4e7815f140120062988f50895b31bc4008c5c8953193c2da895e894f12b425384a916dd12b662684ad16e522ce0a490508f57013408187aa8fe71a7c2bc47d5885e10c4625473f87ee22ca396c5930c521b5a391c31500ad1c7602590268d43181c85d44f3880244ea18ac531221904a6300857881cb04a42c986290dae16840948c43062a2e2c279863d09ee03945a68535119a049435081d717822a944d381c912391a860728b4d024a13ac0948c43062a2e2c27985a10c7a13dc2d1863f0b2618a460d8f8b0dae22644f28aad06b20d0c1ad89a7185e311c48e83830e390c560728b4d052e2ca40b6819d174d0a5e02587d482c714c42998162825303945a6812902f62e9a094c12903262e2a0f0c4cf02b6134a094c0e502ea2d32072c12901ca301c08781ff03f62fc453b8bc08253078461f80e5180e04f414b8b6d01ea0c54088812901ba15345f8412981ea011461f80e5180e04f401a85310a661c7c392872b1f3a0f741f08c3d07b21294094429783c230fc0728c07027a00d402686a10e5a1c9439f87f31652010c3828737052e2f0416b915302222e2c079801303961eac3918b048f5714d4299803b0f550a5e0f08c3f0e7e1a8407287f31652043c31f862905da03940878a7717e2010c603813d006a14d41798fdd03ae2f6c6228231052d1fce3968725009a0394603813d0fe62f0401f86db171603dc4a881108fe71cb439287f317e2078461f873f0d4201340728c07027a00d416b915302222e2c00380130db61c1401d8737160a08ec0e547f381ca301c0878a771782454c5c587f31b4d1cfe06e80db17e22a1c5d3472d83c230fc39c872d01ba034439f8bf116522f6c4edc20712e709dc7c7472d83c230fc35080e5180e04f401a86310c523e740248c3d0e5a0fdc1fc8c41188a23b635688178d1a015a396c03503c230fc35080e5180e04f47ce804913b630f2350c3dd07da0f8453f8c4083c303940f08b8b01ee301c18a872d0d85) (ReplayFast.packedGroup 6 0x44844de82fd03fa2d8c0c68b808137318c0fe8bc88007039404e8533224a000c1df8c4d002a03944fe8c5501b6318c52a8b55006a42a42ae4003801a039404e89fd142e0efc203801502860c5c29983c1077a11a4249808901b2000c21f8309094a026c88c9051167a064417d8b4a813711a489b4003813a03944fe8a17077e036429983bd00f20f042498469001a026c00a8143008214c40bb850f039e44dc59e8b490e9a000c45c885f113a22941ac83430ab6045417c8b4a8e9b101c4d840d981ca27f400a80db01b212a48958bf7223a0a7483a455d8e6606dc00a443f806a00dc019843f15e1101e07c82fd220d0efe40080e4813703942988f5101ca14cc1e080150286039404e89fd01362c3c62c80db142e314402480330e0a1acc006846909260c245ac84a50272436c0a580f3025d026e6288049002a039404e89fd18b2036c0a18a170a6644945ac83c1006a11a404d400d81ca02744fe8a17002a14cc1df8407001a15746318c59161e036c8928b5907820ef401a846907e63144024809b86121c1409c86b30f56026c5ca455d81ca0274203800d002a0efc4fe8a170a66157423484930e9a303c6068aff168e036c01a83bd07e6302402483090e0a12ac3598b6901361eac5c2474d813a03942ae849308d2101c00686310c521ab400a83bf13fa285c3a6881718aa2d5458580db02ee1c2c07b8b908e9b03942998629077a0fcc31886ad0092205c626474581ee1c2a2aec92501c9101e31885a30c7e164c298853503de1574100820303fa07dc5f68bbb17aa07540e98a77009e276c203912e8abb07bc29a8c1303fe07d40fd8bff17ce2f3402789db03aa29dc2a6840782ea101a006c01501a60efc072809d13fa285c006855d08d2124c89b8b588abb0054069803301ca46348ce8c50801b03944fe800d002a034c01983bf142e20048ce8c08801b18c431486ad01ca0274299800d102e44945aa400d802a18c431486ad077e03944fe8a171002205c6268203002a034c01980e50a6a012485487050e261acc492846921b6045c643800d059e2f248d480a888f714c423d857e898708040fc81ff179a4484609447b91a615f221fcaf922422bfa216c65704dd0276072853321d203944fe809c862b03640698afc8173063457a409d802a027425480e508f610fc50b80b9062a2cd46318bcd17fe010c0a1803703f23da218ac5990b2602e430680e508f610fc04e80150952285c298831510aa3d041f984c30e8a2afc55b88ad0aba1d3421687d5165510b621683c913aa2cc23a6cc4b18aa0f244ea474589521d1462a8bc7028600dc41547458be22c842168bf2898714c45218a450ab2291a05cc0b90b32164c1c688fc81f301240238bdc813b039429983c1009600540da80e5008218f4314849d02360a5c04e8f848173039423d843f017203e223dc08b1e8110fe31e85350a6610fc0ea40f9802a12a41df8a1701ca03e459a8b23163a080c01b8f690092200459540f98986005425483bf142e1d3407c847b0e8a2e041698b868e8b285c00a83bf0952130c3a6847b01f2010c0b987450eea3f0a23dc043181a30446098b85177607f40b980370e0a2bfc54891a6877f050c1b0c141181d03e602184c3002a12a43148a1701ca01042d185930a661d341b081730dae094c1df83bd00f20fcc45b91c70eea11ec3cc80f9105707f47b447998b2618a436b898312f226644c78507184911ee5e38bc308f62ef23bac03700662be23a6c18f00291ce60f78f8f13790d860218b95170a0d845c08203006e3d5a261c95f01c912a606d877488f710b44bc40b981ca3d0405c874c849329a42ad8a6682bf015c0ad899a8173039429980b9078104e6631913118a102e614b8015036a012c299853501ca010408d8031013b02540c3401581ca02e409c8249002a057c1c78389013910fe80a83c0877f18f431f85350c52405417583bf0116074a04ec631013a18a435685930dae010402588b701c2166437388cb0df1030e0ff86c2813b038445880c3012a02740c4436197222e543468b8482bf04e405c80e513fa237428082490c6216642c985350c5205f40bd8f4101160e441c788b50c1a1ab40ea877706c20f345ff8b0f1826309c5e6823d02be2d621e6c531225a2554518856313810d862c9853309460f0200ac249027202e400a80e5106a11ec46e89fd16622c5459a86310b3218fc2c9862907220e3c59282ed0c1a2c8c35682d5138d09264a880e4830714c4531413981ca02e400a81391635057e2d1863f0b2618a40e382d705de093c47b84a911e504e629990e913fa2ec41248b9903fa00dc02580410b32168c2c9853117560fbc0af88b1175a060c5ce84c30c1a23b406e836102722d8407e8f85012a239c127893105fa14cc80989f886c3037402580410f320f345d78361087e3e1420f809515ed0f36299912486c314cc08d83c08307057c5d5804b008214d4299818301ae2bdc04a803101fa0e342a641838492276c0af8b9b008e22c45d68bb117560fbc5cc81fd006e14cc0c18f9d0f4a0e345cf83c108d236c20c1c8b1175a05141c68b9e82bf2ec45d583ef167e057c57b80d703060d8409e813f173e3c945d6436184922e644ed8b9b037a011c5d881fd006e14cc38286b306c22df41e6908c86c3276c5cd80e3013a2ad20c1cbab02be)) (q (ReplayFast.packedGroup 6 0x1cbe1de807b007e01f4118828f03920acc7214303862221dc18887d110ba0c0c46d88d1007e010439788d70ef220bc0e48e651f2a1f22397c07b00fa01fc2f585630b06112c39747d186220c0c46d88d100f601f403f88610b06112c46b88770ac61cba181c31106063c7444d40a7814e349c2158d248f930c4443b83b5111d1e8e72287a3194d1f0e16a8d5c8f4708fc7474799807600fc7dc478985a60b546af40cf85a6033a2c7c65b0de6267a20cc35903b70d9c0ed441586ba16ec29481c908323c4c20a90230ffe1d1c3c487c8882b105421089c50b1d10661ae85bb0f6e1f043c187cb0e921ff4121841920451e2620b82428ef300ec01f87d283b708840ed44f186b613c23bac74710611d362e685f48b37408c2cd8f1281f7011407d474386d2394239ac0451f9d1cbe01d804119863bc420e8ef88e3b35b416c8eac8e1b14a4551455d834a3342254cdf105b2381a238c641094110fe31286330941101e6ea905d1b390ae661a835705710f2e3438235057a1de21dfc3b51e250ef61be831591820c46292887e8607147428d8882851708d415e924084eb013c02585a70b3a0a2a02ac0550a46149443c405580a2013434384c508ba1474292887a80a7465413a8549005e07b200bc20b07f215242be400b87e6474a003c05300160024003800500aa0b6400b909085cf081c1c2830a84273d8424284910c85033e16b8d74814f10c42178eea80cb025400183ad0c7a18fc29a8629014e01945b0817d02f205bc5ba8b3b094204345b5847701722c5c067821316ce2ddc81b8b631e6614dc899421380ca03440678b7100de2d9a0b1c68d0605019605380950006168431e85a30c7e164c29a862900ca05e40b9817f16fa2ebc36b84fd17423e2c0b1903704262eac068841b163602e408d811905ce274c1a1806917450b9e5d982e7071a1c32173c9870a0a2612109c095014e01940bc816302e6084c29a903700060eb40bc806f08fe18fc0b985a31f162e842c9862902fe1b5c29889db01720a7c4fc811913d626dc1ac8ad682c7029c0328173012a05e431f863d0b4205fc27e8631173a033c58d80b9023604640b185930c521b5c5d785a3049a2e6436290ce82c74484179831080cb029c04a8003075a18f431482e702de05dc59f8baf094211dc0328b9d019e420c58d4065812a2e8459f80a700060eb431f85350c5240dc0328b9905e2058c58d42e7814e025431e863f021a02e4109863d0c7e043405385a102fa25a427e82e7062a06845c9431580060eb4314863d09422332173c63d0b4205f427e8003075a18a42508969017223345994213939a2df20b1c2d901a226745d5806f08fd019629a80a7206e025403180650c7a18fc05c810d02de257205cc03b0a6a14cc38e40a7812a018c00183ad0c7a168c2c98629017203541de82e70426058c1df8bf3173a2d9c5fd84ab20060c540bd8b450f86094407a90b3014e244218ac003062a2ff21dfc54d0172032c04a83bf13b60e2c58d43bf8a9a0b9c03783bd0426058c04a806300ce019400183bf07162eb45cd89f917520e7c25583cf0e5e1e240098742877f153404a838b16c1084e318863d042613021dec0b901ae0ef462e80d7012a2eac06a839117ed0ef68b584010172035404a80c9173a11243038bb285cf02e406580d716e20b9c5974315884211c450242e7819206947e58b8e84270fd484a411587ee0f5a05ccaf3019206940d78af51f962bba04ac0d3019a02548958aef022a2bcc6db80b8822b034c04a8115225601bc58780cd15de276c57d829f160e1504173804b0db6084a173c0030a6200fc463853715f1084e069809515ea02540698115019a2bbc895821303222c0a109c27b1df9025608a80db01920b9c254804b012a276c60f8be1062a0ef45c78213032230ca1dec535206e2f1c34c8b5317d608c405b431581b60b9c29a8115206e2f1c25489db17c206f404a80650192430c39a42e78a6a0454066853121060b9c3e88b27062a1eac0c88b18862b2c9c0cb8b1685cf0334841917b053e2cac001811500de2cd429a9037163a14dc58f854105ce0e3459b42e796622cd431885310c521ab4591868d15a90a7e29885331481084e13d80c080df100c0374129873e0f2a08ac31521062922072c1ef040207f414f409b8a62026a06cc5310251027629a81ef03f207545e5409b8c021fca001c0e5108e000a034c27b2239005608b800d8d6645da001c0e512a214c429a800d000607bc00a8c63013608040fb81d317f62f8c81b89db05f20b9c0f640158006003407280150a6a14cc06c820103fa01a41e083bd08d20fcc04e82f905fa084c81b8b6717e612ac3d1409d8a6a2f4c81b89bc80d3000c06c81f7013a003400a8069000603640fe800d03de0bf408a429f8b46164c29a88e117710456298853503da0be400a811504272efc0cb8b62822b14d40e98329053e1c8a034c06917a62d940c68b83032a065c58f813917b101a6034806503de14d417e8b4315f626f43d381d3059e08c410940d9813a000c034806503de003400a853516b203643d381d3059e08c408a8b0f0427426c8bb413981c6084a08ac015001a000c07280d90a6a14cc81b83c1077a2f4c23483f30f460bf409c40d9802a26f417c82fd1872065c5bb409d8006003404e8015224226f40ba82fd120a) (ReplayFast.packedGroup 6 0x3e12353c0191e6d00c600c8030811b006404646a1847a2042341c23d04723272333ccb10476396a32fc63d0fbe000a30dc6bf2495185e2f485e503d9184e00c84011f5917ce35c8616857700dc15d447b8b5a225a216c5b908590d06201847a83e307c41a045ed8b6e3dda281c6490a05044609981108bbf03dc80d412987be04a2003c23f000d16fe0f891a28b2b08d48ab4587846a4362178c23505e10bb611a82ec8b0308d43334559846a3e622a1c3770a85155601390348aa3165492844cd8d721332212c6b90849140e3359116892b16c42f644458032101410a892c822303d4088403b883a36bc38980ab000a004401d44338b2e1b42214c65b0dad10563418554817b115426c80bc80ab015446243c580a2013422e91da877b0c0432142ef846a0bba1dcc235092a3d821cdc23d0a050cc600c8f2a862b00647cf4311873e0f7c1dc42eb841e0b94309908485bb0f9c01c80db02821c1216dc03301961bfa15cc0d301b632fa145c33120ed09be33d86ac84cb1a1c25d425b810a020c2c04259861640fc18742418c8e194c3fc40bd8cba1272053c4010d4101ee53d81c90cae16e4167823111220adc10f835700f630d415c826f0f7a1edc3e0813d03fe111c3a4834b0f8a090c07b908d0e161c941ee871523120ec41e1807f9ca643b4765407b80f629ec2dc8231151a0cfc44888a700fb0d5c10f82b70392195c2dc87ff0ffa1fdc58987470eb6111c78982410f8a0b74170834b07d607fc09e874480f7155c1ab8a7b03920b3c118807b0cbe203c2e085df0dea182c15781d91cb501ee2ab86f30cb61692038c23505d5010632d85570ab21a9c33b89ea807f00640788f291b861aa201ec019009a0e6a01dc039083a0f9c3f040198516006200ec5910b3e094a00dc0bd06ca348200cc86f10fe0ef40388259107610dc03d807f088a0c54426803d007e010416d801b0eaa00647318d7d05ae0e0c75a4019862a006c3aa83bd00e2096441d84370b9e099441f85bb00f601fc22280190182213401f803b0ffe1eec2f98557003a154467d8305035e36a201dc5bb0ca61b243638421062100761de83c480370ef40388259107610dc2e7884d00f601fc22280190182006c00e804100fa07b41eb8839014e00ec21883bd00e2096441d84370b9e099441f85bb109a194c03d807f088a0064060803d007e33ec664825b1a060b64366854121ed00ee13283bd107e16ec329803d007600fc65d8d811cce108416c86cd0ffe1eec2f983c58a6e20da16dc3bd00e2096441d843700f601fc2228315003a3fdc1eb861b077a006403d80c11a69096612c807105b610dc45742db80f601c41de807d078a0acc03f844500320304426803b05b6105411d843318ed0b6e2df821d00f601c41de807d078a0acc2ee840900fe11144268265007a00fc5fc8d631c822fd416d82d90f9a10a43ec87ff0bee1b2446a4259878a01c4132882904b220b2219c03d007600fc6408c9d194a0b5c130825f0b0d0f1621983c506c602f403d807f00e2111418a8019077a030401d801d00821d541eb80a7083a10ac63a43c5878a01c4219826511aa16ec426919310d202f418a801900f60ef406083710076010468c841d18e510ce038884d00f601fc2228019077a030401e8415017a332416c8d12882b01c403d807f088a00641de80c1007e10521e2c07b00fe01c42228019077a030401f8437078a105605e8cfa878b213401e803b007e0f146c3824b1ae20e341698d68878b213416c82d71d52213416c803b007e092c1c68ed684b310dc2d8807b00fe01c4222884d007a00fc02086b50ca6096436486c70622108473182d91af90c4601e803b007e320416c8c9c84b700ec0208d27084231da12cc4370b621774204807b00fe01c4222831500320ef4060884d003601f43ff87f70ed61eec2fb85f30aae096c2198b2d078a1514519825903da340a12dc4370b6200f401f826104b6097c2a28bdf18622d445e282f905ae302a181c5af24c5099e33a90f884c7438c0e484470eb101c618882670606099437b80710b2e00ec01f87d304ca0c4492e904d11be20bc435865304c5099e188826724ba236a133c3110606497401d803f0fa6099418888df105e0d7436f836d11a20724728803b007e1f4c188882f03920ef4420821d04ca237c1ae86b500f60064060887719f2099c20a46df807600fc3e98311105e19344358263856e0c441de8841043a099446f835d0b7a1ad401d803f008223440e48e53193221dc20a84210d9a1e5c3ff82630ee90c0e92e885c84cb1cbc1818265046a490482086350dbd0996426872f06060ef403d8019003600fc020807d00fe1de43708e5b1d9a49741ba85831f5e3b1c76e81ed0a6e39f4060883704ca345a370c7c90ef21cbc18183bd00f600ec00c801b007e01f403f82d9193e1a0492e83750b063ebc3708e611cde07b42c8859f1c7a450c06081f7056633fc722826101221e6423647c98ef21cbc181803d007600fc020807d00fe35fc6af8c831aee08fc340925d06ea160c3708d8d0b22167c29b914310491de618186750e5e196c36f86d08e5f1bac18146458b5a191238ec65720610c0e18888d106061bcc46d86490dea235c2b185ad077a21042e8807d00fe160c01e828b10ba1cbc41791fd051a0e342fa87db0f0614f4067c0cf0e39))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4a420c19919a90eee3be83ba907f00d4893468384061a0a41ccddd1d1a0d0c749479d81ae036c64b41cd839a015a2c7c027005605aa2b5c0db0f39159609e813b026636620cdc1950336163c6dc45618ad615942b08ad48a33353c7138d491a7631f46a98d4d026e20e2203c4070a32066c0cb8cce907706846d94839840600ea41bc83701a6036c6524837991e035c70040d1906e20e406b80d118e120e664980cb19e920de06980db019a31da41acdd719ee06846d2482f9c02380c6cb83ef01f520a60cc8cdc8f97050409a8d3c8dbb1afc09786dd0d023d4a3d1d00722391e760668d348d2f1a5c6aa41cd8abe0732327cfbb0c9e41c23c5c82d120d1bce0ff86f28e3320b448546e99bda1ba471a46f3827a431c19144678bd6119c4a646e9831a374a36ec6bf025e1b7408346cf9ba2065c77146cb89561c82057c23b015d1af611d882887533fbc1ea83a909411ae619c86f88d2f35040ca8ccc802b04ec00a449f990a32441f580fa889706ec22586e9093d1a0e1f89140800b2a4400280a885bb1acc16e4677a16e227c24fc401093d19d61c9839d06ee1be2334c13d2192045a333cd5301f6368a1fbc3f709660534276464b8656023230cc46923190ef61098235077917ce2a088a48bdb091c8fa41f78bda07dc10081f31ced07de2f68e7103ee3a122f6c1f5040607fc73945ab9cf207cc743409181221dea2d2c2d505b2391a2c7c043191237246e68dcb0122080c8c58a9105b915760a08a84881b053420645199b2637540ca8ce6880f101c0d3819103463342203c407031e063466d43bd89620ef2278c4f103521572278cce3035e363a24cc13d0e1511e623c84991982106c65c4499883a107c77744799dda32fc2108ef688c310bc2158d2e88b30f9c01d44518f463ee4333443382a603bc18a4425843e13c220bc04100ad0b0e2de82c2882b115426b849e881718b43208498877f0fc40a18308874700d4894433b81c2478c1ea42798f161c62122c1c104f20ffc7a183a304890b0608390fe84cf05542734263810e1b2a11bc5930d9d059e7718e5d0a6e3b7a03fc04d009e0c2a03dc04f04160232020cf1d00822a9403f804104ce116420a865b0de61b442d58f9500f610cc4f2407b83920d5c10f90e30b4a1dc433a867716261d1c7898d1d0486105c03d816714c101fe020858f12390106219807f0082196c37986d10b223f1c55e407f8082109413382c1082a196c37986d10b56163c294807f056e438c131876f0cd219d42f98f9508c101fe020865b0de61b442c88fc713e50106212845908161ae413382c10cb61bcc36885ab0da61404880858f077e3fd423c85290cae07244f685cd13be11441da8d1d0c9617b43db84c70f960cec02082371cb243ac03f4479884a27a41dfc6f31f2a105413390e30ee2087c22c91011626102c35c84790a320efc521447994ce29ac2e68268884b14742c786191251099e160865b0de61b442c8858f084a23bc23c826711f111e6160858f0a3223aa212c2c1134e10cc1609101135e3fd422c82c10d0626ac160899b043e196c37986d30a02114432a83b5084a1e7423c84c7182d1a0e160897a86770764876833b0d5d1166160841508b2262230cc65b0de61b442c882668b4b0adc131c35704c5099e1ba8266893b1a0c24e45158ba2173c2e58956895f269c28a89a488cf259c21b895285831bcc7ca90390de6196c16085a4866b186419142c18de6163c32d86d306720b04176817b066a00bc1ce820d1e86161c78e86d10b26164488086bd182e1a5c2028467095e4082160c635058209ac432482d886e2432415c23f105314dc48f46db810a022c159458d8cf23dba2bec9ed0a3f16344e8449d9caa08ec65744619346246403d89e0882b1bcc7ca865b06c61b442c891010db6305c33d832f0b4a0e5c7ef849d042a15f40dc841509cd0a8601c80370066326a141d0fb03b20a8414144599052280c43984590a3e283433c882b08c22742415ca031052116428f8a0d0cf2440450a85b30de6196c15b835721c6111c7eb8a1088b3440450a846d14362744797821f21c625343b8828f08b120a62c78906904f2a3c4be48258116021c273456f8a6e0fac2b7481786ca251a3f9ce511d4a0b5c6b747e3881e1044018479f8582074a3a0c64309320eb4001433583a60cd44b2446d886611b224ec6f30fe60e52236c49d08da0d3c2878a708c970ed43cf8d1c893b11a41a7864a88db0d3c82685971e06192a219c6f30cb610cc82642958fc61272007c25d01a607cc2368295001e1d02407c0f71471200607a901a8ef7462c20e877a88c30b1432d846120991fe615e80708fe71bcc32d88650d5611141cb47df828a453a3eac205242917062e086f50c1d026604c80b68fa70a3c8f847d190960d6442f47cf837606e42bb47cd81d20aca3e4c32f0d5d1e46352839c8db70d8c19783948b771944282845124221e743c88033007216ec82b401980321b6a0e7c019039d1ef600c88b68aef00642bb440d80321032310c0190c411c3e00c870e8f3300649054797803247ba27dc01909f51de600c88ce8eeb00647f8454b8032152a3b5c0191e5108a600c82288eb300647d04461803211823a2c01910cd1cbe00c88ba8dff006441346e1803224b236fc0190f9d1b3600c8fb486a700641a946c78032) (q (ReplayFast.packedGroup 6 0x3afc6578ed51cf63aa47678d711a2600cc06585690abe097409e8431017d10d621a845b139223d41ad897e88b7116c1ae828f12e9116e49c8359120510d66578ed51d523b3c6b88d130066032c1f28fc8880f358c7458e8306df0b5433440fb886a17ac28c803b0afa119c07d80570abe20cc1ab83591269078e85890ff01161a042bd802b020a185c186416b8902121c0be86430756028c3cc400f82d6003c81e86bf05ee1a0417d857b0b3e16742cc821303c606142448481212d078e17b810306de115430d8489100e413493541d9839a119c7588e8504c234320b5c375001e40f40b586ef080e12d426b814d009a11c40eb81e303b1101e0a684ed01160754015812e82d70dd437785eb0eaa15e4377800f029a01342f5816b0922121422d84d7096a11042388483080e11ba241c3270dce17a42cc903d0eaa07342338a230bd641842be851906ca03ec0c98e1c88b7003c0b5811b23c905ae2f5844102d510ee2548d451a920b4c6a5416b82d6003c244814d087618c433f86dc887705ac2878a230dde003c24485010eaa0534026903d0dce401c2e48599087600ec36e84d708e20e4c14685f70fb21f5c380845b102a109c47b8999128a262c76a8e6918b608cc2a2445b8df63fec32389ba88771bbc3aa80cf819e073421d42a388b60a8c6b882d71ca911be771819f1c6505ae007814d009a11bc26b816b08e31bfc1c9446fa2b6061222dc2a305aa0b4c6ac40cf839a033c3e18e4c8877033c72c44358b5e16cc49042f58b5e43dc17a4427884e2b9456b434b86960a3c48f856311e90d2e4a0856312850bd632984f4854739246b482d91d5102c6024804700863402007d03d0162003c151820f06ea0e342bd85910b3e09440ec42a386ea40f4007820b85e60c2a0cdc1d5038a20ba07dc03b0a3e03ec1ab83590e3103ee01d851f08ce0adc2e882210bea3a441a5403b8bd64932007c0b10dde40f401d820b05460c9c1c6819b06f21204244848b0bd61d5461083170d7e131c234868106fa15ec2cc84410c860bd407d800f1446092c21a40fb9bde03ea0cdd03d03160de42428491049617ac3aa8c21062e1afc26384690d020df42bd85990c86110417a819b0876003e0e6800e887f158c499400f9dc63a6c65e8e81093a003a21dca23086b17ac0e6851f08ce015c926864d0d2a1fc43f587bb0e021f4c8d78926833717ac220819b086a38047188e33192637dc71180af884202ba21ac1cd08ce3874701825d1bf90a8e1c1803a81f7066c71380fb09050a46384871a833720dc06e80d5192500ee05886ef08d217ac1ba87550af20a44151848b090e0e4c053803b080e0e4c2f587550af2066c3678fcd01b61f2c66b8d2918f2213422c403b88d200ec70c81b11b410a8e2f58375054611bc1c942a386ea0a8c1c943bb805247da151c6ef06ea0a4405883bb0316123c2f587550af240f40cd82a3039a1b3a151c5eb0eaa15e40e682a31b4e066466f42a385463f2c926849f19ae0b4c67e43bb8316123c2f587550af213c41dd84078eaa07321ddce27054238cc70a8df91b46382c21d82d3008a2a0a148c0b10522122c0c042918162061a131c00304962bf45f78bff10562ee2105c48f090e062a0b5c7970725045e314865e816302c4131817302ee025c21f90070416045c1c187550dce167c2ce8f0f080e13dc0b5832b0ee5045e058826302e605dc08b843f05130c3c105c62d08e1045e2f585610bd60c9c37783870cea045c1dd819d1051045e1318177016205cc2f583270dde0e1c33a843f200e40f42348ced0bd6119c66b845b0f960a242f882910bde10142c1820b086a045c246819d198d17be0ce81171995116e66b85eb198a33bc16a924c880f116c22b926a84c7098c1c184068ac303ac7df45198bde147c233828f105a242c93188e8880f420c20344f18bd615e442b85611c150f5e340825884c7098c1eb410d821a1b1a131c38704c60a7488e8407880e13c2274c5eb0af2073428f8d751a860d0c6bc42638bd61bbc193826307af0dd41c94263870e47d43aa802904c6135c33f83d722b1098e07485c709d21b6c13184ec89d31afc2f490070c62026224fc19d1a29055e34087a2822f06dc39886b3213a055c08b4435808a127a07dc43501f5123601c80db0ccd120e28c8d4e82af0b54274913681630eb4001848d07fa120c243848f0dde1afc05880b3030a0dd40ab84ed0cfe179c84f906102d5055e1fe80b10bd61bbc1ba808702ae0e4c14e90c500163fac0f6830a8e8b19fc3aa87448f9704ec3e547459ea21312144c19d108102c624684830dde1d1403980b1051219fc1d680030c3613141d087988e8b121c2478744877736840d78cf4815f0fac29b83bb015d1c2610081f903fe07dc726401180721c24389842122da00443f0471b83ee1c6a417c5350c8507de17981f68e3707ec1018e428ccf0f9c7b445658472247a28ccd470be2354a21ac4350cce17c441742db85b61c6c83240fb9c4e03ec6d0449f808e010c669403b8076215c70581fd1be100ee21a8e270076018c21d885c807710d471386670a32159424f80fb0076367a42ecc8d1bea035c01d443b81ae10ec64a8c910a6e284242bc1fb040637e242ac04f040e0232254c4a905aa0b5c6f9484d83f6080c6d5819519f9211e02188568ceb19d488e43bb8776) (ReplayFast.packedGroup 6 0x1a9e2b886a70d5d1a661448699192d105622a83f507f612ec31284148e6b11543869017097909b62ed826c8e3719e454984c08e33152445444838e32050424147199c1204f46a8471188aa1302386c6250c5612fa184c05702b622144438308864f0c9c215842f1a591c26346921a8d2b03d439a425b8d2a152412d47038e0638bc1f48e228e070fb41f38e2484ab100412a47019d823a943468ec489bb137c26e808c8b4b16946ab82d31acd1bce02b815b12b50c261f6830889a70fb42694243839216e4121444b8b5a112a1ecc02f07b11a3e323868e844b1ecc32685ad0ac6089438646dd8c6a1aaa36dc563186909d6208840f04ea00c233ac6310ce90b6e02182da8d9f08d417686350d51131630f8dd50362363a03fc07f09891ab601a90050bbd1a860fa81ff1ce91a6614480cb19ed14ee314863d0a76000a34ac3f922aa01ea341c035006631fa33ac6290c7e18f43a046678c7e1efc178465f8446212232dc6290c621ab2327c1ff0d41192e06a81ff073708f4388839a818703dc061463b857a0bb2061c2d5018518be1528da68c4316bc815461f834a06ac6ce45ed8bda091c01381d08a8b17ec2a2461b812a0a5c34c8b3304122c32266c4cd145d185e2be924d06b24962300c7ef153e148452645f586d2159a1ccc39307320cbc37c45ef8bea17bc1ae8fc48beb26cc4bd835b11e117be493835713e10f0e1e183c1011645322e4c62f0c760c3a2a2c5ff055615122d9c2d508ea1bca12cc67b04b107ae0f5830a8b0708d4872456f828a1a0a1aac60106a90cb6196864a8ad30f848a74561922643720fec1fd0add1516075809885af1c8c19e423b85ae08ec474452b8006108420d8b0888c311844e84519880a1004306450582a20ff424784ee89ef1014200861089eb000c1f583df18a113c644488a3076a21ca263cab7076a2852229c4c712d501f63ff807d08a513b61b2896c89d324145d84273814209ca13ec27d0fe9007e26b84db003d06b60d48cf2834f13a40d681a3034e33820d6cceb035a3652274cd231b9e06846f544e580ae056c5034487890e430224cc49916fe06ac5d244c795a227c44d98703158508de11b8407895231aa1ebc40707ad13163cc830e89531ef4466445981ae1162250c5b50c9d014e10a805285cf0cac17341c3840a070a00cc04b003100fe200803e893f3a540d58dde8933064c0cf8b88874b233463542378c5208da0fbc67903ee1aa41d28498893b222445f8505113112668c684c483ef19e43158f09098905ae0fb816a88971ed429e40a38146112a248c35d06ae274a242cd731ad60b4c6ad4483827635aa240c7e3230111be01a8fc888c3279428389f088b703bc7df42e985d2375c0d28da485d3064c174444b944e2882193c3271de510d60b9818e884f0ce41ce4407833a066467043f788c2187a05bc0b71f4d0f5e6d281af19ed0eae68581b31d290d2e0fd81f51c790c9e2188d3085d306646ca422b8456385a148c0031ed212341ef8c4a851303340698c7a84f725ac4b085071299097612e8ea284c3273446c425d9cea150474c425390e622fc28388988417196c36941e584f61fd20f1c1e31bae36940d18e1e83c7078c6f581971b29078e0c88fe6839b01e403a84ec831f20d40c78ceb032a36520c7c18f031a338205bc00f0399025e04b80b683b31e7c174410d8c7e18f408641cd8dde13920e2c07900ea139a0e1c1c10c2d05ae14887091c7e07f474241679c422e7c24c8b3e820f05047ab40fb8b26168c12940cf841a07141799076817f164c2d18250816345bc21090b2815f164429540a38ac6157c50e401b8386075a007c00f071e003c0aa85eb003605ac22a84d90146122c244817d08960e441c481bb23f602bc3aa84d709b240f4105846903c6033c01d40afa07a041a051c00f0712003c0b584d70036055405181bb04b9028e0b5800f03b205b40bc848f0036055481e85eb0eaa02fc1c8832703763efc1a8820b0eaa19fc26b84d908d2028c0579007018a03ec24e88e5123e059c13080b108b6158c69940a380760734051807f0a32079404640bf8a8602fa12ec07b0615082e87d830a83c70a8c185804f011a07bc203849d11e10766007801b02d60e2433f84550e8a0a220b5c6ef001e0e2400d90b11fda022c1be83d6820f082c12540fb9bb620ec68440bf87ae0c2c1038205049502be6578ed51caa3b247698e8b01aa02ba051ce431d1a0b4c742401b809a003c35f86ef071206ec1fb81e3096a401c37380c50b3e16742cc801b091205c40b5401b8d7e003c37783f70712078c0dd84b5200e0314373859f0b3a16640518755009a055426b808d0bd6112419383910af2006a058c46f11c9028e22a804d0922123c0b681790756028c310401b83c612d4373859f0b2207bc3aa83f702aa40f423480b10c5a3c3c00d830d040a38ac15184070696361475c8f3d1da9006e51185eb039a00ec2be84670036498c52540b18dce16640f784550eaa1afc81e81070942440c1d69047016202fc28a80fb00ae1d744d589e906b225c41b28359084e3b8a07dcde50352344a05fc4690bd615f423384e9039a07641b28ec51e7a20e2058c0b10b3e164481e846902b205bc12880fb080e10d405f825d127e11be14788f084bb0974472835d06ae252a12ec28f11fe0d6449340bf8162))) (q (q (ReplayFast.packedGroup 6 0xcbc3548087080a1b3437e40fb81f60ca60018c2b18de2c444158bce83fb30ac5ad82d9179d010e31885990b2614c4314860f0daa1aa200cc01908820ca2011c5a30b26093400183ad184a2ff46348bcb0f26159200cc3410032045c09280190682045c29a804303ae008c05f811b01661b1a021c08706521a7c35185310a660d0426c90330b26006434485a3049a07f402182630a561af429389068087021c27184d9022e05cc83a811b008507f63f0800300722ebc6348c110f62313c5e58141009207f21a0c3290882164c00c8429010e0ca4351869f0d12000c01c83ad0c7e14d43f08bb70682117c1678071095a37140e98bd300ee130c3de8187119a0a5c5d78c11223e041a261c003007241d43de911f119a2ebc0838c10895b1f8411880bf02e63e8c4668baf17fa30443d884c305360504816445f8682021c2c9801908523d848f586d90f7a03fc1e2c8cd10290d062c9808706521a7c00c84290d4618fc29a82ed0682075c0ea8023040a08c405f8003075a18fc176816b176e1f8401c81850f7a1eac46687730f6a2ff43d88810868318fc04383290d460bb43bb8182838b000c01c809509a62a544088b4480330ca42208041010e18c431e863f0c5200642458a6c8033021c194869f00060eb45db87e10d4600e431f85310a6a14cc176816b038a11a48a490330032075c0ea8023040a08c405f80f9016600c40798167152a134c5a28b5922222d4a021c12f04c1006600183ad010e0ca434f86a30c7e0bb40b58bb70b26166430687e10d12168c3bb824d008641d40c087d704c600642699107107e1f645ac85f116a5010e0218561249a134c41f8b52838b021c28881c5068214441e284c6868318c431e863f0c5205dc28641838306000a0e2c5110c6218f431f85350a6618a40e283408653021c31885990b2618a4194877f0c161aa4890845f080242dc1f4445f88be168c2c983290c6218a43bf86a9224209342cc860b0da218fc25685d51f16000c4148a15184a106c60f45d5a24205cc1f4445f865218c4314877f0d5244840bf83e886531dfc04386310c521aa419484010b26166430585a3216e117a293c239047a2be2263c5350a6614442a581808653164c2cc860f0efe12b41948117098d117e12887e307d10ca604386310c521dfc25685990b26183c368863d0c7e14d4299832909b21954227c5110683152c286432986521dfc25685990b26183c2858a991552144c5234329810e1dfc31886290d5207140e78329095a16642c9860f0c521b442d1863f0a4e14c412682f1068229d45288aa115a62b7450f89f51372247c32c844f0baa19cc35a82b708bd1dfe3c880868cc7000c1ef83e71895131e2638a6a8cab000c4458875076a2322263c4c70005158631f82ef0efd134e09d8141168d0b760c88003176631745e78b5b172e30540fd82dd22a50fa62d18593049e000c1d6879e8683000c5bd8bce823310745874087800618dc2c985350a660cbc32d836102320fa407f8297010e0d042698675085213c40b9854b0d8e0344466808f175e315c5868b5d2315021e31f8087042201c43e544d387d205d408c43e98a760cbc32d80030c7e0bb47ee8777030726ac4cd83b51311046608c832f0fa5046608c8fa30c6e19d4197865b0c5218c435585930a6a0fa4269818307f206442148187119a40dc5d78c11179602542ae44d3823218dc33a8fa3065e0d8431486310d561a242c987e1085223346308baf18ae1bbc0db86010e66129452d84d282330cbc32d85310232234c2b041918086276c07c41198cc6168c31f8f8b065e196c31486310d5614d408c826b00e201041c385ef17422e1c0c88c1882330cbc32a866302fe196c31486310d56180c44684eb02321cbc4ed863f070e41da349c1f503e62fb2331c32f0fc20fa432a83610cb6000c1d685a30c7e164c29a817f04a209ac03886930e0a208c438884f0e2e25dc169892e8cab1404197865b0c5218c435586550cc6060232ac7a5065e18fc17686890caa01043e146558c5218c419786ab0cb6180c146863f05da3f743bb853b0aae0d7c29889ab135a266c4d789b30caa27fa3d2c3e9065e196c31f82ed1fba1ddc3f08693109e1e923e1c5a30c7e3e2c2f787c28eff2eac3bf924c88ff2e6423f86c5123d110637b844090530ce42f74815975e2e4c0c68b748faf03ec3eb80028d7b000c5808bbd0d7a309a3f7c07900e6110a3f5c095173a035457b47e38a6a41e23f0c095175603745ce47cb81fe18dc09381750ce91c1600180390e0a3da45488bab16fa465c57b47c38006308c5a489e7170d1e962118689000600e47ce8f690f4a2eb43f08c6c8d271f0c34981f917750d863e583611759010e024804316550fa600183e707d23152211ca5508451f8600183ad13951f6600180390e0e1d9c1918bed0e2e204236ac2110da91f5e5cc8ba115ee20ac5d847d38cb6234c85783408f9705140a18b9e8f871a4c5f647b5808e01145b2424980ae056c12447a380ae228c2ad88aa8f3f25bc4ac891e8ebb16642c9875d0c1515fe03c80770afd1dce3b98b9f026e2d823b9c13502822da23aec9a90c1d16a62fc85a88d4304dc0a08da48b571a842d546f38616403c0f6464580ae056c50386f3145e277c535864514cd1d168459102820b04bc015810521e51d0601a80391afd) (ReplayFast.packedGroup 6 0x309c5e682bb0472206205ac03f0c62166431e863f0b2618a40bb850d050e02443d3820f06be02cc05a8511021a14ec01e851904750a1e31f86290c7a18c40bb850d042e00fc2cc8593050e183407586f50a2214ec200832c850f00fc2d18593049a18c40e780190b320e0c37386f90a1e41d4143864484771ae41c186e6842f00fc00c85310c5215e406c81cf04763c0431f85350b46164c128826b05e2085c2f78106847718fc314863d0c6205dc28680190a6215e492d9234843318fc314863d0c6205dc53242178b46164c12687e10032000c01c83ad0a6242f48b484230a76085c1fc8627110e0a4451540bf8032086201fc5990c7a164c31482dd0476182c1568091017e03ac33b8fbf007d08ee00c8531047615e2177c5a30b26093c49b895911e10b762cc85930c1e0b5e00c82d6852f164c31482968577309c5d88c13179a2d645ca809509a607ec35642ad98de006400183ad0c7e14c44b782f103fa448a14bc38d0da10a2e2c985990c1a18fc131807300e2149c7b0823d09d106462c985990c1a000c890826300e6149c1c1823d187231645878191172908f600c8531123e28c421f8930847726a41aa42178a6a09ac192821703f217bc5f742178bde2ef20c5c5a30b26093400183ad08fd024631f85350122075a0c2c0190b3214c406c85c10af104660c98b868147046462c403f8032000c1d68917067a00642988753007d02463f182ec80ef000c01c80951ed101ce00c8003075a14c44978021184e028c50f403f803214c453e4019807e01e40398091030a01dc2c9842900ee0062048c03f012201cc51e8296812301dc2c98f59003300fc00c818b042e05b47d1823b08d2094c01f80510cc601dc0258003189e2ccc62b8b0d073e024211dc0771f4600fc025804d0515085e03b8297007e01e400c86310c7a045c2e98266831701dc01f804b009a00640bc816f022e3e8c466818a80ef0a5c01f80770d46289203bc03f144a00640be823b052e085c1c58593007e01dc2d1853504a2074c194423b8b2618a436882970b4618fc00c81711f1608ec01f886302fa05ec00183ad047a0bb453b84eb0eee211442d881b06b624ba14bc0190c7a18a400183ad2006010c01f428b893a062e5c98b7503422cca021c4f1000500fe0c5803f0032010c0778401030b1bdc224403f8516061400c818b02aa010c07784010b2610a43188629007e1aa44f184488517006402186310c52062c0aa828b072200fa145c185003205ec29a863f05da05f427581d7039e062c021828b0d3e098c35e85ef2202116a145c1850032062c0aa804301de18c42c986290da21aa44f18fbe8317061400c804301de18c431486ab1e72196a0c2c019008603bc0c284010661061600c8153008603bc18a838f1085010e00c86310c5206140218445052e061400c8043055a1ef42c984290d461b7c27083a480870ab43de8593030a00642d1863f0a6a0b74021869f07121bbc0c582bb02f209440e98f4305150aee318863d0c7e18dc31482ed03360bcc145418b8b2610a4011818b1199010e2c984290032168c021824d057605e4635852b08a2241a16ec2ad0f7a061435286a300320b74890817907d10b76351859308520aee08b83a4855b073c00c81850c6218a411d8445047a0a5e1c886a8847b0e2c00c423b803205f40bd85a30c7e164c29a825104760bb40eb8107008217ba11dc5a30b26094435186a50fc60ca20c2c0190c6218a419786ab030a073c3de83910006164c21486370cea18a431886ab00321a242d18389119a30dc6308c2518ae30445fe85b316ae05e40b68b0d04a22e4c11e8191883a0d0c47d4185803218f43148003075a400c0b880410b4218f427f8510820f18fc17684eb00060eb45f78b49177a2c04497823b1809021e2d18593049e1d4448f406597fa2f9412f8b3280330cbc51280188043000c5de8537184d006604380210d3e0cbc00c800300720eb431f85930a6a01940a88107085206140389037041a1efc3098231176e04943de8187119a0a5c5d78c6918222ccc30d80d10282080c423418580ca041c04387bd00421bbc0c280ff23d6062e26c8826830b06140838186830b00640108387020e019404381510f7a164c214832f0c7e03a40b9818509c2215483b41859ec20f12083c08700ca0cbc00c863f02ea05fc08380710b0e083439780e309ba42fc2a6410780ca021c2458f6100320cbc2a64065810e008400c80a7065e006453b87770c7e021c010869f00060eb431885a30b2614c429a8bb7020e10a408b87bd030a1e5c0c588cd0f5608c48978bcb09062f9403282ba820f010404380210d3e000c1d68bb7065e006453b87770d1214c42998191229240cc08341918c6218f431f85350a6618a4227410783221bdc31f82ef000600e49268561181a2f1c04a81fb020d008600c8535065e18fc0108071206e168c37e868b0f7d008600c86310c520cbc354806f055a021c01082dd23d6122c26c8c6b00a2000c29888931156220443983c90836312a16ec01920fa0cbc156877710a10ab600c86310c520cbc3548087080a1bf415682dd0682054436643418b2618a43688117080d0ab631f82ed00e2054415642dd803241f43188629065e1aa403785930da2021c29885350a660d0427184df02a21444819854b05b90d0600c86310c52)) (q (ReplayFast.packedGroup 6 0x2d5c00c8531002205bc5c98c25000e2f5c5fe838f0186304200fc01909c9004600c85310022013c028857f003e27e4455401f8022007c00c85310f4500867d18252803f0064008857f009a012c5bb81951669004603280230022007c0028117024a1ef42ab81cf09d60082032c5350a6600140118011003e045c08d8031024a1ef42ab80b3039e008629a81d70c5200142c986d70bde00848b3401f803214c412440118046007c00280030a6a14cc0328469022e004420080771762025408d8031011e20f4587842101561c4c548877d0e6201ec04a81b680f7000c0358135076e2ddc1cf873f18a101de00880bf0a59004600f800500ca045c0a884690046006400185a30b2614c429a853300ee2ec45d589bf017e101401f807b07ce106c3f0916903de08445cd8b9f1732011c08d8031011e021c57b88e7049e0044849831b1211021e05986c5120d01de002811708d2000c1d685310a6a14cc03b8bb718b2046c0928031011e021c587877b073e04546284087800a164c31480b30dae02d46134077800a045c0a880190a6226fc2bc80bf080a00fc03d916903de084408d812500ee14ac2d18593049e0064001805710e2284448389890e2e0c6c0e4848d178d01de29a8533006200143de85990b26183c2d180b90166073c14286f1013e18a400285930dae000c29885ef22ce118413d8453177a14e40ed40658046007c00c8623203200fc0328a3d18b1019600c800308361392011c005003e01dc08b815100ca14d429980910146021c08d81250062008c05981d6814700140538c6a810f001458680910006007c03b811702a2019463483eb175e025401c8bfd010e448460881410146020c1028fbf17ca17ac023864f1849028e00281170b2614d429981d503a604741144087800a000c1d68793010d0246002801f00ee045c0a88065175e0494001800518d20fac04a8019075a16642c987230c1a182483e838d0f262f2c60888a10ab901960028baf012a006400180390a6226fc2bc80bf080a00fc5fe85eb22d201ec0f7821118222f940a080470122204414c875104ae44740324091800a000c1ef83e7189e0a7c62b4077800a007c00c8531203200fc038c24918d100fe00c866c803f00642988637000a19d4124801f0c6e001433a8c690f7a2334002872c803f18dc00286750032007c06c8236803f18dc0028675003e00fc254401f803218dc002867509ca14c42998baf18c2315c04a8143003e46441fc8497094a26348b48be50d260c2200fc01900ae056c31b80050cea000c53383af175e31840a18123189d001e6358005800a0064028804d0c6218f42e981cd094e224a002c0190c6218f431f85930a6218a4002800702fe05d4286801f06be1b4428787bf17ae01dc14b84f300e21bac7b084bf104d01de2c986290da21bd400c80030e46028c272401f8c7e18a431e8631000a05d4286817b02fe007c288812509d5001e002817b000e0d7c00280190b2618a4048850f02fe05d40e786d101d613cc37a80190006015c0ad872314d6139448a888714ce2ffc5d88c6305260ec40a1807681d71fac00c8003075a16642c985350c1a2edc0c8828b03a63d0c0f7901906c2446c3824091800e00fe00c85310c523c042bc4007800a05ec00385a30b26094400fc63f0c5218f4318800502ea14340e78511024a17bc08c8ba0800f05fc002c5930c52001400f800707221b42003c01f000a001c048838b072200fa048c01f000a006400183ad0c6218f431f8629137e400c0b88a64803f001431f801f06be05f4075809104c60bc435e852701f21ddc47840f98b2618a41c786d081d7007c2c98629030a1b4200fc5a30c7e164c0038251003e024413182f1016a1af200fc5a30b26001c1288005003218fc29a826b05e2007c06c838f020e02d60e785ee803f18fc2d18593000e094429a826b05e2006429885790eba0bba003c17d000b0014003835f0f7e199c14b87770a1e060a003c007000a007c3188599030202d40758a770fae134c80487d70032000c1d686f90c5e0a9430382bf0e7229cc88f807681d70014003838d016b007c01f801f000600e45d98b5b18de2c4404a813b07d603ec83e87bf059e08c484d8a8903322fa417e8b78807f29dc07d401f8032000c1d686310c7a14c44df806f131a14ec1fc805702b629a427284bb13de29741e48a2e800f00140bb80070c523c040028177007e001c07482190a7641d48fa8025055e007c8f28260800f14d481b80070c7e0bc400c80b50eee0f345d88193172902d629a9037071a0ab201fc00505560d7c00280190c62166416b90090df1001e31f82f1003214c44df8bd70a7607f40af4005800600e42d18593042e00fc12887eb0122062c13186bd0a4e247c00383eb01ca08f429b85eb15f22d0414d813b0e9e001488240078a4e000c5e68b59161e418c0fc800702760e8c1d9873a807f085c01f86310c7a18fc31b85310c5202d4176816b01d602440cd82f304620d7c04581770166143428886c7021a11a429d80f30e7e13d407c81670bd607145d08b3f173e27e416a89ac82cf13d429d84690032000c1d686f9216e003c3f081c502cd03ae10b8629016a18fc01f86310b3218f42c981770a1a083c30680eb0dea144451e853a841f1ddc2d18593049a18fc176801900060eb43ab83cd17fe) (ReplayFast.packedGroup 6 0x1e602583528063012c018407580960232028c04b0661013687b8fbc80971fbc026805100960fdc44040558a12046a026c88100aa013444c86150a42224a026c05500ea014402680790a26224c33f813522b21bbc27741bba16a075c24d40e38962038a0cdc4bd0e1a11543d78fe881630c1c05890be832306ac0d28dba831738340c98de080fb01f486941879f2a0472081c179073902d60c383b9030101ee0cd8e0500f636d405a81a51bbd02d60cd8e0500f636d40d791b71a1502c618080b4812b0fe438c854907b101ee0e68e9d01de06ec6b2814900f6040c0b791b702e2329c6858ea1019602541ee840107f60fd474f8e971e463a6409f80b0812b3a3c653804d011a0cb40f78e87072a04f40c882d5060a1d7c3b086c30cd239d439e909b002611cc22881df1d3e084484c825c80f7073474e81bb1aca01ec09f813d1d3e3a1c200818a80f706ec6b28ddf01ee073474e8149009a025474384331d46062c200807a8317073474e80ef009a0cb203dce9f07e2359404583fb07ea3a5c7918e9902261c7c39287850f020c444a7818b094a13442ad807a831704bc015832503a902566ef81cd1d3a073c3938767012a10042018e9f1b7a3a8a04acddf039e1c7c3c281cd1d3a03bc0a4804d180602340c58e9703b6025425284b31d3204a421891c91a15076e0a4804d039a3a74077808d1bbe073c39387670376076c6b2418b829201340e68e9d01de02346ef81cf0e4e1d9c0dd8d650316076e74f80051b7a39141088ea283af002c25d41d38cf21aac78485708317052402681cd1d3a03bc04681ef1bbe073c393876703763594601809503a613bc344818b0645074e25a8c0301220c0424f4095a162209432e8094839f06ec6b285df1d1d07360e781bb1aca06d43dc8e871d1e07346ef85df0e4e1d9c0c841cf893e07360b78ca7037635948db81711a163a8474791a70e261d8c0e68e87032304f40c841cda36e0bec1d54191862e0b541ca81910639070e12580af0cbd06ee0b681c306e606ec0e680c51a1507360d48dde838b032c0198c49234d070e1ca816d1bbe0bec0d58e94835b41648d3419b833606646da419b833a064c0cf8d0b1bbe3a540da80fb85f603ea0c8c3050b55062e16a8e8e830b0b340b08fd882570cc4095871a83070bdc25f416b86b20d6c471416780ae050e0ad811a826b013440e411d8236056c20b411b823629c408e89df069e048e09181671229048e53781350246266a09ac11d13be046c538837123be3d22091c11d13be050c0b4811b14e2297c1ae812312b608742c48f1b0ffe1eec09a8a6b02d61bbc61484cc826b046c09a416b80ae04744ef811b14e20dc4091895b0b120a3c117875514d1059e08e8ffd13bd050e08e835113bd048e08e8f1913bd047608e899b028629c4291851d0245057e85f802282871a0408e899b06ea15ec371813b8386165209ad25d14e1048e52e809f14bd04760918fa7056e162408e8a6f0dd6010437a8a7100ae29ac1b4864d0ace12e448a880d10121714589876d14ce140c2b1904b0a7a086c1698344823b0474091c11b14e1047637886ef14d6281c5178057086e173c2c4835905ea498c2af895b14d20ddc3aa411b8a4a28ba08ccfff123d045e7b689a0822b191c3359236821b19e432e810788aa023a07dc39702720e72072c0e505d1010e316830c8037010c00d40f98136214c7d940eb88aa489a072cfe107ad000e00185a881c7000c3a240d9800645e2061c0030a8902fe00185828173000c8be40b580060ef2059c003058102ae00182448133000c04c40a78006425a051c0030425027e00183ca813b000c29f409b8006473204ac00322c1024600190a0811f000c321408784423cd203dc39f079d01de2cb859f0c1101ce3b281dc80e3067c7c8406f8fea000c071827280cb090437d404f831e07940f1401b803613140cc8d928087067c262403f807e06ac0cf81b319c500fe01f81ad1ba900fe0c9819d19cd008e192863a804318b436e401f8802105200dc1930c3d00662c681f68023006c14140078b7a1092002c1fb101d000e314859300320014008800300f201d400f84ef022e001c0b686d70041007e0018637000a19d402140038022007c8b58023000600442cc859323621822011c005007e1cb4011403f8022116c00f4023800a1ef40018007002214d44668117024a05e427581cf0a56241c0eb8989092201ca001c011003e055400380050032000c870811702f2008c210852b01362c42011c0050b26006400f801102aa438408b8179039e18a436b812509d600fc10889bf1312241c2488812803f00143968007000a1ef431b86751199001e0088005003e013c63480650bd6001c037816d02f2008c5c9406f800e007c00280650022055400c85990b26045c27783910a3101960278019000a1c8c634404f8022055400280190a6215e44df840521c217ac5fe9169022e30440b68179184a2e4c3258b0c80470e440028b0d184a2ff4072804e803f00642988637000a19d403880050c6e19d40088003004605b40bc8b93161a019462b841d003d01960028c25003214c42bc85eb00de19945fe81ef009f03541cd40238aae001463086370cea006400185930a622d5c23a813f00462c3400380d917ae315c5fe841d08b2282404e81f906263b845054023800a)))) (q (q (q (ReplayFast.packedGroup 6 0x3b40b8816f02da07b41e980ef09ae0bcc24d801d03aa153a077c17103c62332010c17102da010c186864100420a540b340e79b160b5475d40d78156205c4c040d58722003405380b302da008c2f740b3829203b41c5838505960d4478c8227058a22cc7f2830d040e21547c6857303d902ae1b4836b1291029e1c88186814335ec7598e61000a37aa04ac277034d0086010862d0c6a084c35440919d663b943468ee880f718ac31c86410c661154059830e80db16943f940438c4a010a028c1b303563392024c1911bc606c46c84047836206cc66c401f86ea15ea00cc003008e0036001801f1b8e003468b80cb034202ac658400da36e03ba001c00d1db2014476883e3014235dc001801f1b8e04cc01a80491c2e06346f3822b032e3b1c09c807b00321a52024c00d1db202846bb8003009211cc06b8eda80a300340508003009218649164049803e371c0508d7701ea04cc089871f0e560f1a001c00d1db2007c6e380a11aee03d40998045094a12ac768805102261c940019147014d000e00f8dc7014235dc07a813300a2044c39487a9001a3b642558ed1094a30b403684d50d12012470b80911d5e494c0ff81f507f23a3c73e83a7012a096c1388002812307bc0488edd040209ca048c153003e371c0508d7701ea04cc11b83f91dae0cec0738d17196206840d6826080a3003476c801f1b8e12ac76884a5014209ea024c1b5003e371c115818d032e379c76380911fa900660f981ff1cfa0be4757400d8032035476b801f1b8e02846bb80f502660124028800d0fca05bc68b8cb1035a097a028c01f1b8e379c028818d1c2d038688e818080a3379c024801f1b8e068482f8d168093006406a8ed7003e371c0508d7701ea04cc022800d0092379c0d081a31a2e3b1c1c2838104fe01ec75785ab01ba1c2c089866907ba03dc3924049801a05bc65881711db6007c6e380a11aee03d4099801901aa3b5c0d6825c801b006406a8ed7003e371c0508d771c2e036c07a8133001a044a00cc01f1b8e01240aa8469014235dc06b8edb08ee3b341fe826709de0ff400f8f9701c2014400c40d7803e371c0b880d681ef0b3c00f8dc7014235dc0998035008a3abc78a813500f603740ff8f9d23420fbc766802f1db9035620080f71bce007c06a8dc681ef45ac6db92308123079413f809100f503be00f8dc701af06946f340a18142035c00f81a51b8d035e0b68de681ab068413140ab82de379a053cfef1d99028600f8dc70093066470b404784d6385a00fc01f1c2e48c40cf81931d8e03ec6f3401f825e007c76b804702da0124215842f1da2345c25b80e120be028427f86e524690126023816d1bce012476c801f1dae0fb40bd81791db632c420f80d7087a4622023c0491db235dc09f801f1dae0fb409784a503c21e8454880471bce05bc8db81711962345c8d38eda808f3b646bb813f094a3b5c1f681e10f421acc54880f7242602ac39082cf02fa11a491686271962074c06b838b227a0f0c228401f814e379c00f817b1aee03dc0248ed9027e05f465880ef025208dc1c582fd04523b7403d8e7d07ba0fec06a8201008e48b4385412980923b6400f814902f635dc09f817d0d0632c40538de701de04bc2528eaf0406001472d81290ef20f7420183fb1dba48b40b141299d5e3b64102820d042239f403d8edd24a6011c06a83f118cd007e00f812f009202ac7b0902502cd007e053812f003e3d347d39234803f05ec077812f003e110a055cd771db202ac76d40a7825e012476c816d1aee05c40538eda8157043c053c4730376046a048c1f31cf90126097804902de3e9c0be8f4d246901261418d77025e12cc7688049096230b4658803301223b6c1428de7014e3b5c2008779065607bc757813d000a396c106821100f60e5476e80d501b20f947ad84890d120952053c2851bce32c4049812f09663b44252842b014e3b3409482792315029e0a4812f096212cc7688cb101223b6c1418d7707c2012461684870d1202ac34e80a68157035c0198eaf01563f22142c09104bf05c476d409199620a0c2808189050635dc09784b31da212c425a8149185a46dc68b843103663b1c17d8301060a03641c28eaf1cfa01ec2d5813d04be0b6c1ee83e507be3b74766869b012213ba141cc2d016205b476381ab1bcd04be0a4812f1166379c012917f0352345a13dcfef245902fe85f80bf1ec1080e0f7820300ea100c76e427387163a3a055ceaf03f602ac72d426b81a603347db8cb081573abc61681f503fe080c73e8e8f01563b72131d1c91a2d098676d81711bcd09768db8d1684af03f484c42538422472c8b14135841a04d20ddc45503750946273867909dd075610a81d4805f3e6401790e8835f36ec0d78d10849f322c63d8195192d093628b81e084930d3c91a42458a3a1eb2120c625236508f6553811c817f1a1c05f41e983d2078a11dc3250dc60c2c34390be84731a04371421786d21612091c15b024504ae0a682168097012c0954237809610ca117c04b09b908a6025832c843b012c240421b809611c210cc04b0f9d085e02586128427012c222420f809615da0fec04b0e1d07e6025879883ef012c2a841e3809613ea073c04b01cd0776025877483b7012c2a541d780961daa0eac04b1dfd073e0258758839b012c37f413580961b82046c04b0d99) (ReplayFast.packedGroup 6 0x47e09d801e823b08841b385db0c39046670781b11b3501fe1c48018805b00b4012812d00fd025633f900720bd005616a80148023004404a411380224962087c0110bdd041e008893a820700448b3410180222aea07ec011128903ee0088ac881ef004455640ed802222f206ec011136503560088ad0818f004454e40c58022286205ac011149502b6008896a8107004447b406f8022249a01fc0110b01009e0088616803701bc3aa8499007e006c2bd837d02ae09f406280c70302020c040802703da08ec805806080df00fc8418499003601bc056839302960c9417b8061830202d404980fd00c2049a056c2a50fe901be0618011015a00fc24c829d0b8e01ba061c011073102b6008803f0fea0e62053d08304fa02ba052d25d0c01028606a8484811f169c2ce8411081e0b7c0fc827508ca023a04ec50b013a0b24163821c80f31e1c0e485b90cae087c1ab82b70ee21dbc58987470eb63c4c41887c50e3a0b841f581ff08dd0186343810680bf02b4703404d8b5e013202ec5d10b9e24f202dc7610645012e123820d01861f32008c0a70021010604f8600802301040b3903d009601040b380110f8e27b2008c04b00ba01040b38661082e19ac11e84a31e02164482a89af12460adc1ab815d12ce0dcc0088742809701040b3850f00ba01040b38a970cc2105c81e8061009604642fa89aa80970c6433586490ac6012c42788f11312212c10f805b00be1e0c58987db0fe21d3449587e90d22037414984390fbd017e2b185cd0cd61adc3f690870fe21eec13484131255016e22b8455095d012e33586b700b6241c03c87830f66017c02540798fb611ec48640618b9a17ac4bd89e911fe19342b181c90afa112a02fc44d0fd9017602f805d0cde11b420b823d023a143c4f98abd125226d402dc21f0ac60adc1ab86db00b610b43e08159021e1d240c480a50485017e08e87c70cde2b2a02ec041207a059a02dc2b70db6087c1ab879a8073393c736868d1cdd00be13a84fe8017016c01a80370072357c3a082f31ac200bc02e800b1b1a154c2f98d8280bb21b401a80390066320c3a088ad113e361c21b887c80b7017c01980350072320c3a0805b00ba018403c817d1aaa06dc1ce84270e660cdc0b3848714b6142c6c4824d112901e643680350072362c42c88b90a1240f408d405fa07a00cc01a803919061d0401b8d5f048e059c12983390d9d00e60198037007203dc03c80a11972327c080805f046a049408f816704a603ec35786a9010a094202fc0330142040411a82cf01ee32ac01c8cb900f21f74092811f0246059c02f80fb01da325a080c101006e00cc0508c9f01ee240403c4101847a22e400c8ffd0fa10286080817f0142059c00c820b023622e43e881dd112a16ec4364101846a0b3c07b807901d200e40928179023e059c34480fb1d6e38a402fc05b00ba017c19a40fb83aa1abc35483fd04a103de07b81250236056c19c805681ef03dc07d80a1806e00e40bf915d014222e44fb889c81f7212c07b814f024e059c00c817f041622e43e8835d030a207a07bc033006e327c1758033007232e42498cc1006e327c17280a18032457445c87d103ba03da03cc0a102060e74019816d02f60064660818711721f4403c80f7912a141c43640f5832a33fa050c103046a00cc01c8cb9073a02847bf8033006e327c171805702b6404408d40ef858e079a073c6410305038e841828081af0e3c00c40d58cfa392c16c8eaa81672b2c1168244815b4884709408d89b6135c04640a187fa123c0b6817b04ce3d34247817b0a0a082c4668cc0812b1be400c4093a17e41440c040918dee0cbc010839d04321f2427b839d22161842010c6ed004101ee1ba8238803b00741ca4053828a1c22025c7830449008e11786a680431bdc15782b1065e00843008093045e18b4357820f0aea012c029833280430cbc37b801d872e00361c88fa7071600741c2824105ce03b40dc8075001a01ec010816d02e20a52010c3850722007401080ed014100861c883850716007404a830a801b008c00e82e7070a0e2c04882410722003405981710da6008414e85ee80430e441c2838b001a00741738091004602b405981710042090436988cd01aa09640b340d583d20c2a059c30b01da069c13b80c4815b008c0dc838507160074173830b0b9209041c8816d024e040404a908a80470e1400e838b06160e440118f450b2a05b434280950fa9029e0fe8248814303140d3409185963c64379401d803a0e4400680a701660e2c1c280a10bde08c414e82ab0122035c0558eb31dce37ac0bd817d1af632dc2ef82d50fce1c9438a8f4a814303b41c58391046a161c81e859521fe059c1068093845e3dfa048c38b0722029c059801d02920e1414e82a7055602444b689f301ae0d9411a8587207a0af461d8f4721fe059c18680e31efd02460a481cd053a08c428080ed072202cc1c58385014205e485f8091024a027c4664091894a0f747b080ab09ae1ac47598deb196e3b9402b8093028a078404887a103ae075454884790159028614e838b070a0e440c482470156028200ec1490722003405380b307160e140b681710046035414e82a7039a007401040d792da2b444da8acb060627ca010cee701ce035a00ec1491fca00840a4817102de3f94459801d0382163c8ff8806803b)) (q (ReplayFast.packedGroup 6 0xe01081670002003400d82a505623f84006800105620abc1558005014a0234004800b071a005400b819b05fe00f41f983f901ce126c03b81731e1e0344001401782ea05dc0688003059605840b2803107a200f439a4003821e000a00ac6050bfe17ec1fa891a801702940468005001605a4000801d0c060034155802100ae043c02f8013833e175a005c0a5000248d4378882080130294046845504c9001615582af000a0e3409281d9202100160008325003900060f28001000a08341c3837f001a00240058013029a0db418080b105da00548ad84b101b2005c15481cd0046135c01f4017870e043c00c4015800200342f68180802704cc0068387002638dc0a28001000a0c146ff81f500320164004837f0352375c00a8d55006a0b543348027063a3c1c71c876102ee1a6464b812d1a7e1f7a00ace37028a016485f814702e612940ba8699192e38e401981c500a638d40eb8e3a80270674004400b833a2ed2004c373001a0e1c0008cf71672004c0128133000a0c1468281f5028201641068019001202c40958015199a34d4697803505aa15a2004c00d19ee2ce401281f5028201641068d3700e633340a3800b18f600cc01480f123aa0acc03a80171a7217ac1ee8d2f0a820022014cd3719ee016469a83ed1ed1002e0068cf71672009402c820d01d201d41ee800b1ed1009634c804b0ad50056259909902be00ac0e8401382660e1c0068cf7028201640028001041a006411882a9048e1a6463d8033060a34140fa80131a5e103469b8017199a0b541d180152136132c02d40179672016485f8147094a12dc2f080bf1a7211a41df401382660e1c0008005060a34140fa824718f6003434c82ab046233dc0a080190026333416a909b0ec201641d1832307ca0f7c3448d39211e34aa009c3870002091c63d8033001a1a640998cf702822ce402c800501620c1469b8d0507c607d47b4400586e61fd400240098d1a15b2002c387001a0f5a000c133070e003400480250026005c033806b0002325c0748097000900960068009070e04cc00b806700d6000464b81731bae01a40d48cf6800337ec0fd801905a60004887401786fe1fe4099800d070e00246fd81fb00320b4c01b801306ea0dfc1b9836d020e005c11f8c9700d2016467b80250052453c05d80fd02d62522014cbb500c604f4350812d1aaa0c0418380a2804b03a40068bb5042a1f342fe85f90131005e00c8dfb03f60b4c1b18083103200946ff801720ce07c42ab87370ce23e443b0880b063a0c7c3d981450d1d00961b981fb00320b4c01b83050d42453c06480e4802f38ec6fd81fb00320b4c6ff802920ce07c439b85410ec238b418e831f0d42095c7e940098266005c0fd838700320b4c0a0801306ea00341b9836d0b2a0c7408387610d66009403380db01a603340048039031e093c670817302221a5a01cc1391dfa1ba2004c14103f60b4c18e875f0e7a0d8c1468305001208cc02781bd0b7e077c1368f6300e1009609981fb070e0064169879480031cdc54882d3047e00040544017870e005c1c38595001a2f44180819d19fe04e403480250301009e16a84730cd100960a38060802f36b40ca818d19fe04e46ec401386da004c0348133070e006414e8017004e004c09c8efd0269004e0138133002e009415482a7070e00640068013018201640a0803705a607ec18e8767024201d41ee8707086a0a22009c0270266005c1188012804f0c140998017028200942348231070e00641a58027008a0dbc6af402782660e1c1a580170282009415582a9054e08c400c837f028e01d41ee800917a2022418e8321059e02c401c81d7004e39aa044c7690f522f4423490bf016212942678e6c8013050401b82d3063a1d8439b81cb20ce00248a780cd01a6013e68280691945005e1188133070e00641bf800d176a37ec16981fb002e16541808305060e37fc01480a320ce38dc39b8145221d005e0998387001a369409b8dfb03f600641698037004a11a4118831d0cd21d846aa873720ce37fc00b804e804b08c40998387003200340128139011203846d28dfb026e00dc16981fb063a1d84359873720ce37fc00b88010d2d005e09c8387001a33dc02c8017019605cc64b4017855604cc1c3837f001a453c1ee81cd02a238dc09683e3002e38b2070c025027208c40998387003205040708173051206dc398873315221d8c07a82d3229503d667f8209193d03860448025027208c40998013870e0064006814101820b4c0fd831d0ec21cdc0e580130d861a5a060c0f51b5902261c38025027208c4099801906fe00342ca83051ec20d2c0148141008a33fc6af80cd00e70b543ca404585a60c743b086b30e6e04ea014cdfb1bfe355421d807320cd00962ca82ab05520a741188133070e0064006813f031e44740608029004a0f0415080e1024e47ac0448131217604d46d28dfb192e38a471a8703008a07ec22c815b0f3a3d6a09ac2b9026a0b4c0fd8794827f3d84182800502821e241a5831d0ec21acc39b813b1abe177c6ec413b8396419c009901b1ac100166aa8dd7000a37ea09acdad031a3762099c37f070e0034706818b033a04e4687412f8a122852096ce0d1c6e15bc71d411f8dde3e9a03dc11f00f504a606e893f12f626d416188f08247048c67481ab1a3d048e0d981a91bd1) (ReplayFast.packedGroup 5 0x21404080171fc60eec7e880f30216042407f801f0cfe003200fc6ef00ae0024007803107aa007c0cf8118802f003c0188017247a3afc7088093032e370200dc00f0035007e6dd8ebf1d823af46b7815b07da1b2a004c0b7001e00c41ba8008801f00c403f803120521d54007817b02da3e940248057217e0df404a8515002a008c78587ff0246473c081400f8062035c3aa902903721afc013868106fa007c82f800f016e02e482890ff020a010c015808b0a8e015c0288700801f0df482f80310032035c3aa902900ae00dc00780eb1ea200a424d870102e20142013c031004e46dc024403180f600c201bd02902cd00c6023803102ee05f41ba801a80630de40188037008e150c011803b0a16140400a85b1002e00f403287ff0f7617dc14680af003d011e01b8031002a0de4011919908c6007c2ce85e5014e201c7ba83db00aa0c9c01fc9d906b2264201ec6ef20523f1c00080ae8077174402e8359129100de01b802306b2264428d89a6806f0de44f2837906f500c61bc810e8047008c06385210169008e05a83752052059c011851b01ed005606292470072005428d8a02802b283c01b811b002a008e2858022802b274401a8037023640f44c483590a16005c08f805700620c0c5098015129900de234803c804b01bc05680dd05a2040200bc035007a005c81e803a802f00d41bc851f006e0d642d7811f059e00943fb844724c6119c01e850b08ae150c3c58017200100f608f816680730de41a4923480670cbc1c94025804a1b22018c5cb0abe0132013c047035d000e0018373004d00b606a89b51252166c55e402784461b040198031007200b401e8027210615540478559007d008633d850b013a13647f481db07421c4200ac5eb0041004e2f58014801717ac00540038006004a008c5eb002101160488012807f1324009403d81f2004a01ccfb1002500de2f58112806b497400940338136004a018c5e3002500b62e18012805317ac2bc40278c1a004a012c64700ad0076343802c802728ec00e8aa90026142c011852f1595008e1ba85e68027004c08d402186e63bec85391dd15be07ac1fc90bf0751007654c8521148d005e0ac84f8802b0a7400880c303860cbc0bc817d01c60bcc050401388d2059c08f8acb002626bc2ca80fb038e2adc2c58a148027005c4f6801501f60d6480f87f7088e004c0df8922802703ec00b89ed06b2005480f87f7023a259c15a8abf0c42004a00bc46902ce0cfc08b80b2802b04bc07d40138a3a2aa450a80fb0ca214247c983690459003682984c080170dcc14e81c302de030a004c67f0dce17a400d8fd5000b004c70781b319e1))) (q (q (ReplayFast.packedGroup 4 0x2ac2764001800a0a74146804500021edc3c1874b088e1ff468d80d5015a03742e68087035241a2000c2a9054e08bc0008013065e033c3fd855704de09041dc806d1321002640180168007000c28580bd00261364360810d081619e432e8f5d07fe437c8c1816d0aae0eb409090d700360cfc022832f058e008418080330436073c08784a10049000e00284690036004c343809f0006002446180d5136a24a42da807c80130cfc087801300ae19243358369001216d42c28f79056e0032001c0150022002400d801100ae004c2db833f0032006c1b4866b0026192408a8f79000648ca008c005002616dc00d86bb0a52035452689b508120d64008800312da08841a685dd1009006e002803908fa27ca00cc525007d004e0078019008a16bc00f865300360b3c01c8013021e1b243fb844713d206fc48f40138026006c28e8aa48027001400f82cf001e0064022801b0b5e00e44f483590832258c1b9800b002a027402a8012803f007c4d54023800a180200fc005003e0104552401f8a3a006e0028abc8033001455e803913d2059c81e89ab056e003c02b866b0c8e0d6410b40179a360052007c00500120352006c5d91321002629280b4800b00d4018801906ea002400780310009002600d800901be3f2a004c01b00120de47ea8fcb1b6e) (ReplayFast.packedGroup 3 0xadc004834702b200ba006c00500360cfc0878129001a0024871834d11c9002600d8fab0012004c076807900dd002e0018167065e19e41b980ef03c50006002800302ce0cbc022809f0cf21174000800f06e6002c00e80ef03ee13f2007c0150236006c009800f002d000604f800302ce00040088373038605f401940118006059c08d809f00020044022801b002f001400985ad016a29344c8841912a500460098015076a140402285ad065e006c2948495086e46643c7878d0f0611ac68e81c7049605f40bf803305460dcc49f4001802a000c0b38045013e046c00d8013053a0034000800f94f2003a006c005067e)) (q (ReplayFast.packedGroup 1 0x1422e801b0026000c0b3811b028619e404f8045065e00040068373001600740778501002a0ed401683690b9a002406e800711e1002600d833f021e) (ReplayFast.packedGroup 0 0x292350046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26591 : (runProg 6 (evenMask 217) (s26591,get4 s26591 0) p26591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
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
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h48 h64 h78 h91 h94 h96 h102 h103 h112 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26591 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),(R (R Z5655 u102 102) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R Z6490 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2902,Z7428,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z168 68),(R (R (R Z4528 u48 48) u103 103) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1176,Z5782,Z1176,Z1176⟩,⟨Z2163,Z6742,Z2163,Z2163⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7621,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5109 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1379 91),(R Z5990 u94 94),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2348,Z6964,Z2348,Z2348⟩,Z3331⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5339,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1638 96),Z6238,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2717,Z7152,Z2717,Z2717⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4162 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R (R Z5695 u102 102) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1942,(R Z6549 u94 94),Z1942,Z1942⟩,⟨(R u57 Z2927 57),Z7461,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4651 u48 48) u112 112) u114 114),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1213 96),(R Z5803 u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2187,Z6812,Z2187,Z2187⟩,⟨Z3096,(R Z7684 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z5173 u48 48) u112 112),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6054,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z7007,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3413⟩,⟨⟨(R u15 Z716 15),Z5379,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1689 65),(R Z6310 u94 94),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2747 117),Z7196,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4250,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R Z5731 u103 103),Z1098,Z1098⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z6610,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u121 Z2944 121),Z7506,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4670 u48 48) u112 112),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1270 121),(R (R Z5844 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,(R Z6880 u64 64),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7736 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z5202 u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1449,Z6114,Z1449,Z1449⟩,⟨Z2623,(R Z7052 u64 64),Z2623,Z2623⟩,Z3501⟩,⟨⟨(R u65 Z840 65),Z5408,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6370,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u117 Z2781 117),(R Z7251 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4395 u48 48) u112 112),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1137,Z5763,Z1137,Z1137⟩,⟨(R u121 Z2125 121),Z6674,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2978 121),(R Z7538 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4732,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1313,(R Z5861 u114 114),Z1313,Z1313⟩,⟨Z2282,(R Z6916 u64 64),Z2282,Z2282⟩,⟨Z3259,Z7782,Z3259,Z3259⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5285 u48 48) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6174,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2673,(R Z7106 u64 64),Z2673,Z2673⟩,Z3582⟩,⟨⟨(R Z942 u27 27),Z5550,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1825 4),Z6426,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2834 117),(R Z7352 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3882,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1004 68),(R (R Z5666 u102 102) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),Z6506,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2906,Z7440,Z2906,Z2906⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4564 u48 48) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1180,Z5786,Z1180,Z1180⟩,⟨Z2174,Z6755,Z2174,Z2174⟩,⟨Z3052,(R Z7643 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z430 65),(R Z5135 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1387 91),Z6006,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2365,Z6976,Z2365,Z2365⟩,Z3353⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R (R Z5356 u48 48) u102 102) u112 112),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1642 96),Z6260,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u53 Z2725 53),(R Z7166 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4174,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),(R Z5702 u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1978,(R (R Z6565 u64 64) u94 94),Z1978,Z1978⟩,⟨(R u121 Z2932 121),(R Z7467 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4655 u48 48) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1222 96),(R (R Z5819 u48 48) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u47 Z2196 47),Z6833,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3100,(R Z7691 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z5177 u48 48) u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1424 91),Z6070,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7014,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3420⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z5396,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u65 Z1700 65),Z6322,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2752 117),Z7209,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4275,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1115,(R (R (R Z5735 u48 48) u103 103) u112 112),Z1115,Z1115⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6628 u64 64),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2948 57),Z7516,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,(R Z4680 u114 114),Z334,Z334⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5848 u48 48) u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2245,Z6895,Z2245,Z2245⟩,⟨(R Z3180 u64 64),(R Z7742 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5228 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1471,(R Z6130 u94 94),Z1471,Z1471⟩,⟨Z2649,Z7071,Z2649,Z2649⟩,Z3534⟩,⟨⟨Z882,Z5415,Z882,Z882⟩,⟨Z1782,Z6382,Z1782,Z1782⟩,⟨Z2806,Z7257,Z2806,Z2806⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4406,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1151,(R (R Z5769 u48 48) u112 112),Z1151,Z1151⟩,⟨Z2136,Z6694,Z2136,Z2136⟩,⟨Z2999,Z7555,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z372 68),(R Z5076 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1335 u94 94),Z5868,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2291 u112 112),Z6928,(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3292,(R Z7796 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z5295 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u15 Z1569 15),Z6190,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2683,Z7122,Z2683,Z2683⟩,Z3587⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5566 u48 48) u112 112) u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1833 4),(R Z6446 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2847 117),Z7366,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R (R (R (R Z5687 u48 48) u102 102) u112 112) u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),Z6518,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2910,(R Z7447 u94 94),Z2910,Z2910⟩⟩,⟨⟨(R u1 Z176 1),Z4587,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1189,Z5794,Z1189,Z1189⟩,⟨Z2178,Z6785,Z2178,Z2178⟩,⟨(R Z3074 u64 64),Z7655,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z5148,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1391 91),(R Z6026 u64 64),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6992 u94 94),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3373⟩,⟨⟨(R u15 Z708 15),(R (R (R Z5366 u48 48) u103 103) u112 112),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1652 96),Z6274,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u117 Z2737 117),(R Z7178 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4190,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z5715 u103 103),Z1076,Z1076⟩,⟨(R u47 Z1995 47),Z6577,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2936 121),Z7475,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4659 u48 48) u112 112),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u96 Z1228 96),(R Z5825 u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2219,(R (R Z6847 u64 64) u94 94),Z2219,Z2219⟩,⟨Z3104,Z7703,Z3104,Z3104⟩⟩,⟨⟨Z546,Z5183,Z546,Z546⟩,⟨(R u91 Z1429 91),Z6082,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7023,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3470⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R (R Z5400 u48 48) u112 112),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1724,Z6342,Z1724,Z1724⟩,⟨(R u53 Z2756 53),(R Z7228 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4288 u48 48) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1126 u94 94),(R (R Z5739 u103 103) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),Z6646,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2952 57),(R Z7522 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4690 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1290,(R (R Z5852 u48 48) u112 112),Z1290,Z1290⟩,⟨Z2266,Z6902,Z2266,Z2266⟩,⟨(R Z3206 u94 94),(R (R Z7753 u64 64) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u68 Z587 68),(R Z5259 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1496 u94 94),Z6145,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2661,Z7078,Z2661,Z2661⟩,Z3547⟩,⟨⟨Z911,(R (R (R Z5525 u48 48) u102 102) u112 112),Z911,Z911⟩,⟨Z1793,(R Z6400 u64 64),Z1793,Z1793⟩,⟨(R u53 Z2810 53),Z7281,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z4487 u48 48) u102 102) u112 112),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1156,(R (R Z5773 u48 48) u112 112),Z1156,Z1156⟩,⟨Z2147,Z6716,Z2147,Z2147⟩,⟨(R u57 Z3010 57),Z7567,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z5081 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1339 u94 94),Z5958,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2295,(R Z6936 u94 94),Z2295,Z2295⟩,⟨(R u96 Z3299 96),(R Z7817 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u78 Z682 78),(R Z5301 u114 114),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1583 96),Z6210,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2697,(R Z7131 u94 94),Z2697,Z2697⟩,Z3594⟩,⟨⟨(R u4 Z973 4),(R (R Z5570 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z6462,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2878,Z7400,Z2878,Z2878⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4127,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R (R (R Z5691 u48 48) u102 102) u112 112),Z1018,Z1018⟩,⟨Z1933,(R Z6534 u94 94),Z1933,Z1933⟩,⟨(R u57 Z2918 57),Z7455,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4624 u48 48) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1207 u32 32),(R (R Z5798 u48 48) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2183,(R Z6796 u94 94),Z2183,Z2183⟩,⟨Z3088,(R Z7672 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u78 Z472 78),Z5156,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1409,Z6038,Z1409,Z1409⟩,⟨(R u47 Z2415 47),Z7001,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3380⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z5371 u103 103),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6294,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u117 Z2742 117),Z7191,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4234,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R Z5724 u103 103),Z1087,Z1087⟩,⟨Z2042,Z6594,Z2042,Z2042⟩,⟨(R u121 Z2940 121),(R Z7485 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z281,(R (R Z4665 u48 48) u112 112),Z281,Z281⟩,⟨(R u57 Z1254 57),(R (R (R Z5840 u48 48) u112 112) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2235,(R Z6862 u64 64),Z2235,Z2235⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7721,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),Z5190,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1433 96),(R Z6100 u64 64),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2579,(R Z7036 u64 64),Z2579,Z2579⟩,Z3493⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5404 u114 114),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1736,Z6354,Z1736,Z1736⟩,⟨(R u53 Z2760 53),Z7239,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4303,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1130,(R Z5750 u103 103),Z1130,Z1130⟩,⟨(R u121 Z2117 121),Z6666,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2956 57),(R Z7529 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4720,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1305,(R Z5856 u114 114),Z1305,Z1305⟩,⟨Z2271,(R Z6907 u94 94),Z2271,Z2271⟩,⟨Z3211,(R (R Z7762 u64 64) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z599,Z5269,Z599,Z599⟩,⟨Z1507,Z6162,Z1507,Z1507⟩,⟨Z2667,Z7089,Z2667,Z2667⟩,Z3563⟩,⟨⟨(R Z916 u114 114),(R (R (R Z5535 u48 48) u103 103) u112 112),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1815,Z6414,Z1815,Z1815⟩,⟨(R u53 Z2820 53),(R Z7319 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4520 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1162,(R Z5777 u114 114),Z1162,Z1162⟩,⟨Z2157,Z6729,Z2157,Z2157⟩,⟨(R u121 Z3028 121),(R Z7587 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z395 1),Z5087,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1372 91),Z5974,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2344 u111 111),(R Z6949 u94 94),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3311 u112 112),(R Z7842 u64 64),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R u78 Z689 78),(R Z5329 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 Z1592 91),(R Z6230 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2713 u114 114),Z7143,(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3603⟩,⟨⟨(R u4 Z982 4),(R Z5576 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),Z6471,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2892,Z7409,Z2892,Z2892⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z990 4),(R (R (R (R Z5656 u48 48) u102 102) u103 103) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R Z6492 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2903,Z7432,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z169 68),(R Z4550 u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1177,Z5783,Z1177,Z1177⟩,⟨Z2164,(R Z6747 u64 64),Z2164,Z2164⟩,⟨(R u121 Z3039 121),Z7637,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z424 65),Z5112,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1381 91),Z5994,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2353,Z6965,Z2353,Z2353⟩,Z3341⟩,⟨⟨(R u78 Z700 78),(R (R Z5352 u102 102) u103 103),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 Z1639 96),Z6242,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2718 u114 114),(R Z7157 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4163 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),(R (R Z5696 u102 102) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1943,(R Z6550 u94 94),Z1943,Z1943⟩,⟨(R u57 Z2929 57),Z7462,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z225,(R (R (R Z4652 u48 48) u112 112) u114 114),Z225,Z225⟩,⟨(R u96 Z1216 96),Z5816,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2188,(R Z6817 u64 64),Z2188,Z2188⟩,⟨Z3097,(R Z7687 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z482,(R (R Z5174 u48 48) u112 112),Z482,Z482⟩,⟨(R Z1420 u32 32),Z6058,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z7008 u64 64),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3415⟩,⟨⟨(R u15 Z717 15),Z5381,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1692 65),Z6314,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2748 117),Z7200,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4258,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,(R (R (R (R Z5732 u48 48) u103 103) u112 112) u114 114),Z1101,Z1101⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),Z6614,(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u121 Z2945 121),Z7510,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4671 u48 48) u112 112),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1271 121),(R (R Z5845 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2240 u111 111),(R Z6883 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7737 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z5205,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1450,Z6118,Z1450,Z1450⟩,⟨Z2634,Z7066,Z2634,Z2634⟩,Z3505⟩,⟨⟨(R u65 Z843 65),Z5409,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1764 u102 102) u114 114),Z6374,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u117 Z2783 117),(R Z7252 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4396 u48 48) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1138,Z5764,Z1138,Z1138⟩,⟨(R u121 Z2126 121),Z6682,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2979 121),Z7540,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z366 68),Z5057,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1322,(R Z5862 u114 114),Z1322,Z1322⟩,⟨Z2284,Z6917,Z2284,Z2284⟩,⟨(R Z3260 u111 111),Z7785,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5292 u48 48) u112 112) u114 114),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1553,Z6178,Z1553,Z1553⟩,⟨Z2677,Z7112,Z2677,Z2677⟩,Z3583⟩,⟨⟨(R u91 Z945 91),(R (R Z5552 u48 48) u112 112),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1827 4),Z6430,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2836 117),(R Z7353 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),(R Z5670 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),Z6509,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2907,Z7442,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z173 68),Z4576,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1181,Z5787,Z1181,Z1181⟩,⟨Z2175,(R Z6763 u64 64),Z2175,Z2175⟩,⟨Z3060,(R Z7646 u94 94),Z3060,Z3060⟩⟩,⟨⟨(R u65 Z431 65),(R Z5136 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1388 91),Z6010,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u78 Z2381 78),(R Z6981 u64 64),(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3355⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5361 u102 102),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1649 96),Z6262,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2729 53),(R Z7169 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4175,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R Z5708 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u47 Z1982 47),(R (R Z6566 u64 64) u94 94),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 Z2933 121),Z7472,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4656 u48 48) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1223 96),(R (R Z5820 u48 48) u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2198,(R Z6838 u64 64),Z2198,Z2198⟩,⟨Z3101,(R Z7693 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u91 Z529 91),(R Z5179 u114 114),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6074,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7015 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3422⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R (R (R Z5397 u48 48) u112 112) u114 114),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1706,Z6326,Z1706,Z1706⟩,⟨Z2753,Z7213,Z2753,Z2753⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4285 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1123 u94 94),(R (R (R Z5736 u48 48) u103 103) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2082 u102 102) u112 112),Z6630,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u57 Z2949 57),Z7518,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4683 u114 114),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R (R Z5849 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,Z6899,Z2256,Z2256⟩,⟨(R Z3181 u64 64),(R Z7746 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z5233,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1472,Z6134,Z1472,Z1472⟩,⟨Z2658,(R Z7072 u94 94),Z2658,Z2658⟩,Z3536⟩,⟨⟨Z885,Z5416,Z885,Z885⟩,⟨Z1787,Z6386,Z1787,Z1787⟩,⟨(R u53 Z2807 53),Z7259,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4418,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1152,(R (R Z5770 u48 48) u112 112),Z1152,Z1152⟩,⟨Z2138,(R Z6698 u64 64),Z2138,Z2138⟩,⟨(R u57 Z3000 57),(R Z7556 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z5077 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1336 u94 94),Z5872,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2292,(R Z6931 u64 64),Z2292,Z2292⟩,⟨(R u96 Z3294 96),Z7797,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5296 u48 48) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u15 Z1573 15),(R Z6194 u94 94),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2684,Z7124,Z2684,Z2684⟩,Z3589⟩,⟨⟨(R u91 Z961 91),(R (R Z5567 u48 48) u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1834 4),(R Z6448 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2859,(R Z7369 u64 64),Z2859,Z2859⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3971,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R (R (R Z5688 u48 48) u102 102) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1925,Z6526,Z1925,Z1925⟩,⟨Z2911,(R Z7448 u94 94),Z2911,Z2911⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4596 u48 48) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1195,Z5795,Z1195,Z1195⟩,⟨Z2180,Z6787,Z2180,Z2180⟩,⟨(R Z3075 u64 64),Z7658,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z462 u14 14),Z5149,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1392 91),(R Z6028 u64 64),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2412 47),(R Z6995 u94 94),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3375⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R (R Z5367 u103 103) u114 114),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6278,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u117 Z2738 117),Z7179,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4198,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1081,(R (R (R Z5718 u48 48) u103 103) u112 112),Z1081,Z1081⟩,⟨Z2000,Z6578,Z2000,Z2000⟩,⟨(R u121 Z2937 121),Z7477,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4660 u48 48) u112 112),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1231,Z5837,Z1231,Z1231⟩,⟨Z2224,Z6850,Z2224,Z2224⟩,⟨Z3105,(R Z7704 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z548 4),Z5184,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1430 91),Z6086,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7025,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3471⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R (R Z5401 u48 48) u112 112),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1726,(R Z6346 u64 64),Z1726,Z1726⟩,⟨(R u53 Z2757 53),Z7232,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4290 u114 114),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R Z1127 u94 94),(R (R Z5740 u103 103) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2102 57),(R Z6652 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2953 57),(R Z7523 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4706,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,(R Z5853 u114 114),Z1299,Z1299⟩,⟨(R Z2267 u48 48),Z6904,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3207 u94 94),(R Z7755 u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5261 u48 48) u103 103) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1498 u94 94),Z6146,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2662,Z7080,Z2662,Z2662⟩,Z3548⟩,⟨⟨(R Z913 u114 114),(R Z5530 u102 102),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1799,Z6402,Z1799,Z1799⟩,⟨(R u53 Z2817 53),(R Z7282 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4488 u48 48) u102 102) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1158,(R Z5774 u114 114),Z1158,Z1158⟩,⟨Z2149,Z6722,Z2149,Z2149⟩,⟨(R u57 Z3013 57),Z7576,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z387,(R Z5082 u114 114),Z387,Z387⟩,⟨(R Z1340 u94 94),Z5962,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u47 Z2299 47),Z6937,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u96 Z3303 96),Z7819,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R u78 Z683 78),Z5306,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6214,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2698,(R Z7133 u94 94),Z2698,Z2698⟩,Z3596⟩,⟨⟨(R u4 Z976 4),(R (R Z5571 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),Z6466,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2880 u64 64),(R Z7401 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4128,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z5692 u48 48) u102 102) u112 112),Z1023,Z1023⟩,⟨Z1935,(R Z6538 u94 94),Z1935,Z1935⟩,⟨(R u57 Z2920 57),Z7457,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4646,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1208 u32 32),(R (R Z5799 u48 48) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2184,Z6798,Z2184,Z2184⟩,⟨Z3092,Z7676,Z3092,Z3092⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z5158 u48 48) u112 112),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1410,Z6042,Z1410,Z1410⟩,⟨(R u47 (R u15 Z2416 15) 47),Z7003,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3382⟩,⟨⟨(R u15 Z713 15),(R (R Z5375 u48 48) u112 112),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1657 96),Z6298,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u117 Z2743 117),(R Z7192 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4238,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R (R (R Z5725 u48 48) u103 103) u112 112),Z1088,Z1088⟩,⟨Z2046,(R Z6600 u64 64),Z2046,Z2046⟩,⟨(R u121 Z2941 121),(R Z7488 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4666 u48 48) u112 112),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1256 u27 27),(R (R (R Z5841 u48 48) u112 112) u114 114),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R Z2236 u111 111),Z6863,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7729 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),Z5192,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1438 96),Z6102,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2581,Z7038,Z2581,Z2581⟩,Z3495⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5405 u114 114),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1738,Z6358,Z1738,Z1738⟩,⟨(R u53 Z2761 53),(R Z7248 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4308,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1132,(R Z5752 u103 103),Z1132,Z1132⟩,⟨(R u121 Z2119 121),Z6667,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2973 121),(R (R Z7530 u64 64) u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4726,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1308,(R Z5857 u114 114),Z1308,Z1308⟩,⟨Z2272,Z6908,Z2272,Z2272⟩,⟨(R Z3233 u64 64),(R (R Z7765 u64 64) u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z5270 u48 48) u112 112),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1509,(R Z6166 u64 64),Z1509,Z1509⟩,⟨Z2668,Z7091,Z2668,Z2668⟩,Z3566⟩,⟨⟨Z917,(R Z5538 u103 103),Z917,Z917⟩,⟨(R Z1817 u103 103),Z6418,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2821 53),Z7337,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4524 u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1163,(R Z5778 u114 114),Z1163,Z1163⟩,⟨Z2159,(R Z6730 u64 64),Z2159,Z2159⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7591 u94 94),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z5103 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1373 91),Z5978,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2345 u111 111),Z6953,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3317⟩,⟨⟨(R u78 Z691 78),(R (R Z5333 u48 48) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1594,(R Z6232 u64 64),Z1594,Z1594⟩,⟨(R Z2714 u114 114),(R Z7144 u64 64),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3613⟩,⟨⟨(R u4 Z984 4),Z5583,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z6474,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2895,(R Z7410 u64 64),Z2895,Z2895⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),(R Z5663 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R Z6494 u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2904,(R Z7433 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4561 u48 48) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,Z5784,Z1178,Z1178⟩,⟨Z2166,Z6749,Z2166,Z2166⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7641,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z5114,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1384 91),Z5998,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2354,(R Z6970 u64 64),Z2354,Z2354⟩,Z3351⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5353 u102 102),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 Z1640 96),Z6250,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u53 Z2721 53),Z7161,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4166 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),(R Z5698 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1945,(R Z6554 u94 94),Z1945,Z1945⟩,⟨(R u121 Z2930 121),Z7463,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z228,(R (R Z4653 u48 48) u112 112),Z228,Z228⟩,⟨(R u96 Z1217 96),(R (R (R Z5817 u48 48) u112 112) u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2189,Z6823,Z2189,Z2189⟩,⟨Z3098,(R Z7688 u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z5175 u48 48) u112 112),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z6062 u94 94),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u47 (R u15 Z2421 15) 47),Z7009,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3417⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R (R Z5383 u48 48) u112 112),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u65 Z1694 65),Z6316,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2750 117),(R Z7201 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4268 u102 102),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,(R (R (R Z5733 u48 48) u103 103) u112 112),Z1103,Z1103⟩,⟨(R (R Z2079 u102 102) u103 103),Z6622,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2946,(R Z7511 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4672 u48 48) u112 112),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5846 u48 48) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2241 u111 111),Z6886,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3158,(R Z7739 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z566 4),Z5206,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1469,Z6122,Z1469,Z1469⟩,⟨Z2635,Z7068,Z2635,Z2635⟩,Z3530⟩,⟨⟨(R u65 Z845 65),Z5411,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z6377,Z1765,Z1765⟩,⟨(R u117 Z2788 117),(R Z7255 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4398 u114 114),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,Z5766,Z1146,Z1146⟩,⟨(R u121 Z2128 121),(R Z6686 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2982 121),(R Z7545 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z5066 u48 48) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1328,Z5866,Z1328,Z1328⟩,⟨(R Z2289 u112 112),(R Z6922 u94 94),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R Z3261 u111 111),(R Z7790 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5293 u48 48) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u15 Z1567 15),Z6182,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2679,(R Z7117 u64 64),Z2679,Z2679⟩,Z3585⟩,⟨⟨(R u91 Z948 91),(R (R Z5559 u48 48) u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1828 4),Z6434,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2843 117),(R Z7356 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z5673 u48 48) u102 102) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),Z6510,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2908,(R Z7443 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z174 68),Z4579,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,Z5788,Z1182,Z1182⟩,⟨Z2176,Z6779,Z2176,Z2176⟩,⟨Z3072,(R Z7650 u94 94),Z3072,Z3072⟩⟩,⟨⟨Z436,(R (R (R Z5141 u48 48) u103 103) u112 112),Z436,Z436⟩,⟨(R u91 Z1389 91),Z6014,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u78 Z2384 78),Z6990,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3357⟩,⟨⟨(R u15 Z706 15),(R Z5362 u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1650 96),Z6266,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u53 Z2732 53),(R Z7172 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4182,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R Z5709 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,(R (R Z6568 u64 64) u94 94),Z1984,Z1984⟩,⟨(R u121 Z2934 121),(R Z7473 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4657 u48 48) u112 112),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1224,(R (R Z5821 u48 48) u112 112),Z1224,Z1224⟩,⟨(R u47 Z2207 47),(R Z6839 u94 94),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3102,(R Z7695 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u91 Z535 91),(R Z5181 u114 114),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6077,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7018,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3424⟩,⟨⟨(R u15 Z722 15),(R (R Z5398 u48 48) u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1712,Z6330,Z1712,Z1712⟩,⟨(R u53 Z2754 53),(R Z7214 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4286 u48 48) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1124 u94 94),(R (R (R Z5737 u48 48) u103 103) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z6634,Z2083,Z2083⟩,⟨(R u57 Z2950 57),Z7520,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4686 u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R (R Z5850 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,(R Z6900 u64 64),Z2258,Z2258⟩,⟨Z3183,(R (R Z7747 u64 64) u94 94),Z3183,Z3183⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5251 u48 48) u102 102) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1473,Z6138,Z1473,Z1473⟩,⟨Z2659,Z7074,Z2659,Z2659⟩,Z3540⟩,⟨⟨Z895,Z5417,Z895,Z895⟩,⟨Z1788,Z6394,Z1788,Z1788⟩,⟨(R u53 Z2808 53),Z7263,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4485 u48 48) u102 102) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1153,(R (R Z5771 u48 48) u112 112),Z1153,Z1153⟩,⟨Z2140,(R Z6700 u64 64),Z2140,Z2140⟩,⟨(R u57 Z3001 57),(R Z7560 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z377 68),Z5078,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1337 u94 94),Z5895,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2293 u112 112),Z6934,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3295,(R Z7807 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5297 u48 48) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6202,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2691,Z7126,Z2691,Z2691⟩,Z3591⟩,⟨⟨Z966,(R (R Z5568 u48 48) u112 112),Z966,Z966⟩,⟨(R u4 Z1836 4),Z6450,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2865,(R Z7387 u64 64),Z2865,Z2865⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4122,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z5689 u48 48) u102 102) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1929,(R Z6530 u64 64),Z1929,Z1929⟩,⟨(R u57 Z2914 57),(R Z7451 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4621 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1203 u32 32),(R (R (R Z5796 u48 48) u112 112) u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2181,Z6791,Z2181,Z2181⟩,⟨(R Z3078 u64 64),(R Z7659 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z464,(R (R Z5150 u48 48) u112 112),Z464,Z464⟩,⟨(R u91 Z1393 91),Z6030,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2413 47),(R Z6999 u94 94),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3376⟩,⟨⟨(R u15 Z710 15),(R Z5368 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z6286,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u117 Z2740 117),(R Z7187 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4220,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1082,(R (R Z5719 u103 103) u114 114),Z1082,Z1082⟩,⟨Z2030,Z6581,Z2030,Z2030⟩,⟨(R u121 Z2938 121),(R Z7478 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4662 u48 48) u112 112),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1235,(R (R (R Z5838 u48 48) u112 112) u114 114),Z1235,Z1235⟩,⟨Z2225,Z6852,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7706,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),Z5185,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1431 96),Z6094,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7026 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3488⟩,⟨⟨Z758,(R (R Z5402 u48 48) u112 112),Z758,Z758⟩,⟨Z1729,(R Z6348 u64 64),Z1729,Z1729⟩,⟨(R u53 Z2758 53),(R Z7237 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4291 u114 114),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1128 u94 94),(R Z5743 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),Z6654,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2954 57),(R Z7525 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4714,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,(R Z5854 u114 114),Z1300,Z1300⟩,⟨(R Z2268 u48 48),Z6905,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R Z3208 u94 94),(R Z7757 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5262 u103 103) u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1499,Z6150,Z1499,Z1499⟩,⟨Z2665,(R Z7081 u64 64),Z2665,Z2665⟩,Z3550⟩,⟨⟨(R Z914 u114 114),(R Z5532 u103 103),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1813 u103 103),Z6406,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2818 53),Z7298,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4500 u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1160,(R Z5775 u114 114),Z1160,Z1160⟩,⟨Z2151,Z6724,Z2151,Z2151⟩,⟨(R u121 Z3026 121),(R Z7577 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u1 Z389 1),Z5085,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1369 91),Z5966,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2320,Z6940,Z2320,Z2320⟩,⟨(R u96 Z3305 96),(R Z7822 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u78 Z685 78),Z5310,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6218,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2709,(R Z7135 u94 94),Z2709,Z2709⟩,Z3601⟩,⟨⟨(R u4 Z978 4),(R Z5573 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),Z6469,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2881 u64 64),Z7403,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1027 53),(R (R Z5693 u102 102) u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1937,(R Z6545 u94 94),Z1937,Z1937⟩,⟨(R u57 Z2922 57),Z7459,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4649 u48 48) u112 112) u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1210 96),(R (R Z5800 u48 48) u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2185,Z6800,Z2185,Z2185⟩,⟨Z3094,(R Z7677 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z476,(R (R Z5165 u48 48) u112 112),Z476,Z476⟩,⟨(R (R Z1415 u27 27) u32 32),Z6046,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z7004,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3385⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z5376 u114 114),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6302,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u117 Z2744 117),Z7193,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4243,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R Z5728 u103 103),Z1090,Z1090⟩,⟨(R Z2052 u48 48),Z6602,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2942 121),(R Z7500 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4667 u48 48) u112 112),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z5842 u48 48) u112 112) u114 114),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2237 u111 111),Z6872,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7734 u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z5197 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1439 96),Z6106,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2582,Z7042,Z2582,Z2582⟩,Z3498⟩,⟨⟨(R u1 Z814 1),(R Z5406 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z6362 u94 94),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u53 Z2762 53),(R Z7249 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4310,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1134,(R (R Z5754 u48 48) u112 112),Z1134,Z1134⟩,⟨(R u121 Z2121 121),(R Z6670 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2975 121),Z7533,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4727,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1310,(R Z5858 u114 114),Z1310,Z1310⟩,⟨Z2276,Z6911,Z2276,Z2276⟩,⟨Z3244,(R (R Z7768 u64 64) u94 94),Z3244,Z3244⟩⟩,⟨⟨(R u15 Z613 15),Z5275,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1518,(R Z6168 u64 64),Z1518,Z1518⟩,⟨Z2670,Z7093,Z2670,Z2670⟩,Z3568⟩,⟨⟨(R Z938 u27 27),(R Z5540 u103 103),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1818,Z6422,Z1818,Z1818⟩,⟨(R u53 Z2822 53),Z7341,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4525 u48 48) u103 103) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1165,Z5779,Z1165,Z1165⟩,⟨Z2161,Z6733,Z2161,Z2161⟩,⟨(R u121 Z3036 121),(R (R Z7596 u64 64) u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5104 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1375 91),Z5982,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2346,Z6957,Z2346,Z2346⟩,Z3319⟩,⟨⟨(R u78 Z693 78),(R Z5334 u114 114),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u91 Z1597 91),Z6234,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2715 u114 114),Z7146,(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3620⟩,⟨⟨(R u4 Z986 4),Z5585,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),Z6478,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2898,Z7421,Z2898,Z2898⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1002 68),(R (R (R Z5665 u48 48) u102 102) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,Z6502,Z1871,Z1871⟩,⟨Z2905,(R Z7434 u94 94),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4563 u48 48) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1179,Z5785,Z1179,Z1179⟩,⟨Z2173,(R Z6754 u94 94),Z2173,Z2173⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7642 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5131 u48 48) u102 102) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1386 91),Z6002,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2356,(R Z6972 u94 94),Z2356,Z2356⟩,Z3352⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5355 u102 102),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1641 96),(R Z6254 u94 94),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u53 Z2722 53),(R Z7162 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4168 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),(R Z5699 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1949,(R Z6562 u94 94),Z1949,Z1949⟩,⟨(R u121 Z2931 121),Z7466,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z244,(R (R Z4654 u48 48) u112 112),Z244,Z244⟩,⟨(R u96 Z1219 96),(R (R Z5818 u48 48) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u47 Z2194 47),(R Z6828 u64 64),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3099,(R Z7689 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z490,(R (R Z5176 u48 48) u112 112),Z490,Z490⟩,⟨(R u91 Z1423 91),Z6066,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2507,Z7010,Z2507,Z2507⟩,Z3418⟩,⟨⟨(R u15 Z719 15),(R (R Z5390 u48 48) u112 112),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1698 65),Z6318,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2751 117),(R Z7205 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4272 u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,(R (R (R Z5734 u48 48) u103 103) u112 112),Z1114,Z1114⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R Z6626 u64 64),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u57 Z2947 57),Z7513,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4674 u114 114),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5847 u48 48) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2242,Z6893,Z2242,Z2242⟩,⟨(R Z3179 u64 64),(R (R Z7740 u64 64) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z5207,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1470,Z6126,Z1470,Z1470⟩,⟨Z2646,Z7070,Z2646,Z2646⟩,Z3531⟩,⟨⟨Z864,Z5412,Z864,Z864⟩,⟨Z1773,Z6378,Z1773,Z1773⟩,⟨(R (R Z2805 u102 102) u114 114),(R (R Z7256 u64 64) u94 94),(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4400 u114 114),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1149,(R (R (R Z5768 u48 48) u112 112) u114 114),Z1149,Z1149⟩,⟨Z2131,(R Z6688 u64 64),Z2131,Z2131⟩,⟨(R Z2998 u114 114),Z7546,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u68 Z371 68),Z5072,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1334,Z5867,Z1334,Z1334⟩,⟨(R Z2290 u112 112),Z6923,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R Z3263 u111 111),(R Z7793 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z5294 u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1568,Z6186,Z1568,Z1568⟩,⟨Z2681,Z7119,Z2681,Z2681⟩,Z3586⟩,⟨⟨(R u91 Z954 91),Z5564,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1831 4),Z6442,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2845 117),(R (R Z7361 u64 64) u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z5680 u48 48) u102 102) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),Z6514,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2909,(R Z7444 u94 94),Z2909,Z2909⟩⟩,⟨⟨Z175,Z4586,Z175,Z175⟩,⟨Z1186,(R (R Z5789 u48 48) u112 112),Z1186,Z1186⟩,⟨Z2177,Z6781,Z2177,Z2177⟩,⟨(R Z3073 u64 64),(R (R Z7651 u64 64) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z440,(R Z5146 u103 103),Z440,Z440⟩,⟨(R u91 Z1390 91),Z6022,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u78 Z2393 78),(R Z6991 u64 64),(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3359⟩,⟨⟨(R u15 Z707 15),(R Z5365 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1651 96),Z6270,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u53 Z2736 53),Z7173,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4186,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5710 u48 48) u103 103) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z1986 47),Z6570,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2935 121),Z7474,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4658 u48 48) u112 112),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1226 96),(R (R Z5822 u48 48) u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2217,(R Z6842 u94 94),Z2217,Z2217⟩,⟨Z3103,(R (R Z7696 u64 64) u94 94),Z3103,Z3103⟩⟩,⟨⟨(R Z541 u79 79),(R Z5182 u114 114),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z6078,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7021 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3430⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R (R Z5399 u48 48) u112 112),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1718,Z6334,Z1718,Z1718⟩,⟨(R u53 Z2755 53),(R Z7217 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4287 u48 48) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1125,(R (R Z5738 u103 103) u114 114),Z1125,Z1125⟩,⟨(R u57 Z2086 57),Z6638,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2951 57),(R Z7521 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4688 u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1288,(R (R Z5851 u48 48) u112 112),Z1288,Z1288⟩,⟨(R Z2264 u48 48),Z6901,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3205,(R Z7748 u94 94),Z3205,Z3205⟩⟩,⟨⟨(R u68 Z586 68),(R Z5258 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1495 u94 94),Z6142,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2660,Z7076,Z2660,Z2660⟩,Z3546⟩,⟨⟨Z901,(R (R Z5521 u102 102) u103 103),Z901,Z901⟩,⟨Z1789,(R Z6398 u64 64),Z1789,Z1789⟩,⟨(R u53 Z2809 53),(R Z7264 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4486 u48 48) u102 102) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1155,(R (R Z5772 u48 48) u112 112),Z1155,Z1155⟩,⟨Z2145,(R Z6710 u64 64),Z2145,Z2145⟩,⟨(R u57 Z3002 57),(R Z7566 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z378 68),Z5080,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1338,Z5954,Z1338,Z1338⟩,⟨(R Z2294 u112 112),Z6935,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R u96 Z3297 96),(R Z7814 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u78 Z680 78),(R Z5300 u114 114),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1581 96),Z6206,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2692,(R Z7128 u94 94),Z2692,Z2692⟩,Z3593⟩,⟨⟨Z970,(R (R Z5569 u48 48) u112 112),Z970,Z970⟩,⟨(R u4 Z1837 4),(R Z6454 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2875,Z7398,Z2875,Z2875⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4126,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z5690 u48 48) u102 102) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1931,(R Z6532 u64 64),Z1931,Z1931⟩,⟨(R u57 Z2916 57),(R (R Z7452 u64 64) u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4622 u48 48) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1205,(R (R Z5797 u48 48) u112 112),Z1205,Z1205⟩,⟨Z2182,(R Z6792 u64 64),Z2182,Z2182⟩,⟨Z3086,(R Z7666 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R Z466 u14 14),Z5155,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1394,Z6034,Z1394,Z1394⟩,⟨(R u47 (R u15 Z2414 15) 47),(R (R Z7000 u64 64) u94 94),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3378⟩,⟨⟨(R u15 Z711 15),(R Z5370 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z6290 u64 64),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u117 Z2741 117),Z7190,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4230 u114 114),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1084,(R Z5720 u103 103),Z1084,Z1084⟩,⟨Z2033,Z6586,Z2033,Z2033⟩,⟨(R u121 Z2939 121),(R Z7482 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z277 u102 102),(R (R Z4664 u48 48) u112 112),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u57 Z1242 57),(R (R (R Z5839 u48 48) u112 112) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,(R Z6855 u64 64),Z2230,Z2230⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7711 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z5186,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1432 96),(R Z6098 u64 64),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2576,(R Z7030 u64 64),Z2576,Z2576⟩,Z3489⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5403 u114 114),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1734,Z6350,Z1734,Z1734⟩,⟨(R u53 Z2759 53),(R Z7238 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4292 u114 114),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1129,(R Z5745 u103 103),Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z6658,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2955 57),(R Z7527 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4718,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,(R Z5855 u114 114),Z1302,Z1302⟩,⟨Z2270,Z6906,Z2270,Z2270⟩,⟨(R Z3209 u94 94),(R (R Z7758 u64 64) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u68 Z592 68),(R Z5263 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1505,Z6154,Z1505,Z1505⟩,⟨Z2666,Z7086,Z2666,Z2666⟩,Z3553⟩,⟨⟨(R Z915 u114 114),(R Z5534 u103 103),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1814 u103 103),(R Z6410 u94 94),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2819 53),(R Z7306 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4510 u102 102),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1161,(R Z5776 u114 114),Z1161,Z1161⟩,⟨Z2154,Z6725,Z2154,Z2154⟩,⟨(R u121 Z3027 121),Z7586,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z392 1),Z5086,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1370 91),Z5970,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2342 u111 111),(R Z6945 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u96 Z3308 96),(R Z7839 u64 64),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u78 Z687 78),Z5312,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1588 96),Z6226,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2710,(R (R Z7136 u64 64) u94 94),Z2710,Z2710⟩,Z3602⟩,⟨⟨(R u4 Z980 4),(R Z5574 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),Z6470,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2883 u64 64),Z7405,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4161 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R (R Z5694 u102 102) u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1939,(R Z6546 u94 94),Z1939,Z1939⟩,⟨(R u57 Z2926 57),(R Z7460 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4650 u48 48) u112 112) u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1212,(R (R Z5801 u48 48) u112 112),Z1212,Z1212⟩,⟨Z2186,(R Z6805 u64 64),Z2186,Z2186⟩,⟨Z3095,(R Z7681 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z5172 u48 48) u112 112) u114 114),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1416 u27 27) u32 32),Z6050,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u47 Z2418 47),Z7005,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3412⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z5378,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u1 Z1663 1),Z6306,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2745 117),Z7194,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4246,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R Z5730 u103 103),Z1093,Z1093⟩,⟨(R Z2056 u48 48),Z6606,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2943 121),Z7501,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z304,(R (R Z4668 u48 48) u112 112),Z304,Z304⟩,⟨(R u121 Z1268 121),(R (R Z5843 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2238 u111 111),(R Z6873 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7735 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5201 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,Z6110,Z1447,Z1447⟩,⟨Z2585,(R Z7043 u94 94),Z2585,Z2585⟩,Z3500⟩,⟨⟨(R u1 Z819 1),(R Z5407 u114 114),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1762 u114 114),Z6366,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2763 53),(R Z7250 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4393 u48 48) u112 112),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1135,(R (R Z5761 u48 48) u112 112),Z1135,Z1135⟩,⟨(R u121 Z2123 121),(R Z6672 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2976 121),Z7537,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4730,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1311,(R Z5860 u114 114),Z1311,Z1311⟩,⟨Z2278,Z6915,Z2278,Z2278⟩,⟨(R Z3258 u111 111),Z7770,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5278 u48 48) u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1524 u14 14) u32 32),Z6170,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2671,(R Z7094 u64 64),Z2671,Z2671⟩,Z3581⟩,⟨⟨(R Z941 u27 27),(R (R Z5544 u48 48) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1822 4),Z6425,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2833 117),(R Z7342 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4526 u48 48) u103 103) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1172,Z5780,Z1172,Z1172⟩,⟨Z2162,(R Z6738 u94 94),Z2162,Z2162⟩,⟨(R u121 Z3037 121),Z7603,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5108 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1377 91),Z5986,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2347 u111 111),(R Z6958 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3321⟩,⟨⟨(R u78 Z696 78),Z5337,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1637 96),Z6236,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2716 u114 114),(R Z7151 u64 64),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3635⟩,⟨⟨(R u4 Z987 4),Z5586,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),Z6486,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2901,(R Z7422 u64 64),Z2901,Z2901⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26591 ok26591)
