import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s25897 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539315) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 5637619740) (lf 56628540203047) (lf 56628540203047)) (node (lf 123709085573321) (lf 981897974504865850) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040730801) (lf 1022408385884373028) (lf 16040730801) (lf 16040730801))) (node (node (lf 1646761) (lf 119855693643820) (lf 1646761) (lf 1646761)) (node (lf 1482805) (lf 123151745138732) (lf 1482805) (lf 1482805)) (node (lf 136903762043081) (lf 1026933971449708622) (lf 136903762043081) (lf 136903762043081)) (node (lf 2039929) (lf 1130525565414785092) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 927853682350473292) (lf 14161207443) (lf 14161207443)) (node (lf 1515697) (lf 1117004865827602478) (lf 1515697) (lf 1515697)) (node (lf 794719) (lf 9150593986731289870426) (lf 794719) (lf 794719)) (node (lf 3211535) (lf 6125057704176870785044) (lf 3211535) (lf 3211535))) (node (node (lf 4093911069) (lf 126452293746693) (lf 4093911069) (lf 4093911069)) (node (lf 1663051) (lf 8412697181293080428596) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1022424877082640398) (lf 1908841) (lf 1908841)) (lf 3547567))) (node (node (node (lf 1597575) (lf 3244417) (lf 1597575) (lf 1597575)) (node (lf 7046766629) (lf 1135019264605519900) (lf 7046766629) (lf 7046766629)) (node (lf 14430134419) (lf 1135026961187029050) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 1130504672680280102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 42334217805837) (lf 119855693643822) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 136347495383084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126021967331803290) (lf 9298167932724164952142) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1121531562716496056) (lf 5682263784414951669772) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10256777044238889312262) (lf 1135020364721520718) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1613893) (lf 1135024762163740718) (lf 1613893) (lf 1613893)) (node (lf 6510288929) (lf 9150621013826612281444) (lf 6510288929) (lf 6510288929)) (node (lf 3162395) (lf 7969822190140798730272) (lf 3162395) (lf 3162395))) (node (node (lf 1269911) (lf 5637505052) (lf 1269911) (lf 1269911)) (node (lf 5167996941) (lf 123151745237046) (lf 5167996941) (lf 5167996941)) (node (lf 16712016073) (lf 846758100450377748) (lf 16712016073) (lf 16712016073)) (lf 3457359))) (node (node (node (lf 1613957) (lf 9060171804) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 136347495596060) (lf 3959808043) (lf 3959808043)) (node (lf 52232641372183) (lf 9150512914241415659596) (lf 52232641372183) (lf 52232641372183)) (node (lf 9224480056518695862450) (lf 1022424879364341808) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731791) (lf 1026919680013271092) (lf 2214731791) (lf 2214731791)) (node (lf 94300641405253634983526424) (lf 981902372551442476) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8389402701) (lf 1135026961187029076) (lf 8389402701) (lf 8389402701)) (node (lf 139105000063164) (lf 8191075021639542636556) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10268893333) (lf 9060728916) (lf 10268893333) (lf 10268893333)) (node (lf 98531217785703672605851654) (lf 1035926877187260468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811043) (lf 1022401787203895308) (lf 811043) (lf 811043)) (node (lf 3260711) (lf 8191327247407931654200) (lf 3260711) (lf 3260711))) (node (node (lf 10625756950164750401552) (lf 125351036829724) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1062963875027697804) (lf 138546787287094) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941675) (lf 1130506870629826582) (lf 1941675) (lf 1941675)) (lf 3539291))) (node (node (node (lf 598057) (lf 126452897726492) (lf 598057) (lf 598057)) (node (lf 1450033) (lf 1035951066443415580) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 8486484170782192386124) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443547829) (lf 1130511271226540092) (lf 16443547829) (lf 16443547829))) (node (node (lf 11879587985) (lf 138547525812278) (lf 11879587985) (lf 11879587985)) (node (lf 1548349) (lf 136347898544172) (lf 1548349) (lf 1548349)) (node (lf 69825364451407) (lf 8412697199984778100822) (lf 69825364451407) (lf 69825364451407)) (node (lf 3482023) (lf 6493974567954688507918) (lf 3482023) (lf 3482023))) (node (node (lf 119857170497674) (lf 1026943869403299936) (lf 119857170497674) (lf 119857170497674)) (node (lf 5973286981) (lf 8043708256622689763380) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229092) (lf 1044959917515800588) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408183)) (node (node (lf 55528357404707) (lf 1135006070465789980) (lf 55528357404707) (lf 55528357404707)) (node (lf 122609439695047) (lf 125352782102582) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941733) (lf 1130493677161185312) (lf 1941733) (lf 1941733)) (lf 3211625)))) (node (node (node (node (lf 155659) (lf 3473785) (lf 155659) (lf 155659)) (node (lf 92370185240710) (lf 125351036928028) (lf 92370185240710) (lf 92370185240710)) (node (lf 14027432137) (lf 123151745450042) (lf 14027432137) (lf 14027432137)) (node (lf 130857723298000) (lf 1022420480512458788) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1812045835) (lf 126452763508780) (lf 1812045835) (lf 1812045835)) (node (lf 33538661720085) (lf 98961684070444) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867454570696) (lf 113258154065998) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121032761) (lf 1022439174492110918) (lf 8121032761) (lf 8121032761))) (node (node (lf 83418980732527781374738436) (lf 1026932874152804428) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685090977) (lf 1117005965339246638) (lf 12685090977) (lf 12685090977)) (node (lf 53332690018337) (lf 1026940570264436826) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326223) (lf 8560036929110215540756) (lf 3326223) (lf 3326223))) (node (node (lf 4093878285) (lf 1135043454465704056) (lf 4093878285) (lf 4093878285)) (node (lf 6107553867) (lf 8412724202890844700724) (lf 6107553867) (lf 6107553867)) (node (lf 13282128667113555558440) (lf 1022431474152505358) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227973))) (node (node (node (lf 1335443) (lf 8925921287) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 981897974504865820) (lf 11342766245) (lf 11342766245)) (node (lf 46734814781461) (lf 1135030259721961530) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 1022424878693253158) (lf 2007251) (lf 2007251))) (node (node (lf 79174300680324) (lf 126450682675205) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002857885867424645268) (lf 981896874993221676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510305357) (lf 9298276019115222040654) (lf 6510305357) (lf 6510305357)) (node (lf 1040507) (lf 6936642381429482881036) (lf 1040507) (lf 1040507))) (node (node (lf 963853893275631750) (lf 119855827861588) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97926681079912863791333380) (lf 119855223881774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025113761) (lf 1135032458879664228) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211553) (lf 8191291205416773091360) (lf 3211553) (lf 3211553))) (node (node (lf 1237135) (lf 136347495268380) (lf 1237135) (lf 1237135)) (node (lf 5436448781) (lf 112155823800374) (lf 5436448781) (lf 5436448781)) (node (lf 1007725) (lf 1130511268542185492) (lf 1007725) (lf 1007725)) (lf 3342673))) (node (node (node (lf 581639) (lf 113258757996572) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 1008923970718318620) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441748119) (lf 1008918473160163404) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131061) (lf 846777891659677752) (lf 8121131061) (lf 8121131061))) (node (node (lf 3288473613) (lf 98964502642693) (lf 3288473613) (lf 3288473613)) (node (lf 12416622745) (lf 1117012562409111596) (lf 12416622745) (lf 12416622745)) (node (lf 5704884253) (lf 1117015860944044116) (lf 5704884253) (lf 5704884253)) (node (lf 8523849825) (lf 6936723446222775697420) (lf 8523849825) (lf 8523849825))) (node (node (lf 10805780629) (lf 1135024762768031830) (lf 10805780629) (lf 10805780629)) (node (lf 127008023109831) (lf 1026919677798334516) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859747) (lf 1130494775330652172) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 8191327260602071187536) (lf 3457325) (lf 3457325))) (node (node (lf 15100813457) (lf 8456093724) (lf 15100813457) (lf 15100813457)) (node (lf 44535523139599) (lf 1035945568885194806) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958059) (lf 1130517865746268182) (lf 1958059) (lf 1958059)) (lf 3375461))) (node (node (node (lf 1253511) (lf 138547391594524) (lf 1253511) (lf 1253511)) (node (lf 1369121227708629008) (lf 1117018059967332380) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 53332287348821) (lf 9150593979034708475980) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 936852083230507068) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 113258623778874) (lf 1543675923) (lf 1543675923)) (node (lf 33539064438813) (lf 1008905279020367918) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025195727) (lf 8412724221582542372950) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178761) (lf 5903633724897170210836) (lf 3178761) (lf 3178761))) (node (node (lf 2214830107) (lf 1135030260460388448) (lf 2214830107) (lf 2214830107)) (node (lf 7047159881) (lf 981883680853753908) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 1130485979371716622) (lf 1892455) (lf 1892455)) (lf 3178809)) (node (node (lf 88255274414891845003001860) (lf 113254932594716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8191291231262545068174) (lf 1135043453861691446) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906676941) (lf 1022418281220735008) (lf 15906676941) (lf 15906676941)) (lf 3342697)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 8456192028) (lf 126455045701766) (lf 126455045701766)) (node (lf 15101206673) (lf 138546787287098) (lf 15101206673) (lf 15101206673)) (node (lf 130857454665904) (lf 1130512369127571492) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 9597722763) (lf 98964972404782) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740197) (lf 98964502642732) (lf 101716973740197) (lf 101716973740197)) (node (lf 9150593986187843141784) (lf 9298122896727891165262) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905775456473) (lf 1130525566220091472) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 83572884127876) (lf 1135019265209892940) (lf 83572884127876) (lf 83572884127876)) (node (lf 4765294659) (lf 119852807913518) (lf 4765294659) (lf 4765294659)) (node (lf 6510288977) (lf 1135026961321525338) (lf 6510288977) (lf 6510288977)) (node (lf 3293461) (lf 6936696432321592819738) (lf 3293461) (lf 3293461))) (node (node (lf 14966595739) (lf 138547391611004) (lf 14966595739) (lf 14966595739)) (node (lf 14698520779) (lf 1008905281033994292) (lf 14698520779) (lf 14698520779)) (node (lf 136904835916005) (lf 1044959917650018318) (lf 136904835916005) (lf 136904835916005)) (lf 3162439))) (node (node (node (lf 1089541) (lf 8925855772) (lf 1089541) (lf 1089541)) (node (lf 11879653541) (lf 1117005965339246620) (lf 11879653541) (lf 11879653541)) (node (lf 5704818709) (lf 1117019159478976570) (lf 5704818709) (lf 5704818709)) (node (lf 2023635) (lf 1022435873809694758) (lf 2023635) (lf 2023635))) (node (node (lf 1171471) (lf 9060728878) (lf 1171471) (lf 1171471)) (node (lf 11437512781245968695334) (lf 981897974504865836) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8389353557) (lf 1026938369496236116) (lf 8389353557) (lf 8389353557)) (node (lf 2056411) (lf 5903651734897633214476) (lf 2056411) (lf 2056411))) (node (node (lf 3825410071) (lf 126450682986501) (lf 3825410071) (lf 3825410071)) (node (lf 1026930679425286276) (lf 1117018059967332398) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709958062240) (lf 138001326563388) (lf 123709958062240) (lf 123709958062240)) (node (lf 3326241) (lf 7305658340891777351716) (lf 3326241) (lf 3326241))) (node (node (lf 999887088542466190) (lf 3624255516) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 112713566560397) (lf 1135019264605519926) (lf 112713566560397) (lf 112713566560397)) (node (lf 909355) (lf 1130525562193559572) (lf 909355) (lf 909355)) (lf 3178841))) (node (node (node (lf 1630343) (lf 117656804573212) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 117656200593436) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311441649815) (lf 1135019264605585484) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564565) (lf 1022425979412856888) (lf 7852564565) (lf 7852564565))) (node (node (lf 5436219409) (lf 113258757996598) (lf 5436219409) (lf 5436219409)) (node (lf 16711622825) (lf 1135030259721961516) (lf 16711622825) (lf 16711622825)) (node (lf 53332690034775) (lf 1135032458745249876) (lf 53332690034775) (lf 53332690034775)) (node (lf 211114689265784) (lf 7674692288364302270476) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 14563942553) (lf 1026940570734198874) (lf 14563942553) (lf 14563942553)) (node (lf 8486466157489772093574) (lf 7896125296833490157620) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076773038304280612) (lf 846753702403866636) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457327)) (node (node (lf 2617548835) (lf 927840484519739420) (lf 2617548835) (lf 2617548835)) (node (lf 43435743043599) (lf 1135026961187029046) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023323630321834) (lf 1044959918186889238) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539301))) (node (node (node (lf 1253509) (lf 8925855788) (lf 1253509) (lf 1253509)) (node (lf 3691421747) (lf 1135033558256893980) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 1026932873683042380) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800631) (lf 1130522266342981692) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 125353251864634) (lf 1812127763) (lf 1812127763)) (node (lf 68723570810925) (lf 119852807667758) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321423) (lf 8486529212276024311894) (lf 15101321423) (lf 15101321423)) (node (lf 3293449) (lf 7674539170375017906196) (lf 3293449) (lf 3293449))) (node (node (lf 33537051025421) (lf 1035953267681312868) (lf 33537051025421) (lf 33537051025421)) (node (lf 14564270279) (lf 1135006070466052148) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 1130494775464869902) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309881)) (node (node (lf 810740302977712260) (lf 123151745204252) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8781650092016033906830) (lf 112155823800378) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 1130506871300915232) (lf 7449927727) (lf 7449927727)) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 3825541159) (lf 1008918473160097820) (lf 3825541159) (lf 3825541159)) (node (lf 6107603027) (lf 1008926169741606970) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 1130525563267301412) (lf 974899) (lf 974899))) (node (node (lf 10403045515) (lf 112159112134702) (lf 10403045515) (lf 10403045515)) (node (lf 103916265447573) (lf 8456159276) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107586587) (lf 9150566958536455831630) (lf 6107586587) (lf 6107586587)) (node (lf 1121531563521933528) (lf 1044953867785887832) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1237015) (lf 963883579015348302) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 138546787287086) (lf 14161584323) (lf 14161584323)) (node (lf 6510223393) (lf 9298194964217533874272) (lf 6510223393) (lf 6510223393)) (node (lf 3227927) (lf 6125057710773940551712) (lf 3227927) (lf 3227927))) (node (node (lf 1319055) (lf 3624239132) (lf 1319055) (lf 1319055)) (node (lf 14698504331) (lf 1035926878798266420) (lf 14698504331) (lf 14698504331)) (node (lf 136904835915945) (lf 1022407285298987028) (lf 136904835915945) (lf 136904835915945)) (lf 3293511))) (node (node (node (lf 565253) (lf 98965106622492) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 119852807913500) (lf 15637815465) (lf 15637815465)) (node (lf 52232775720983) (lf 136347898544186) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056371) (lf 1022418282294476848) (lf 2056371) (lf 2056371))) (node (node (lf 13892706443) (lf 918833288956182580) (lf 13892706443) (lf 13892706443)) (node (lf 31339772813337) (lf 125351037141036) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389353501) (lf 1008926169741606996) (lf 8389353501) (lf 8389353501)) (node (lf 139104664527037) (lf 6789122472035066576908) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5972893717) (lf 138547525812308) (lf 5972893717) (lf 5972893717)) (node (lf 47834058006599) (lf 136347898544174) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859683) (lf 1130481581190922252) (lf 1859683) (lf 1859683)) (node (lf 3326245) (lf 8191201135623248773156) (lf 3326245) (lf 3326245))) (node (node (lf 10625756950164750401552) (lf 5637521436) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 130305886822541) (lf 117653516222518) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958125) (lf 1130494776001740822) (lf 1958125) (lf 1958125)) (lf 3342681))) (node (node (node (lf 335889) (lf 125353251864604) (lf 335889) (lf 335889)) (node (lf 11142328842871013457958) (lf 1117012562409111580) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 135804116066455) (lf 9150548943038434689100) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114405) (lf 1022435875017654328) (lf 16712114405) (lf 16712114405))) (node (node (lf 14026940559) (lf 125353386082358) (lf 14026940559) (lf 14026940559)) (node (lf 11585104750433446281242) (lf 125352782102572) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 69825498701911) (lf 1135043453861691476) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227907) (lf 8191291194421656813580) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 1135026961791287386) (lf 50031738724379) (lf 50031738724379)) (node (lf 5436416071) (lf 9150503893848021368884) (lf 5436416071) (lf 5436416071)) (node (lf 134705812644005) (lf 1022431474018287628) (lf 134705812644005) (lf 134705812644005)) (lf 3375413)) (node (node (lf 11476983971) (lf 1008905279020367900) (lf 11476983971) (lf 11476983971)) (node (lf 122609573945543) (lf 123153758814262) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315693613) (lf 1022424877887946778) (lf 7315693613) (lf 7315693613)) (lf 3457383))) (node (node (node (lf 1384593) (lf 8925954092) (lf 1384593) (lf 1384593)) (node (lf 3959840787) (lf 138546921832476) (lf 3959840787) (lf 3959840787)) (node (lf 103972048137830297449857048) (lf 1135019264740130892) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712130791) (lf 1022425980218163268) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 8456192005) (lf 12013707411) (lf 12013707411)) (node (lf 16912982196) (lf 138546787074094) (lf 16912982196) (lf 16912982196)) (node (lf 14967038159) (lf 1117010363788755030) (lf 14967038159) (lf 14967038159)) (node (lf 3244301) (lf 6936696429023057936404) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477269) (lf 125353386295396) (lf 33537319477269) (lf 33537319477269)) (node (lf 15638012101) (lf 9150548929844295155764) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394310) (lf 1130504671069667342) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473723)) (node (node (lf 1026919682362613892) (lf 138546787041308) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 101553310987325458780586000) (lf 1035940071326974010) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958119) (lf 1022431475360464928) (lf 1958119) (lf 1958119)) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 117653516009500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448521) (lf 1135020364117164090) (lf 14027448521) (lf 14027448521)) (node (lf 15906709713) (lf 747687706351681572) (lf 15906709713) (lf 15906709713))) (node (node (lf 7379454317793767374980) (lf 123154228576300) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538930286629) (lf 138546786975788) (lf 33538930286629) (lf 33538930286629)) (node (lf 136903762043033) (lf 1035941170838667342) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131113) (lf 1044959921273897028) (lf 8121131113) (lf 8121131113))) (node (node (lf 1220629) (lf 112159112200268) (lf 1220629) (lf 1220629)) (node (lf 1515681) (lf 1135019264605519918) (lf 1515681) (lf 1515681)) (node (lf 6510338081) (lf 9298167939321234718810) (lf 6510338081) (lf 6510338081)) (node (lf 3244303) (lf 7674584206371291693076) (lf 3244303) (lf 3244303))) (node (node (lf 33537050976269) (lf 126452763705446) (lf 33537050976269) (lf 33537050976269)) (node (lf 5302231115) (lf 9150566944242804670516) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755045) (lf 1130511268139532302) (lf 66527500755045) (lf 66527500755045)) (lf 3359043))) (node (node (node (lf 1204363) (lf 3277185) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 112158642372636) (lf 3825606697) (lf 3825606697)) (node (lf 14698569923) (lf 119855223881786) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 846767996055027750) (lf 2023669) (lf 2023669))) (node (node (lf 80999653353768227677749252) (lf 123154362794030) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002857885867424759956) (lf 138546787074092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126020317460381850) (lf 1008919574685155406) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1121530463204868280) (lf 5903624713299868942348) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 118207768879251) (lf 1135020364855738446) (lf 118207768879251) (lf 118207768879251)) (node (lf 55531042054213) (lf 1008926169741606958) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510223393) (lf 9298194966416557129828) (lf 6510223393) (lf 6510223393)) (node (lf 3244315) (lf 7674692299359418548256) (lf 3244315) (lf 3244315))) (node (node (lf 1269903) (lf 119852807585820) (lf 1269903) (lf 1269903)) (node (lf 5436448837) (lf 138546787074102) (lf 5436448837) (lf 5436448837)) (node (lf 16712016041) (lf 1022420479438716948) (lf 16712016041) (lf 16712016041)) (lf 3178833))) (node (node (node (lf 122887) (lf 112159112134684) (lf 122887) (lf 122887)) (node (lf 11476942986) (lf 138546787287068) (lf 11476942986) (lf 11476942986)) (node (lf 103367511432038939215151174) (lf 9298086866831360507980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 1130511270421233712) (lf 2007157) (lf 2007157))) (node (node (lf 3288473615) (lf 1035926879268028468) (lf 3288473615) (lf 3288473615)) (node (lf 11511308765289750265880) (lf 1117010363385823276) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510190621) (lf 119855223881812) (lf 6510190621) (lf 6510190621)) (node (lf 8523735135) (lf 6125057699778824273932) (lf 8523735135) (lf 8523735135))) (node (node (lf 10805780631) (lf 981902375571374166) (lf 10805780631) (lf 10805780631)) (node (lf 98531217821732469624815622) (lf 1135006070465806388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876195) (lf 1022405085738827788) (lf 1876195) (lf 1876195)) (node (lf 3309863) (lf 8560289150480558047288) (lf 3309863) (lf 3309863))) (node (node (lf 1319065) (lf 126450682675228) (lf 1319065) (lf 1319065)) (node (lf 1062962225558880396) (lf 8456405046) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958115) (lf 1022424877619511318) (lf 1958115) (lf 1958115)) (lf 3318163))) (node (node (node (lf 79791760605869320014184452) (lf 136347495137285) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189365801) (lf 1117015860944044060) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798002144061472918) (lf 9298140910026889052236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 891816086956720188) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 8926511158) (lf 14027071633) (lf 14027071633)) (node (lf 33539064504365) (lf 138546921832492) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418639) (lf 9150566962934502342742) (lf 69825364418639) (lf 69825364418639)) (node (lf 3514795) (lf 7969714093854136991758) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 1035951066443415557) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047028805) (lf 8412643138097551884340) (lf 7047028805) (lf 7047028805)) (node (lf 8707908163813707907236) (lf 1022398488803180558) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3424567)) (node (node (lf 55528894341157) (lf 98964502642716) (lf 55528894341157) (lf 55528894341157)) (node (lf 131406606491847) (lf 1117019159478976566) (lf 131406606491847) (lf 131406606491847)) (node (lf 2072813) (lf 1022408385615937568) (lf 2072813) (lf 2072813)) (lf 3228009)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 1035920284480454790) (lf 126450682773532) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15101206733) (lf 125351037141050) (lf 15101206733) (lf 15101206733)) (node (lf 130857723297968) (lf 1130506871569350692) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1812062219) (lf 138547391594540) (lf 1812062219) (lf 1812062219)) (node (lf 93091568025198314593337380) (lf 1008905279020367916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008925627905540248) (lf 8043744299713359953998) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8120901689) (lf 1130525565549002822) (lf 8120901689) (lf 8120901689))) (node (node (lf 83418980840614172431630340) (lf 1035940071326973957) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685025441) (lf 1135020364117164078) (lf 12685025441) (lf 12685025441)) (node (lf 6510338129) (lf 9298194960918998990938) (lf 6510338129) (lf 6510338129)) (node (lf 3178773) (lf 6936804515414115024916) (lf 3178773) (lf 3178773))) (node (node (lf 10805797015) (lf 1135043454599921784) (lf 10805797015) (lf 10805797015)) (node (lf 6107521091) (lf 8486511179185817124916) (lf 6107521091) (lf 6107521091)) (node (lf 108807751456828358694338600) (lf 1022435872199081998) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260741))) (node (node (node (lf 1597587) (lf 138547525812229) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 1008919572671741980) (lf 11879653543) (lf 11879653543)) (node (lf 5973385285) (lf 123153758814266) (lf 5973385285) (lf 5973385285)) (node (lf 2007219) (lf 1022425978204897318) (lf 2007219) (lf 2007219))) (node (node (lf 918813498284261508) (lf 138547391594542) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339772796951) (lf 1135019264605519916) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389402715) (lf 1135020364251758670) (lf 8389402715) (lf 8389402715)) (node (lf 1007707) (lf 7231790286609372577804) (lf 1007707) (lf 1007707))) (node (node (lf 1253401) (lf 123154362794068) (lf 1253401) (lf 1253401)) (node (lf 97926681115941660810297348) (lf 1117015860944044078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709622460577) (lf 1117019159881777254) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244321) (lf 8191327234213792120864) (lf 3244321) (lf 3244321))) (node (node (lf 14966513807) (lf 138546786959388) (lf 14966513807) (lf 14966513807)) (node (lf 5167947789) (lf 963882476215304246) (lf 5167947789) (lf 5167947789)) (node (lf 892971) (lf 1130512368053829652) (lf 892971) (lf 892971)) (lf 3424599))) (node (node (node (lf 1171591) (lf 8926167068) (lf 1171591) (lf 1171591)) (node (lf 33538124849165) (lf 1026938369496236060) (lf 33538124849165) (lf 33538124849165)) (node (lf 122610110881991) (lf 1026932871938080844) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566565) (lf 1022420481854636088) (lf 8389566565) (lf 8389566565))) (node (node (lf 5435957261) (lf 98964973010996) (lf 5435957261) (lf 5435957261)) (node (lf 16711622837) (lf 1135026961187029036) (lf 16711622837) (lf 16711622837)) (node (lf 8389304349) (lf 1135030259721961556) (lf 8389304349) (lf 8389304349)) (node (lf 8523817057) (lf 6936804511016068513804) (lf 8523817057) (lf 8523817057))) (node (node (lf 12416393365) (lf 1135024762902249558) (lf 12416393365) (lf 12416393365)) (node (lf 7896134315035445444742) (lf 1135006070465839156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 1022413881831981068) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 8560289168072744091736) (lf 3522861) (lf 3522861))) (node (node (lf 1843361) (lf 98959670804508) (lf 1843361) (lf 1843361)) (node (lf 52232238784583) (lf 1135024762163740726) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859787) (lf 1022435872735952918) (lf 1859787) (lf 1859787)) (lf 3391845))) (node (node (node (lf 1384583) (lf 138547525812252) (lf 1384583) (lf 1384583)) (node (lf 1450153) (lf 1135032458745249820) (lf 1450153) (lf 1450153)) (node (lf 66526426882133) (lf 9298167931624653324364) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 1130517868296405052) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 8926167098) (lf 1812111379) (lf 1812111379)) (node (lf 68723570860077) (lf 1135006070465789998) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321435) (lf 8486511197877514797142) (lf 15101321435) (lf 15101321435)) (node (lf 3211529) (lf 6789077440436839301140) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 123154228822112) (lf 15944730714125) (lf 15944730714125)) (node (lf 99135754527527676485877828) (lf 1008905279020630068) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 57731273252903) (lf 1130491476929937422) (lf 57731273252903) (lf 57731273252903)) (lf 3211577)) (node (node (lf 99517145063587) (lf 5637586972) (lf 99517145063587) (lf 99517145063587)) (node (lf 8781587041621250719886) (lf 136347898544182) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484301) (lf 1130504672277626912) (lf 16980484301) (lf 16980484301)) (lf 3359083)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 112155823800348) (lf 1384489) (lf 1384489)) (node (lf 8265082710607389065360) (lf 8456405050) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 129757943038128) (lf 1130517866685792292) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 10403029131) (lf 8925921326) (lf 10403029131) (lf 10403029131)) (node (lf 101716973740181) (lf 123151745204268) (lf 101716973740181) (lf 101716973740181)) (node (lf 1117015867454455960) (lf 963883578411368526) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641238745) (lf 1044959922079203408) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 810731505810817156) (lf 1135019265344110668) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97322144410151951708749891) (lf 123151745450030) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 794713) (lf 9150612004428334268512) (lf 794713) (lf 794713)) (node (lf 3326229) (lf 7674566195271317061658) (lf 3326229) (lf 3326229))) (node (node (lf 10805764239) (lf 138547525828732) (lf 10805764239) (lf 10805764239)) (node (lf 13758980235) (lf 9298185932829023305780) (lf 13758980235) (lf 13758980235)) (node (lf 16712016103) (lf 1022401787740766228) (lf 16712016103) (lf 16712016103)) (lf 3211591))) (node (node (node (lf 106501) (lf 9060073500) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 1135020364117164060) (lf 12416524453) (lf 12416524453)) (node (lf 1761367) (lf 1135033558256894010) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 1022439172344627238) (lf 2023603) (lf 2023603))) (node (node (lf 9961448974183116652550) (lf 98964972421172) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11437512781245968695318) (lf 1135020364117164076) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6107602973) (lf 1117010363385823316) (lf 6107602973) (lf 6107602973)) (node (lf 2072701) (lf 6936669403027247153164) (lf 2072701) (lf 2072701))) (node (node (lf 5972893719) (lf 126452763508820) (lf 5972893719) (lf 5972893719)) (node (lf 1026932878649892996) (lf 125352782102574) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709957996704) (lf 124807724097604) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178789) (lf 7231916400593078714404) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 3892690972) (lf 1318945) (lf 1318945)) (node (lf 130306155323589) (lf 112158642372662) (lf 130306155323589) (lf 130306155323589)) (node (lf 811051) (lf 1044959918052671508) (lf 811051) (lf 811051)) (lf 3227993))) (node (node (node (lf 204807) (lf 119855693643804) (lf 204807) (lf 204807)) (node (lf 26941189349391) (lf 1008926169741606940) (lf 26941189349391) (lf 26941189349391)) (node (lf 135804250415255) (lf 112158642438220) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852564533) (lf 1130512370469748792) (lf 7852564533) (lf 7852564533))) (node (node (lf 9731956877) (lf 8926167094) (lf 9731956877) (lf 9731956877)) (node (lf 16711622809) (lf 123153758814252) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034767) (lf 125352782102612) (lf 53332690034767) (lf 53332690034767)) (node (lf 211114555015264) (lf 7969840193544191967244) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 14564139161) (lf 1026940570868416602) (lf 14564139161) (lf 14564139161)) (node (lf 8486466157489704943750) (lf 8043699249423435006004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598382910851810972958756) (lf 1022420478901846028) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3522863)) (node (node (lf 11208532131) (lf 98961684070428) (lf 11208532131) (lf 11208532131)) (node (lf 52232104501263) (lf 1026943867054456886) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941613) (lf 1022405086678351898) (lf 1941613) (lf 1941613)) (lf 3359079))) (node (node (node (lf 1384581) (lf 98964972404780) (lf 1384581) (lf 1384581)) (node (lf 3959857203) (lf 126452293746716) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865689) (lf 9298194953222417596492) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798679) (lf 999902478013808700) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570224147) (lf 126452763508794) (lf 5570224147) (lf 5570224147)) (node (lf 68723570810909) (lf 125351036895278) (lf 68723570810909) (lf 68723570810909)) (node (lf 122610245099727) (lf 9298185951520720978006) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326217) (lf 8191048004439824875540) (lf 3326217) (lf 3326217))) (node (node (lf 1946378253) (lf 1135032459349426276) (lf 1946378253) (lf 1946378253)) (node (lf 15638012103) (lf 98964502904884) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777095) (lf 1022413881966198798) (lf 131407277777095) (lf 131407277777095)) (lf 3359035)) (node (node (lf 1026913085091496068) (lf 125351036895260) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1712209) (lf 963882476215304250) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 1022424878290599968) (lf 8523735119) (lf 8523735119)) (lf 3539307)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 1026932871938015260) (lf 7046766631) (lf 7046766631)) (node (lf 6107619411) (lf 1026940568519524410) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 1022413883576811558) (lf 811091) (lf 811091))) (node (node (lf 11476787339) (lf 113258757996590) (lf 11476787339) (lf 11476787339)) (node (lf 101716973625493) (lf 113254932627500) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825607806998102042) (lf 9298140911126400680014) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1121531563521933496) (lf 1044959922616074328) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10256632912558071889926) (lf 981897977390645326) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13624729795) (lf 8456405038) (lf 13624729795) (lf 13624729795)) (node (lf 794657) (lf 1035951068054077536) (lf 794657) (lf 794657)) (node (lf 3277079) (lf 7969741125347505913888) (lf 3277079) (lf 3277079))) (node (node (lf 14966595727) (lf 3892674588) (lf 14966595727) (lf 14966595727)) (node (lf 1679437) (lf 9298276004821570879540) (lf 1679437) (lf 1679437)) (node (lf 16712016101) (lf 1022408384810631188) (lf 16712016101) (lf 16712016101)) (lf 3342663))) (node (node (node (lf 1155205) (lf 8925921308) (lf 1155205) (lf 1155205)) (node (lf 15637881001) (lf 123151745450012) (lf 15637881001) (lf 15637881001)) (node (lf 48934106488855) (lf 138546921832506) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 1130504673351368752) (lf 1859795) (lf 1859795))) (node (node (lf 927820697673220230) (lf 927840488210939956) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 66524279136309) (lf 136347495596076) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510256205) (lf 1026940568519524436) (lf 6510256205) (lf 6510256205)) (node (lf 139105000128748) (lf 6936696424625011425292) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 3825475609) (lf 8456404997) (lf 3825475609) (lf 3825475609)) (node (lf 56630687899719) (lf 138546921832494) (lf 56630687899719) (lf 56630687899719)) (node (lf 827491) (lf 666609717308719116) (lf 827491) (lf 827491)) (node (lf 3162407) (lf 6936804525309719674918) (lf 3162407) (lf 3162407))) (node (node (lf 1297089471455658008) (lf 117653515911196) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1062963875027697860) (lf 119852807913526) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941731) (lf 1130500273559961622) (lf 1941731) (lf 1941731)) (lf 3391835))) (node (node (node (lf 598033) (lf 125353386082332) (lf 598033) (lf 598033)) (node (lf 11142328842871013457934) (lf 1135026961187029020) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 9076798002144061571270) (lf 9298122895628379537484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114357) (lf 1130525564609478712) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805715085) (lf 126450682740741) (lf 10805715085) (lf 10805715085)) (node (lf 11585104750433446215706) (lf 1135033558256893996) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 69825498701903) (lf 136347898544212) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260675) (lf 8191327223218675843084) (lf 3260675) (lf 3260675))) (node (node (lf 10404368996933625331722) (lf 1135026961925505114) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 5973286983) (lf 9298077846437966217268) (lf 5973286983) (lf 5973286983)) (node (lf 128108474179749) (lf 1022435872064864268) (lf 128108474179749) (lf 128108474179749)) (lf 3424565)) (node (node (lf 12013854883) (lf 1026919677798285340) (lf 12013854883) (lf 12013854883)) (node (lf 131405666967751) (lf 1035953265466703926) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501005) (lf 1130525562596212762) (lf 8389501005) (lf 8389501005)) (lf 3506535))) (node (node (node (lf 1646737) (lf 9060171820) (lf 1646737) (lf 1646737)) (node (lf 12148170915) (lf 5637521452) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509769) (lf 963883575726997582) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130775) (lf 1022431477776384068) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 8926511162) (lf 14161191059) (lf 14161191059)) (node (lf 1548473) (lf 8456192046) (lf 1548473) (lf 1548473)) (node (lf 1008928926708973774) (lf 1135024762298269782) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260685) (lf 7674566191972782178324) (lf 3260685) (lf 3260685))) (node (node (lf 2214830101) (lf 1135033558256893957) (lf 2214830101) (lf 2214830101)) (node (lf 14564335817) (lf 9298122882434240004148) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394278) (lf 846754801915494414) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506491)) (node (node (lf 1368103) (lf 8456159260) (lf 1368103) (lf 1368103)) (node (lf 12396644407632502259728) (lf 1135019264605519930) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958095) (lf 1022435873407041568) (lf 1958095) (lf 1958095)) (lf 3391859))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 88859811084653856798556166) (lf 119852807700508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101206735) (lf 117653516222522) (lf 15101206735) (lf 15101206735)) (node (lf 15906513073) (lf 1022418281489170468) (lf 15906513073) (lf 15906513073))) (node (node (lf 1138699) (lf 123151745122311) (lf 1138699) (lf 1138699)) (node (lf 33538930286613) (lf 8456093740) (lf 33538930286613) (lf 33538930286613)) (node (lf 136904298930377) (lf 1117005965339295822) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131065) (lf 1022431477910601798) (lf 8121131065) (lf 8121131065))) (node (node (lf 46732801187861) (lf 112159246417996) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450145) (lf 112158642372654) (lf 1450145) (lf 1450145)) (node (lf 53332690018385) (lf 1008926171754922074) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260687) (lf 7969732111551181389844) (lf 3260687) (lf 3260687))) (node (node (lf 1946329101) (lf 126452293746695) (lf 1946329101) (lf 1946329101)) (node (lf 6107537483) (lf 9298140896832749518900) (lf 6107537483) (lf 6107537483)) (node (lf 57731273498697) (lf 1022425976594284558) (lf 57731273498697) (lf 57731273498697)) (lf 3178821))) (node (node (node (lf 1335435) (lf 3309953) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 113255335444508) (lf 7046832169) (lf 7046832169)) (node (lf 14698569875) (lf 1035951066443415610) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 1022420480646676518) (lf 2056437) (lf 2056437))) (node (node (lf 81000833945388945089052676) (lf 125353251864622) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002839869819446395028) (lf 8456192044) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956382669815962) (lf 8486529207877977800782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 6493920523659648335884) (lf 2056315) (lf 2056315))) (node (node (lf 14429659287) (lf 113258758389838) (lf 14429659287) (lf 14429659287)) (node (lf 55531042086981) (lf 1117012562409111598) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 1035953267077333092) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277083) (lf 7969840204539308245024) (lf 3277083) (lf 3277083))) (node (node (lf 14966546575) (lf 123151745122332) (lf 14966546575) (lf 14966546575)) (node (lf 44535388872717) (lf 8456192054) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 1130506870495608852) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244369))) (node (node (node (lf 188423) (lf 112159246352412) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 8456405020) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151126) (lf 963882476215369804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131109) (lf 1130512369932877872) (lf 8121131109) (lf 8121131109))) (node (node (lf 5435957263) (lf 1135006071070359604) (lf 5435957263) (lf 5435957263)) (node (lf 11511308765289616048152) (lf 1135024762163740716) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389402653) (lf 1026943867054456916) (lf 8389402653) (lf 8389402653)) (node (lf 14093884496544902529118) (lf 7231862344203410636812) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416393367) (lf 1117010363385823237) (lf 12416393367) (lf 12416393367)) (node (lf 98531217821735768159698950) (lf 98964502659124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892579) (lf 1022407284762116108) (lf 1892579) (lf 1892579)) (node (lf 3375405) (lf 7969930291925018607676) (lf 3375405) (lf 3375405))) (node (node (lf 15100813465) (lf 136347495284764) (lf 15100813465) (lf 15100813465)) (node (lf 1062963875027648652) (lf 1008923970718318646) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056431) (lf 1022425977131155478) (lf 2056431) (lf 2056431)) (lf 3342687))) (node (node (node (lf 1106053) (lf 136347495137287) (lf 1106053) (lf 1106053)) (node (lf 26941189365777) (lf 1135030259721961500) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798001593970114710) (lf 981896877409255500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523817079) (lf 1022425979681292348) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 9060728886) (lf 14027202705) (lf 14027202705)) (node (lf 33539064504349) (lf 98961684070446) (lf 33539064504349) (lf 33539064504349)) (node (lf 12913153249393756520526) (lf 9298140915524447191126) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3547567) (lf 6125057700878335901710) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 1035951068658057312) (lf 18143888236557) (lf 18143888236557)) (node (lf 5973352521) (lf 9298086853637220974644) (lf 5973352521) (lf 5973352521)) (node (lf 9003056068993060733092) (lf 1130484879860072462) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473719)) (node (node (lf 88253503491431971867082756) (lf 3892756508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 122609439662223) (lf 1135033558256894006) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941709) (lf 1130494776672829472) (lf 1941709) (lf 1941709)) (lf 3260777)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 1035920284480454790) (lf 136347495383068) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027432081) (lf 126450682986554) (lf 14027432081) (lf 14027432081)) (node (lf 1071986469257216176) (lf 1022424878559035428) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 5033287691) (lf 138547525812268) (lf 5033287691) (lf 5033287691)) (node (lf 93091568025198314593337364) (lf 1116991671687872556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117015867454570648) (lf 8265105228598277226574) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 66527500640313) (lf 1044959921408114758) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83418980840616371656237060) (lf 1035940073407561804) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416589985) (lf 113258154016814) (lf 12416589985) (lf 12416589985)) (node (lf 53332689952801) (lf 1035947769519194202) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 6789122477532624715798) (lf 3195157) (lf 3195157))) (node (node (lf 10805797007) (lf 136348368355448) (lf 10805797007) (lf 10805797007)) (node (lf 13893214411) (lf 9150593965840568942644) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757233557544) (lf 1022439170734014478) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3293509))) (node (node (node (lf 1597603) (lf 9060728837) (lf 1597603) (lf 1597603)) (node (lf 12416524455) (lf 1026933971449659420) (lf 12416524455) (lf 12416524455)) (node (lf 5973385237) (lf 1135032458745249850) (lf 5973385237) (lf 5973385237)) (node (lf 2056439) (lf 1130512369261789222) (lf 2056439) (lf 2056439))) (node (node (lf 112159649513604) (lf 138547525812270) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339772698647) (lf 112158642372652) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510305309) (lf 981902372551442516) (lf 6510305309) (lf 6510305309)) (node (lf 1007675) (lf 7969660049559096819724) (lf 1007675) (lf 1007675))) (node (node (lf 1677910037) (lf 125353251864660) (lf 1677910037) (lf 1677910037)) (node (lf 918844288368394372) (lf 1135030259721961518) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709958062288) (lf 1135033558391292006) (lf 123709958062288) (lf 123709958062288)) (node (lf 3277089) (lf 6936723459416915230756) (lf 3277089) (lf 3277089))) (node (node (lf 1826967) (lf 8456077340) (lf 1826967) (lf 1826967)) (node (lf 114912724082885) (lf 981896874993221686) (lf 114912724082885) (lf 114912724082885)) (node (lf 909411) (lf 1130517865612050452) (lf 909411) (lf 909411)) (lf 3473751))) (node (node (node (lf 1237127) (lf 9060384796) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 1117010363385823260) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122610110881943) (lf 1035940071327039564) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566549) (lf 1130506872911527992) (lf 8389566549) (lf 8389566549))) (node (node (lf 3288604689) (lf 8925954102) (lf 3288604689) (lf 3288604689)) (node (lf 136901614280873) (lf 119855223881772) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389238813) (lf 123153758814292) (lf 8389238813) (lf 8389238813)) (node (lf 8389599329) (lf 8191183108030599725068) (lf 8389599329) (lf 8389599329))) (node (node (lf 14563877013) (lf 117656804900950) (lf 14563877013) (lf 14563877013)) (node (lf 8486430125394151096454) (lf 98964502691892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139018789) (lf 1130500272888872972) (lf 57731139018789) (lf 57731139018789)) (lf 3408175)) (node (node (lf 15100813465) (lf 98959939239964) (lf 15100813465) (lf 15100813465)) (node (lf 44535523106831) (lf 1008926169741606966) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056395) (lf 1022439171270885398) (lf 2056395) (lf 2056395)) (lf 3424613))) (node (node (node (lf 1646727) (lf 8926511132) (lf 1646727) (lf 1646727)) (node (lf 1450129) (lf 125352782102556) (lf 1450129) (lf 1450129)) (node (lf 66526963769431) (lf 1008918475173527628) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800679) (lf 972880880249536572) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422724115) (lf 119855693643834) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860061) (lf 98964502642734) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025162959) (lf 9298167937122211463254) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227913) (lf 5903651739295679725588) (lf 3227913) (lf 3227913))) (node (node (lf 33537051025429) (lf 123154363039840) (lf 33537051025429) (lf 33537051025429)) (node (lf 13490512069) (lf 1026919677798547508) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 1022407284896333838) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227961)) (node (node (lf 125906229436579) (lf 117653515976732) (lf 125906229436579) (lf 125906229436579)) (node (lf 8781650092566125297806) (lf 138546921832502) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735143) (lf 846764697520144416) (lf 8523735143) (lf 8523735143)) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 963882476215304220) (lf 2751782949) (lf 2751782949)) (node (lf 1728595) (lf 981902372551442490) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 1022435873675477028) (lf 958547) (lf 958547))) (node (node (lf 11476770955) (lf 9060139054) (lf 11476770955) (lf 11476770955)) (node (lf 103915996995749) (lf 125351036895276) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794139) (lf 8265123242996786741326) (lf 1794139) (lf 1794139)) (node (lf 136905641107641) (lf 1022439175700070488) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 98966046916740) (lf 112159112544332) (lf 98966046916740) (lf 98966046916740)) (node (lf 13356277955) (lf 125351037141038) (lf 13356277955) (lf 13356277955)) (node (lf 6510288929) (lf 9298185957018279116896) (lf 6510288929) (lf 6510288929)) (node (lf 3162391) (lf 8191075029336124031002) (lf 3162391) (lf 3162391))) (node (node (lf 1319063) (lf 3087368220) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 1026919679543509044) (lf 14698537163) (lf 14698537163)) (node (lf 15638257865) (lf 1022405086275698708) (lf 15638257865) (lf 15638257865)) (lf 3227975))) (node (node (node (lf 172037) (lf 98964972404764) (lf 172037) (lf 172037)) (node (lf 15637749925) (lf 113258154016796) (lf 15637749925) (lf 15637749925)) (node (lf 48934106587159) (lf 126452293746746) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056419) (lf 1130525563401519142) (lf 2056419) (lf 2056419))) (node (node (lf 9961593089371192508422) (lf 98964972453940) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11437512780695877238806) (lf 119852807913516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8389353549) (lf 1135024762163740756) (lf 8389353549) (lf 8389353549)) (node (lf 1024117) (lf 8191048000041778364428) (lf 1024117) (lf 1024117))) (node (node (lf 2214797333) (lf 136348368306260) (lf 2214797333) (lf 2214797333)) (node (lf 1630279) (lf 126452293746734) (lf 1630279) (lf 1630279)) (node (lf 1013431976446263456) (lf 124807858315334) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195173) (lf 6936804524210208047140) (lf 3195173) (lf 3195173))) (node (node (lf 53328528777233) (lf 112155286683676) (lf 53328528777233) (lf 53328528777233)) (node (lf 114912724033677) (lf 113255335444534) (lf 114912724033677) (lf 114912724033677)) (node (lf 614443) (lf 1130491477466808342) (lf 614443) (lf 614443)) (lf 3277145))) (node (node (node (lf 204805) (lf 123154228576284) (lf 204805) (lf 204805)) (node (lf 26941189316623) (lf 1026940568519524380) (lf 26941189316623) (lf 26941189316623)) (node (lf 118211661586583) (lf 8043744298613848326220) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 1130517868027969592) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805715087) (lf 123154362794038) (lf 10805715087) (lf 10805715087)) (node (lf 1116994424494424216) (lf 1117018059967332396) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825498701915) (lf 1135033558256894036) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162371) (lf 8191201122429109239820) (lf 3162371) (lf 3162371))) (node (node (lf 7969822190145161576596) (lf 1035947767908483077) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1646665) (lf 8265060178308352278580) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 1022424876948422668) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211569)) (node (node (lf 11476967587) (lf 963869282075574300) (lf 11476967587) (lf 11476967587)) (node (lf 100949364644900102929465414) (lf 1117015860944044086) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501029) (lf 846761398985261082) (lf 8389501029) (lf 8389501029)) (lf 3408231))) (node (node (node (lf 1646725) (lf 98965106622508) (lf 1646725) (lf 1646725)) (node (lf 3959873587) (lf 1135043453861691420) (lf 3959873587) (lf 3959873587)) (node (lf 103971162662587912732344344) (lf 9298276018015710412876) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798647) (lf 1044938474623098940) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 138547391594554) (lf 10134659219) (lf 10134659219)) (node (lf 68723570745373) (lf 138546787041326) (lf 68723570745373) (lf 68723570745373)) (node (lf 14967070935) (lf 9298194958719975735382) (lf 14967070935) (lf 14967070935)) (node (lf 3178765) (lf 6493974571253223391252) (lf 3178765) (lf 3178765))) (node (node (lf 4093878299) (lf 1135032459483644004) (lf 4093878299) (lf 4093878299)) (node (lf 14027399365) (lf 8043744285419708792884) (lf 14027399365) (lf 14027399365)) (node (lf 135805324288167) (lf 1130500273023090702) (lf 135805324288167) (lf 135805324288167)) (lf 3391803)) (node (node (lf 8412526037914533249156) (lf 126450682740764) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535523156041) (lf 981896874993221690) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735087) (lf 1130511269347491872) (lf 8523735087) (lf 8523735087)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 1035940071326973980) (lf 3288670245) (lf 3288670245)) (node (lf 14698602707) (lf 1035947767908483130) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 1130500274633703462) (lf 811059) (lf 811059))) (node (node (lf 13624369291) (lf 8926167086) (lf 13624369291) (lf 13624369291)) (node (lf 134702591025301) (lf 123151745237036) (lf 134702591025301) (lf 134702591025301)) (node (lf 1126021967331868874) (lf 981897976920883278) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1121531563521802424) (lf 5903597691702104670220) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10256777027746147745798) (lf 1008919575289135182) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14161600707) (lf 981902372551442478) (lf 14161600707) (lf 14161600707)) (node (lf 6510288977) (lf 9298276029010826690656) (lf 6510288977) (lf 6510288977)) (node (lf 3293463) (lf 7969786161343779700768) (lf 3293463) (lf 3293463))) (node (node (lf 1826977) (lf 112155286667292) (lf 1826977) (lf 1826977)) (node (lf 44535388921925) (lf 1116991672091082804) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638241481) (lf 828743701940862996) (lf 15638241481) (lf 15638241481)) (lf 3375433))) (node (node (node (lf 1220741) (lf 9060139036) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 125351037141020) (lf 3154485291) (lf 3154485291)) (node (lf 52232641470487) (lf 927853679062138956) (lf 52232641470487) (lf 52232641470487)) (node (lf 1859763) (lf 846773493613166640) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 98964972666932) (lf 1187857) (lf 1187857)) (node (lf 66524279136281) (lf 138546787287084) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389402709) (lf 1035947767908483156) (lf 8389402709) (lf 8389402709)) (node (lf 1139548161054703804) (lf 7231844329804901122060) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5972959257) (lf 8926511188) (lf 5972959257) (lf 5972959257)) (node (lf 56630687948871) (lf 981883680853508148) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 1022398488668962828) (lf 843875) (lf 843875)) (node (lf 3211559) (lf 8191201142220318539824) (lf 3211559) (lf 3211559))) (node (node (lf 1297089471455658000) (lf 119852807602204) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 936861435992506508) (lf 123151745450038) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056429) (lf 846759199962005526) (lf 2056429) (lf 2056429)) (lf 3440987))) (node (node (node (lf 335897) (lf 126450682527749) (lf 335897) (lf 335897)) (node (lf 11142328842871013425166) (lf 119855223881756) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8191327264458147414166) (lf 963882478899740748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549861) (lf 882808887701962812) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879456909) (lf 126452763508790) (lf 11879456909) (lf 11879456909)) (node (lf 94905178115550791936065562) (lf 126452293746732) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909938767) (lf 138546921832532) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293443) (lf 6051198666989325418510) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 119855828156506) (lf 14698111123) (lf 14698111123)) (node (lf 7047028807) (lf 918833288486420532) (lf 7047028807) (lf 7047028807)) (node (lf 130307497435301) (lf 1022439170599796748) (lf 130307497435301) (lf 130307497435301)) (lf 3473717)) (node (node (lf 8338730055520019054755) (lf 1035926877187244060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912858267791) (lf 1117018059967332406) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389500973) (lf 1044959918455324698) (lf 8389500973) (lf 8389500973)) (lf 3539303))) (node (node (node (lf 1384601) (lf 112159112134700) (lf 1384601) (lf 1384601)) (node (lf 12148170899) (lf 117653515911212) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930391) (lf 981897974504915022) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781975) (lf 1022435875822960708) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 8456192007) (lf 10403111059) (lf 10403111059)) (node (lf 1548465) (lf 112155823800366) (lf 1548465) (lf 1548465)) (node (lf 1843297) (lf 8412724223781565628506) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 7969714097152671875092) (lf 3326221) (lf 3326221))) (node (node (lf 33537319477261) (lf 1135033558861054054) (lf 33537319477261) (lf 33537319477261)) (node (lf 15638077641) (lf 963869284760207412) (lf 15638077641) (lf 15638077641)) (node (lf 8781695141208057757862) (lf 1022420479036063758) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522875)) (node (node (lf 30239724216359) (lf 112155286781980) (lf 30239724216359) (lf 30239724216359)) (node (lf 123709085573325) (lf 112158642372666) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911055) (lf 1130525562998865952) (lf 16040911055) (lf 16040911055)) (lf 3424627))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 88859811120682653817520134) (lf 123151745237020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027448465) (lf 119852807913530) (lf 14027448465) (lf 14027448465)) (node (lf 15638077617) (lf 846766896543399972) (lf 15638077617) (lf 15638077617))) (node (node (lf 1006739467) (lf 126450682658821) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 98959939239980) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930329) (lf 1135020364117213262) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121032793) (lf 1022435875957178438) (lf 8121032793) (lf 8121032793))) (node (node (lf 83417800140907063963435012) (lf 981896877879017548) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685090993) (lf 113255335444526) (lf 12685090993) (lf 12685090993)) (node (lf 6510338137) (lf 9298185953719744233562) (lf 6510338137) (lf 6510338137)) (node (lf 3293455) (lf 7231871355800711905300) (lf 3293455) (lf 3293455))) (node (node (lf 4093878293) (lf 126452897923174) (lf 4093878293) (lf 4093878293)) (node (lf 5302214723) (lf 981883683269722164) (lf 5302214723) (lf 5302214723)) (node (lf 66527500738633) (lf 1130512367651176462) (lf 66527500738633) (lf 66527500738633)) (lf 3195205))) (node (node (node (lf 1597579) (lf 3342721) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 963883575726948380) (lf 7046897705) (lf 7046897705)) (node (lf 48933972369429) (lf 1117015860944044090) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007267) (lf 1130506871703568422) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017446539126980612) (lf 125353386082350) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857884217955877012) (lf 112155823800364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510305365) (lf 9298185947122674466894) (lf 6510305365) (lf 6510305365)) (node (lf 1024123) (lf 6789068428839538032652) (lf 1024123) (lf 1024123))) (node (node (lf 14429642899) (lf 119855693643860) (lf 14429642899) (lf 14429642899)) (node (lf 97926090784102505085681668) (lf 1135026961187029038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025179297) (lf 9298276031209849946212) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178785) (lf 7969930276531855818784) (lf 3178785) (lf 3178785))) (node (node (lf 1826971) (lf 125351036813340) (lf 1826971) (lf 1826971)) (node (lf 7315529805) (lf 927853678659469366) (lf 7315529805) (lf 7315529805)) (node (lf 893027) (lf 1022424877485293588) (lf 893027) (lf 893027)) (lf 3260753))) (node (node (node (lf 319495) (lf 113258623778844) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 981902372551442460) (lf 33538393350181) (lf 33538393350181)) (node (lf 122610110882003) (lf 981896874993287244) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131093) (lf 1130525564072607792) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214731789) (lf 1135006071204577332) (lf 2214731789) (lf 2214731789)) (node (lf 12416622761) (lf 117656200593452) (lf 12416622761) (lf 12416622761)) (node (lf 8389304397) (lf 1035951066443415636) (lf 8389304397) (lf 8389304397)) (node (lf 8523849849) (lf 8191093036038052151308) (lf 8523849849) (lf 8523849849))) (node (node (lf 14563877015) (lf 1117010364392734806) (lf 14563877015) (lf 14563877015)) (node (lf 127008023044291) (lf 1008905279020417076) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859779) (lf 1022408384273760268) (lf 1859779) (lf 1859779)) (node (lf 3440941) (lf 8191327249606954909756) (lf 3440941) (lf 3440941))) (node (node (lf 1319057) (lf 138546786975772) (lf 1319057) (lf 1319057)) (node (lf 1695823) (lf 1026938369496236086) (lf 1695823) (lf 1695823)) (node (lf 1958091) (lf 1130512368188047382) (lf 1958091) (lf 1958091)) (lf 3514795))) (node (node (node (lf 1187975) (lf 136348502523932) (lf 1187975) (lf 1187975)) (node (lf 1369121227842846736) (lf 123153758814236) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1777753) (lf 8412724216084984234060) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 1130512370738184252) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 112159112134714) (lf 1204243) (lf 1204243)) (node (lf 68723570860085) (lf 963869282075574318) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025195735) (lf 981902374967394390) (lf 123710025195735) (lf 123710025195735)) (node (lf 3383707) (lf 7969786151448175050766) (lf 3383707) (lf 3383707))) (node (node (lf 33537319477275) (lf 1135030260326170720) (lf 33537319477275) (lf 33537319477275)) (node (lf 7047094345) (lf 963869282075836468) (lf 7047094345) (lf 7047094345)) (node (lf 9003074083391570215076) (lf 1022399588314824718) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522871)) (node (node (lf 88255274378863047984037892) (lf 112155286749212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092566125297862) (lf 126452293746742) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484325) (lf 1130500274231050272) (lf 16980484325) (lf 16980484325)) (lf 3309929)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 126455112851590) (lf 138546787074076) (lf 126455112851590) (lf 126455112851590)) (node (lf 15101206729) (lf 136347495596090) (lf 15101206729) (lf 15101206729)) (node (lf 130857723101360) (lf 1130511269615927332) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 5033385995) (lf 8926511148) (lf 5033385995) (lf 5033385995)) (node (lf 93091568025196665124454420) (lf 1135006070465789996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1117012018962432152) (lf 8412679181188222074958) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 113643491687329514818043960) (lf 1022435876628267088) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 810731505810817156) (lf 1117004866700378188) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103366442483872) (lf 117653516222510) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510338081) (lf 9298276025712291807322) (lf 6510338081) (lf 6510338081)) (node (lf 3277077) (lf 7969714098252183502870) (lf 3277077) (lf 3277077))) (node (node (lf 1319067) (lf 136348502573176) (lf 1319067) (lf 1319067)) (node (lf 13758980291) (lf 9298167918430513791028) (lf 13758980291) (lf 13758980291)) (node (lf 15638257893) (lf 1130525561790906382) (lf 15638257893) (lf 15638257893)) (lf 3342661))) (node (node (node (lf 7158066364012550996100) (lf 8925839388) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 1035941170838618140) (lf 15637749927) (lf 15637749927)) (node (lf 48933972254741) (lf 125352782102586) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 1130517866820010022) (lf 2023651) (lf 2023651))) (node (node (lf 112159850864772) (lf 8926511150) (lf 112159850864772) (lf 112159850864772)) (node (lf 30239992635415) (lf 113255335444524) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107603021) (lf 1008923970718318676) (lf 6107603021) (lf 6107603021)) (node (lf 2072827) (lf 8191020978444014092300) (lf 2072827) (lf 2072827))) (node (node (lf 2214797335) (lf 125353386082388) (lf 2214797335) (lf 2214797335)) (node (lf 8412634141899923931268) (lf 123153758814254) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976446263456) (lf 1135043453995942008) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293473) (lf 7231871364596804927524) (lf 3293473) (lf 3293473))) (node (node (lf 1826959) (lf 98959536537628) (lf 1826959) (lf 1826959)) (node (lf 114912724082829) (lf 1008918473160097846) (lf 114912724082829) (lf 114912724082829)) (node (lf 909387) (lf 1022435872601735188) (lf 909387) (lf 909387)) (lf 3490135))) (node (node (node (lf 1368199) (lf 117653515763717) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 1135024762163740700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 135804250415303) (lf 1117004865827668044) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 1022424879901212728) (lf 8389566517) (lf 8389566517))) (node (node (lf 5436088337) (lf 112159112134710) (lf 5436088337) (lf 5436088337)) (node (lf 136901614280857) (lf 1117015860944044076) (lf 136901614280857) (lf 136901614280857)) (node (lf 1826911) (lf 1117018059967332436) (lf 1826911) (lf 1826911)) (node (lf 1729451534465302624) (lf 7231970430594467725324) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 12416458905) (lf 1008926172358901850) (lf 12416458905) (lf 12416458905)) (node (lf 8486466154191170060422) (lf 918833285667848244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280644) (lf 1022418279878557708) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440943)) (node (node (lf 15100813457) (lf 918833285130780700) (lf 15100813457) (lf 15100813457)) (node (lf 52232238784527) (lf 1117012562409111606) (lf 52232238784527) (lf 52232238784527)) (node (lf 1663147) (lf 1130525562327777302) (lf 1663147) (lf 1663147)) (lf 3457381))) (node (node (node (lf 1187973) (lf 9060728860) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 1117019159478976540) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 9298185946023162839116) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800663) (lf 1022435875286089788) (lf 8523800663) (lf 8523800663))) (node (node (lf 5570207763) (lf 123154362794042) (lf 5570207763) (lf 5570207763)) (node (lf 33538661785629) (lf 113254932594734) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101321431) (lf 1008923972731666518) (lf 15101321431) (lf 15101321431)) (node (lf 3260681) (lf 6936669407425293664276) (lf 3260681) (lf 3260681))) (node (node (lf 1946378261) (lf 1035953267547095140) (lf 1946378261) (lf 1946378261)) (node (lf 14027399367) (lf 1116991671688134708) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798886) (lf 1022408384407977998) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277113)) (node (node (lf 125906229469349) (lf 119852807667740) (lf 125906229469349) (lf 125906229469349)) (node (lf 8781650092566125265038) (lf 927853678659469370) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927759) (lf 1022420480244023328) (lf 7449927759) (lf 7449927759)) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 981896874993221660) (lf 3288670247) (lf 3288670247)) (node (lf 5839167571) (lf 1135024762163740730) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 1130522264732368932) (lf 974931) (lf 974931))) (node (node (lf 13624254603) (lf 8925954094) (lf 13624254603) (lf 13624254603)) (node (lf 99517816152213) (lf 138546787041324) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376087579) (lf 8412697195586731589710) (lf 6376087579) (lf 6376087579)) (node (lf 136904835801273) (lf 1130525566756962392) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 98966248267908) (lf 113258623828046) (lf 98966248267908) (lf 98966248267908)) (node (lf 13624713411) (lf 136347495596078) (lf 13624713411) (lf 13624713411)) (node (lf 794705) (lf 1026943868799320160) (lf 794705) (lf 794705)) (node (lf 3211543) (lf 6936804518712649908250) (lf 3211543) (lf 3211543))) (node (node (lf 14966595735) (lf 98959536521244) (lf 14966595735) (lf 14966595735)) (node (lf 14698504387) (lf 9298194940028278063156) (lf 14698504387) (lf 14698504387)) (node (lf 15638257833) (lf 1130491477332590612) (lf 15638257833) (lf 15638257833)) (lf 3260743))) (node (node (node (lf 303109) (lf 98959536390151) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 117653516222492) (lf 12416589993) (lf 12416589993)) (node (lf 52232775721031) (lf 1135043453861691450) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056403) (lf 1044959919260631078) (lf 2056403) (lf 2056403))) (node (node (lf 13892722831) (lf 98965106671668) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 123151745450028) (lf 1515577) (lf 1515577)) (node (lf 6107537437) (lf 117656200593492) (lf 6107537437) (lf 6107537437)) (node (lf 1024061) (lf 6493974566855176880140) (lf 1024061) (lf 1024061))) (node (node (lf 3825410069) (lf 138547391594580) (lf 3825410069) (lf 3825410069)) (node (lf 56629748359235) (lf 1135043453861691438) (lf 56629748359235) (lf 56629748359235)) (node (lf 123709555343520) (lf 1022395190134030348) (lf 123709555343520) (lf 123709555343520)) (node (lf 3309861) (lf 7305757420083579682852) (lf 3309861) (lf 3309861))) (node (node (lf 1297054836503805968) (lf 113254932529180) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 130306155323533) (lf 1135020364117164086) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133264657432618) (lf 1022408384944848918) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3293529))) (node (node (node (lf 204817) (lf 123154362794012) (lf 204817) (lf 204817)) (node (lf 61026184060943) (lf 1035947767908483100) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976533143) (lf 8265105227498765598796) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980582645) (lf 972878681226281016) (lf 16980582645) (lf 16980582645))) (node (node (lf 11879456911) (lf 125353251864630) (lf 11879456911) (lf 11879456911)) (node (lf 11585104750433446281258) (lf 1135032458745249836) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332690001999) (lf 126452293746772) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195139) (lf 7674728317161321299980) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1117012563281772634) (lf 1269787) (lf 1269787)) (node (lf 4899528773) (lf 8412634130898297126964) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132933) (lf 1022425976460066828) (lf 130307766132933) (lf 130307766132933)) (lf 3260721)) (node (node (lf 12013838499) (lf 981883680853491740) (lf 12013838499) (lf 12013838499)) (node (lf 114912858300615) (lf 1135030259721961526) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315693645) (lf 1022420479841370138) (lf 7315693645) (lf 7315693645)) (lf 3424615))) (node (node (node (lf 1253521) (lf 8925921324) (lf 1253521) (lf 1253521)) (node (lf 3959840803) (lf 136347898544156) (lf 3959840803) (lf 3959840803)) (node (lf 103972048137830297584074776) (lf 1117004866230616140) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986667575) (lf 1044959920737026108) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 138547525812282) (lf 10403094675) (lf 10403094675)) (node (lf 16980091061) (lf 125351036928046) (lf 16980091061) (lf 16980091061)) (node (lf 14967070927) (lf 9298276023513268551766) (lf 14967070927) (lf 14967070927)) (node (lf 3195149) (lf 6789122476433113088020) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 125353252077668) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564270277) (lf 8265105214304626065460) (lf 14564270277) (lf 14564270277)) (node (lf 128108608413863) (lf 1022418280012775438) (lf 128108608413863) (lf 128108608413863)) (lf 3440955)) (node (node (lf 1026919682161262724) (lf 136347495350300) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 53331750412365) (lf 1008918473160097850) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 1022425977802244128) (lf 7449731119) (lf 7449731119)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3178881) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 1117004865827602460) (lf 3825541157) (lf 3825541157)) (node (lf 14430134467) (lf 1117012562409111610) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 1022418281623388198) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 117656804573230) (lf 1155085) (lf 1155085)) (node (lf 6936804533563976614036) (lf 125351036928044) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1126021967331868826) (lf 9150593980134220103758) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9187586568371679461560) (lf 6493893502061884063756) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 84023517546404981246148614) (lf 1026933973664432206) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8338874188302428700867) (lf 1008923970718318638) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 1135030259856408672) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326231) (lf 6936804522011184791584) (lf 3326231) (lf 3326231))) (node (node (lf 10403111055) (lf 113254932512796) (lf 10403111055) (lf 10403111055)) (node (lf 5167996997) (lf 1135006070600597556) (lf 5167996997) (lf 5167996997)) (node (lf 136904835899561) (lf 1022418280415428628) (lf 136904835899561) (lf 136904835899561)) (lf 3440975))) (node (node (node (lf 1351813) (lf 8925954076) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 126450682986524) (lf 3959791659) (lf 3959791659)) (node (lf 47834326425623) (lf 8043708269816829296716) (lf 47834326425623) (lf 47834326425623)) (node (lf 1728691) (lf 1130506872374657072) (lf 1728691) (lf 1728691))) (node (node (lf 1140973581) (lf 981883683739484212) (lf 1140973581) (lf 1140973581)) (node (lf 11511025036863824265240) (lf 8456405036) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510256157) (lf 1117012562409111636) (lf 6510256157) (lf 6510256157)) (node (lf 139105000128700) (lf 7969714092754625363980) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 5973155865) (lf 8456404999) (lf 5973155865) (lf 5973155865)) (node (lf 98530627489893313900199942) (lf 1008905279020384308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811075) (lf 1022399588180606988) (lf 811075) (lf 811075)) (node (lf 3227943) (lf 7305793459875714990136) (lf 3227943) (lf 3227943))) (node (node (lf 1297089471455625232) (lf 123151745138716) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8707800064226900869260) (lf 136347495596086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941707) (lf 1022420479572934678) (lf 1941707) (lf 1941707)) (lf 3490139))) (node (node (node (lf 598041) (lf 126452763508764) (lf 598041) (lf 598041)) (node (lf 11142328842320922066958) (lf 1026943867054456860) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 9076798002144061571222) (lf 8265123241897275113548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549813) (lf 1022424880169648188) (lf 16980549813) (lf 16980549813))) (node (node (lf 14026940557) (lf 138547391594550) (lf 14026940557) (lf 14026940557)) (node (lf 11585104749883086422042) (lf 1135043453861691436) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451415) (lf 8265123247394833252438) (lf 69825364451415) (lf 69825364451415)) (node (lf 3416479) (lf 7231790287708884205582) (lf 3416479) (lf 3416479))) (node (node (lf 14698111115) (lf 1026943869269082208) (lf 14698111115) (lf 14698111115)) (node (lf 5436416069) (lf 927840484922605620) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229124) (lf 1130525561656688652) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522869)) (node (node (lf 1351717) (lf 1116991671687872540) (lf 1351717) (lf 1351717)) (node (lf 122609573945487) (lf 1135032458745249846) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315497005) (lf 1022407286104293408) (lf 7315497005) (lf 7315497005)) (lf 3178857))) (node (node (node (lf 1646745) (lf 8926167084) (lf 1646745) (lf 1646745)) (node (lf 98968060313746) (lf 119852807602220) (lf 98968060313746) (lf 98968060313746)) (node (lf 123709622509721) (lf 1008919572671791182) (lf 123709622509721) (lf 123709622509721)) (node (lf 136356019618006) (lf 1022439174357893188) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 12013723795) (lf 9060728890) (lf 12013723795) (lf 12013723795)) (node (lf 1548449) (lf 981896874993221678) (lf 1548449) (lf 1548449)) (node (lf 6510338129) (lf 8486511200076538052698) (lf 6510338129) (lf 6510338129)) (node (lf 3162383) (lf 8191075026037589147668) (lf 3162383) (lf 3162383))) (node (node (lf 2214830093) (lf 1135033558995271782) (lf 2214830093) (lf 2214830093)) (node (lf 15638143177) (lf 8265123228703135580212) (lf 15638143177) (lf 15638143177)) (node (lf 9076843046387410583718) (lf 1130506870092955662) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3350935)) (node (node (lf 56628540153895) (lf 113254932627484) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448525) (lf 113255335444538) (lf 14027448525) (lf 14027448525)) (node (lf 16040927441) (lf 1044959918857977888) (lf 16040927441) (lf 16040927441)) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p25897 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x326c67283ed0906035c0414df192a6164c4af8df11a3237d42418ced09be19b42f68c2904c21a945688b2d047e3eac1008bd69beb25a47f34df189aa24e45a4c95f114e152c4a986070b46319c6d28b490b261ac42e685c5041600b46f884fb069e25d25a4c5a318ce1a5c30385930d621a046f884fb16920f940d6834f005a0c547f3812b029a18e417e8f911c5e148c6f58d6b1b6a37946cb8df50432010c06282ad006a0d7c7d44e2f8c7218941518e6b1caa37247178e131b5a0a241568b429be3120c7f34da59d22148c6fe4c6782a22e4e0708082969317342e283e712eb06bc1f54939894e24e24a9c5c512a6182a4b0c40b122612bc49c487385d60b9c43949538c4a18b4180869a914f257c31a862d0b8a18944b088a70b36182c304855f0d36158411b80e50082020c00f8237059607c2453c95f0b8a254c45382370b46182a4afc62d0b8a18942d0860911b30dec34c48a792a60c044a9896118ce1714307860b0b261a5c4ba88a7059623648008b4891b30b9c5c948a79ce2257c7c28e271b4a25c446c8201114d36967388f811f3601046d28e61085e24b24afc0e3082237c44af85211a2d25d63588d0712e625d40418411081a34542548c6e9eff038c041495392c21894316869b0b42254c7bf897312ea3f9a7bfc6b11ffe12c47fe495398ce2584312862d0d36168c2d085c50c1e3dfc4a981b3061d3dfe4b989750106038c1874b9397260bb44ed49619efe166c4b04f7f8c5a189434c81530d35258663389611efe0b4c31686250d3a121c0a8814d0c7218941518ff900e201f40fc8ff505ce40061788a9e9ff32e543648b889feb18e431282a31c9a37c46d28e6b1c16148c1438b889eff319c038807d0c7218b43128c2d05a61a740a682a317262b5c0fc82e31c1639341438da499fb181c187496185a618b4312869b0d3a181c0a8830e92a71894316869b0b42168c34e86b112a610444af8cfd1a11257e364895e92a71ac47fb89530d92400423e852b0a4a37f42028960991f011438b811c98cf189431682fb0d3616842d1869d1fea3dfc3588c671a12323c67ec4ab1a2d323e4bc89770b8a121c7fb8fe70822183a633c6250c5a1a6c2d085a30d3a1ac42e286c905fa183c801895f0822254c2588ff892a7254c4a8808292c3137c2708c8e92bf1ac44af896119fa020c20684b518cd400e358848719fa12c4662500192be25840414fff92a625447f34ffd925e24b47f34ffb9eb61d827fcccbb198a12d42058c4a9fef25dc4bc80829feb18b42e286250b36182c7f9c3070d353fc606c80829fdf0c541a74fed90323f6c7eb4fe982a6020a7bfca6b1efe345435884ad1a0d3dfe4ba89731efe3fa27f5c4e119213fa63588d0714d612dc6374f7f8c5a17342e286250816183c30483c10472168406e8083090e07347bf4fe784da09ac0414fe385b63f8c24d4fe5883a0c741a54fe38efa1e043e047ab900e1eaa7f0c0e501053f7e3c0877c9fbb1d947edc7f70fb13ece3568fb29f6b14f47da4fd98b9618ec2514fd7867a15b27eac3ff07d53f4e1bc80828e43202c3904fd18e5a1bbe37780629f9f200c3b64fcd8f6e1dc63e187708dcf1b9c3a24fcb8bca18223f8c7f10b6d3f2635f8629093912362f185d08913122403f848c88c710141f7445d88c618c422e4fc78bf617422b8c53d0ae13f1611782290ac13f0e2a2854904151fae37387eb0b6d3f0627785348e9b16dc12c87ed101e1d323dfc2fd0c151b8e37187be8f77203c3dd4fbf9f6e205a7dec5470a9200ba3a9c41d09ea129236fc53d0b6e1fb436f874d0faa205412f857107a61b12370c53d0eea1de436f86e10e9a1f543f8825f0ae20f442db46e58dca1d4a7ddc5d90b6d3ee62b7874f8e9e3ede40387d69ea33d442db4fb5867a15c23d6c7d90fee1eb27d5c6c51f5609627b6cf6d0d893ece13a82d69f63090413a82de9f5f105c2214fad8fee1d427d5c7510fee20627d4c2c300c61dbc377c7f50ddd0aa601f822903a607d214fc29f0c560aa27d3c04f045608227d2c70d1f4720343944fa1883a127a7cfc0c7036d03e607d80f90c813e7601e865b022d3e6e01e814b01053e2e2bb83731f153e660e981f29f2f08d42d243e180a20c6c1c6834a86a70d4c1f08351069e0f6418a83ba87c30db41b783ba86a70f841a94f9582a60dfc7c74f938bfa0e342e84f918b4a07d434982a29f17013c7c54f8f809e08b4041410f81ee052c0874f8d872217427c5c20d005a0d3a7c4c05106e6020a054c03b01511cd640687349f0b013c7c24f878452013c0e9820c9f0b083400b80828f23202c3c84f838d5e179c32e86bc9f030b4416980829eff14dc34e869901be0b4416985ab86fa020a2d3c5a70b563df63108f7b85ae3de63fe88070eed3dde07a81149ec31ac42748f609eeb01dc2454f73882e11a42214f7182ba057c0174f53883a1ac47a984a5072e0d327b7c8130ee53d662ef8f589edb3d7416d4f558a76194c2ec8f549ed7150c2af4f6983be09841264f678d620e442514f658bd61b027b1c2cb054513ce358841d09e63d861ca849c9ebf1ac420e84f3072a12927aec8151eb7203c3ba4f59814209427abc27305ad3d560f185548f471bfc40587a29ea70e5420e84a49ea3203c3f64f4f84ea0b727a6c31506da19641984811902620421a9c31b06a5) (q (ReplayFast.packedGroup 6 0x121c041489f8d6223ba43dc14f172520962e2860f05fa2092157c5ef0cea3f5c3ea82af10eb203c3fd8620904b173402585c500a20fac027804d0b46152c18088251cd639346bf8e271cce370415683cd11a1209600f86390c4a07cc15088748d4b229c046895312be18b431286070d4a1a74412894305960bec44f887590ea21ec17888b690eb0b9c1758874913f18dc026862d00a21184027804b1ce235fc7138e3f1cce227c6e049438c5a18947c0869c924706e472a8718913f095421d889e923b20343864825904a023248cc72b037d23be27d84a91d1523561738a9c918f2a441738aa491371cac0e046a58d4a2096208840d11291a9634b86070b26168c35284870a4a101423e881f1f12013402588c7104a36ec6e78d691b8e09541e9889a904b012c4128d8711aa363a412c8c711de235472d88251c8d235622088d491df39144128e5291ab1ac448c894d09c2250a463c04f009601346b88db91c5a38d422083d312311a962ea86a5112b1bdc3588895114732e42638c5e912b1ac4411c4c10d92319237bc4ab096a12c462446a58d621a941ff86f71046253c364895c904b0ab412a88949047208c255896d12ca247447788d50bea19b41c4824104021b7a411c8b10d92228a3bac0e902391bde3588083090613ec1a884a91d161bdc3ba86c919ce343419e8c9c8eeb33fc64a833d19bd1bde25586f7096231fa37bc6f7096232ba37bc33d0962331a254c4a909a71bdc26884d309aa324a37bc6f71946137467746f789be138464644a98d6212a468286d1992a138c66f44a98d620cec1efcce709ae327219dc4d909b6322a046c9530b26168c2c088a712be1714491860f0eea0232129c253067631ac2578cca8677129c2548c5084a7340c63184bb1981023631686250d3a1a9435888c7103e152c129808d01b2020c095848302a2053419d85010d62347c68184df19d90cee19d83ff07be0ccc6fe8db11d02146c2188cca8677036435880bb082613ec042809101320e6c7238ddb1bfa36c46af80cd02c600d405281b704af3e8c37b4253903e2c9c59684a71631023631686250d3a1a9435888c7041e207c2a58681011a1b4419d8083017a037c0718407081a094c12a8e3b1c8e13ec0d6844b1b760ccc156825684a7011c35886811ad635e46c78d390276086427d8033035a112c6b483331b0e0ab41298d828677011c35886810256120c0a88147029a208c6b58d791aea35a46c78d65019a086415684fb07b200d45f28bcb1b0e0cec7d448238d62095471d8de71c8e36ec06084fb07b20ab41ff833304ad1b4631686250d3a1ac42e685c5099e1b446f8840707e2020c1a78151028e009c015816103611b4640f84830106037c071840d0666208c12a8de71c861b446a648239ad634e46c186d18a1e0eac6354257808e38ec6f38e431c8a086409d803904a70d5c7d4408d8c5a189434e86a50d62231c40f86811c4238746b8822304ae094c061808d1a3e1b4441188250fea1f0c3ab872f04d22d2404180df01c610346a48de518f204ec0508f9e811b207c29d86b10d4a02346818d0b0cda15bc3eb8807102e1404362408d903e1a94340808d1a322d2404180e312c12d260a889618a36379240fc4870dff1044041408d8186010c29d866d0ade1f543eb880f100e1fb440b86c509c21354369881f1046202c3fa86ff0eae02d4134808d1f75231e29d895b132625fc4b085ed0cda22b44708969040213546d2856e8eeb254c34b85c51246183c2c985a30b02229c4af82cb05a6152c0fc88c70106038c3ba48c791ee223470588c68eeb152c0fc853b0d4a18dc316808301be1044203840d1c320d4474b877502323fe470b8b9f16922e5a7fccadb16922b8a74bc6b11d2e385c5658ae309c22aca70bce0b1c2d3a5e3588b9f170a13845b24e198c6e18b470c81190eea133c22d8df08eeb0adc3528e971c2e382c5cf8b970cda1dd2705c2e303c60bec7054e17969630a40f18e170a4237825a1c66d0cea2fb23bacb43047e1a947fc82b30ec21d9c40787810eea207416b82e3173e17b43624ff98d622f445eb84a917612d0e139827516853a5e5518adb152e2b8c33882750bda1b1415988170ec7201c3b14e198d6218dc3168ff908c213ec70c8e471d2e37f46af82490a422b427fcc6370c5a133c22f8df09feb194c3fec8070ffa18823d9c8030f653fb63938feb90161bfa7c8c1b91cc31ecc72ac8030e5537c635889751a2232ac26e8cfa92eb25d47f58ce492eb137c2718c9a9247248c4ba4b498cda17b42308b4908bd36967df86c49693133c19a86c51f7e15b24bac62d0c4a0c0434e494b9fb61de2491c9530b46181c491895f1326319c4a58d1f1692133c2c98d2d0d6234442338581114e14ec2e685c519ba10641368083090633ec27d8b3b0be21eb419a89748f5b19cc22187ad0ad92d263588d110b9a17146d284d309a232ac67d83e707da120c06b8f889297257c4918993090e3f9a491c9530c0e164c2d18581114e14ec4af86b10b9a17145a4848708fa37c44a58fe70cde1a942e685c5009601444bf83eb0bda1b147f689229c5f203437b494b92963f9a6f8c4cf1be2137c270894b1922020c6fac0d707d937c6267895b19ca020c27180d707da326a5a4c9530c0e168c4af86b10b9a17146f88d0312b62d2426784db09b2) (ReplayFast.packedGroup 6 0x1cc00c865b059610a414f826f0c660824170869b112a160435383d1006208fc16b87790fee1f642a58831099622722a5c54b11ae25bc3a8c53d0ea1152e29d854b0ea2217c26589328ea317c433a89648a9720ec26588d280631774353803b008223c444b88cd11e614ec325823d040217c433a856f0fa61f54409880f0f921fb4018854e87a3222443b887110f214f42f886750402090441240318b6e0e041cf83c311cd006610588b30d4e01041fd8065002e01cc0188209112a006444888c1116a230c29d85d5048209d416b82010cea17c43bc86e10fee0f4445d401980ca01cc00b820b116600c410488950d4e01041fd854b0bba006445288f112de08f4453853d040219d42f887790dc21fdc48f83d18ea21f642fd825912a615ba00cc20b116600c42a582710d4e078c00c895f112d006610588b30062152c0f1853b002e004c2ee864f00ca01cc10488950d4e01bc01d8019007e010403a823d153a229c3b988130f921d144ae855504a2171c2fd83ab01760d341e1890d12020f4448a4a9d83c6225410588b3007e23cc10082f91e592596100856e916721cc45a882985e221e2018c54b11661774353804107f600c4340864f119a235c4148893048209cc453853b03c61dcc40987c90e8a1d642a88555049a0a2c147822506c6099409b8fa892bf08fc16b87731026257c44e46e78dce1dca4b0c53b0f921d642a8828b0b020adc34d495f8c96175429d87c90eb21554218828e8a9721fc2a584c7128621f244ac5451129257629d87c90e8a154412689538b02098430549498eba1d263fb8748928700ec020840b0789231619e8e8888c717ec23148a784823d5a44ac5930cf21daa3fdc5fb080a183a3d0c5930edb17e430545cd8fee1e822e2c5691d7605ac788456982c605dc7594429807a00fc2e2420b8eda15a42c9897d0b0201041fd89730a7600f40328017007e01cc455820b0be2173446f86750402380c7978f010ade1f5440787fb08520b2c17f829e8853164c4be88df0cea01041fd89730a76231432982710c4210a449b488584fe19022e6c5690b2617344be48838d5a090416b47d785161f3e3e787f70eb91db62b4859312fa00f401d8065002e00fc03988ab04161f5c46f82011e023b0c3b68f188e8f09343e688070e8d1f5e2b4859312fa22ac2e6c5f10b0201041fd89730a7600f401f85cd118a196c165829f054a237c170826f0cea080444588f50ade08f435687d68b9b01041fd85cd12e520962b787d792960b5a2e4c5c90c1d1e967d687788f3f3de4310425d8be219d41008fb904b91c360f18e088ad300fc2b4870d0a8a25f4032801700e622ac1058e010402237a386c56900820fec38689728edb05dc434470d8c4e18bc34d888b03c60b2c46246a58bf6101430445cd83c6222a2b4c8df0b9a188c032801700e61c344b385690d4a25f22b4c9910cb6231402083fb12e601bc039807100ea15a47c2801300ca006401f88ab0f3e1824202876c8f3f22ac037807300e201d42b48f850026019400c803f0bf61db6490834d0176222c1e8c23d0bb2078c1e8470d8b9a196c46289370c86188c02083fb12e6019400b807304121dac4be8991115608040328073002e082413886a90ce217d43b682b10eca1d9c3fb87810ea2207438686ed0c16136c2fd89208edb00f401f80410eda3cbc1438f068edb14ec01e803f0eda3c04142842911ea18841208f7a8edb15341438f088ed717e42bd45cd8b9a2642386c5ed04c222ac4458201047a0962376c6a90d8917362e689210bf618241ff84050dbf24444b384bb126d17362e684db09c6259c4a4867b08fa1a622e6c04107f625cc032801700e6222c2e6897d0cf21a962fc82090af517362ec8013078e019403780bb1156005c03985690416173446f807500320f1c0328569069a19b411e85f30d5200ec01f820107a23eac12382491d91173633685d9115608f42f986a905c2237c10086e11f6623d21e8c66d0be61aa41008ee51e620f4436f43fb8a860fea2afc7d7100e1e7a1fdc6590b36157a046c08d007601042e683c307f5171616582a487f71ac42e283fb12b212bc49b43fb8d62131c1fd462d8fee1f3a2e2c911120e12c41fd454b911e1b2444143fb920612d4493408d92a6168c453895f0c5a17143128681011a1a94307882510f60fec1368fe71f0204ac34e8deb028e121c0a68db51b2e152c01a80e90e1a378235bc5ed0ad918e640186ed00c512a63d481b90efe1cc21fdc4a9114e254c04686a5104a171430785930b4616044af86390c5a1894340826d1fce3e04095869d08ce120c0a38487029a152c15283fb05f21adc726454b8a9617340f9802d06620eec44a43fb8c72189415283fb1b9236b470980e9006a1c36143821f058a1dac406870d0216132c08343fb8a46033c3b687a507f61e9c3fa872d037d1e961ac835f1c223fbc707476d8a9614ec358876d06b20d7c3d2828716ee2e445bf8b8b083617b426f87ac8f4b36a46d5831506611db610f803707f61e94401876d0dda0b1403181e31109227e0a2808289530f1c4538953011a1a9441285c50c1e164c2a5895f0d6218b42e6862504da3f9c7c0869d0906121c1a884fb0952227c74883cd1b1e02ec013809106620efc44a48ef837e398423b487b98ce21ec34e48d18f621c564058714916f))) (q (q (ReplayFast.packedGroup 6 0x115c1a54e61812602aa72dc7370e21395615681d1040d394e18a87ff0b220cc2726c31506591c8e078815b023a1c643914e47872a13dc2524e45846207d2721c23303e538fe0208fd29c77156c1994e358836105c6604e2d81e2046a713c08b01691636375879d0b19388620d84171985387670e8b9d0caa336a70ec6470c922dca20fc41f08bd1ffe1b687fe9c3307440f24e17829a045a709c7491eb1384629d8cfe9c1f036c0574e0b923a1c5a701c1df1eb137f606980ae9be317d43764deb820a0a322aac5d70aa9379e03b8110869317f433e83490af137960f186530aa116d62da82de8c33186437646678cce1ff26f0c65f05ee1af22aac3250aa9376e23e8dc09aeb17f46ba4dcf8cc23daa2bfc6590afd37262c087509ad319646b44dc78cf236ea6e0c67b1b77196c165869c9b7319d46dac2010ea23f741584db18a7a19d43fe48018bee20026d6cfd1036d36ae31c87029b53020403e84929b4b196c7b14d9784ea0b623afc28b0ebe18826c7c5810ac1352620b8d489b0f08fc16d4d83812a02a26bfc14f010535e61c8849c8aff19e42bf4d7586920f9a6b8c6411acb0c64196457f8b2215e42bf85b9172635926b5c1d703e135a633c85910d321a6c23382d108860cd42bc857f0b72359610481d30ac1357e18a834a9a9b0c9c3c780629a9311ac2214d398bce348e32e86ba99ff21d440a4cdf88ce1a3a657c02b069932860a58112993b160c402c5d71009325634586871e85204e4098f4099270ff429949618dae1c02469c7150db5229e2df86ba904f19cc40c88171fb61eac35b84430b02119c350481f8bd61aea409c6891e95203e32b869a901b16042a7480b89ce201e20e849c900b0c942a7480384820b7a400c23d0fd10fa62e383e88fff0c541a747f98ca62582157c53d055d1b862fb86e08fef1ab47f147ad8a7a1eb22d4c40f103d169e2d485a684bb14f412e47f58ce63f5a3f9c6b11f910d4e02883528fe301447a947ef8a7a234a362c6a90d8915a60bc85688fcb1ab44534775808a1dd235bc53d0d6d0b6e35682da8a9f14ec2a74107806a041a2b6c53d0ad9079e01b81e683d300dc0f441e5806e0792194c03906510c9e01c8326865700e419540a78066029a051c0330145029601980a4823f011408f411d808a0472090c0450241046e022811a821700d408540b3808602ca05ac043016908160238204840f011c1034203808e080a086c0350219042601a81088fc71ab47a7434180920d021a1c04906850cfe024833e868b01241a2456f8a7a15ba3e5c80f0f951bce40986f28627204c18947d390261f4a008c7f500211e2e3fa878a8e831fd43a046fb8fea1bea3e3c7f50fc91d5e3fa87568e0b1fd438247a78fea1e9a3cbc7f50f2d1b6640186d88f2b200c3f1478990061e2239fc8030e7d1c6640187188f03200c3ca47678f021d9a3afc7810ebd1d2e3c0874a8f5f1f1c3d747e98fee1fc23e6c80710091d6e403875a8f8b201c3e6477f8efe1f123c7c77f0f1d1f9e3bf87e88f731dfc3dc47a98efe1ea23e1c77f104d1e6e3bf879a8f3b1f0c3f347438f861d0a39bc7c30e6d1b5e40686d68f0f20343c344219016108239dc80b0e75188640086208f071ffc31046f38ff218822dbc7f30b6d1bc63f785b686d71e741b543138f060c4a031c6f300c51bae37880628dd31bac03146db8dd2018a008c6db00211b7636e80108db31b6400846d78dae0042646c5f50d5205641208f6c8efb1df43c0881d0dd90b5e35682d685bf1ab416f42d98d5a0b6216ec6ad05b9126e355849a8aa314ec2a845538a76154a2aac53b0aa90c6e028831a87af01441eb44298cb610a23b5c5450ed51f661ff87d88417179410549438bca250a046c6af0119322e0288fe498bf03740544b938a863f125bbc6af1ec91d4e358875296931ac47d04a9d84523e62087c03d021d25961178f8a92bf024c0544209809e0822106c04f041908460278210869f01441a7434d80a20d321a5c05106950d460288350841f013c10741f3807e07ca250c6b10941127e358849e894b1ac4252449d8d621272251c6b109451afe35786be815b00ec05641dd8a92077218fc547063d045601e8114822300f408840bb809602ea4aec03d1eed04a60268128815700ec05540af807602ba089c03d0225045e01e81168ac3150c2b045658a8615922bfc5450afd15f62a2857c8af715142bd45798a8a15e20f8c03f03e107e601f81f883eb00fc0fa41f7807e07da197c041065d0cb6020832c86630104198433380820cca2b1c5430ac5159e2a185668d831abc36046bd8d5e1af235dc6af0d750fee2f083fa92a71ac47ec490d809e3f0a36ac0411e99108636a8010863b0d3c2a3831d0c81107e20f8421005d23ce4798f230a3a3c92479c5230a423d12469c5ed0add0f5e1eb831b86360d32466c6270c5e1a62461c6590b361a6245bc5d903c6093245ac05108b91b162f8866d0d8922ce29d853d1a452226336866f19e921e643c84db09b2324243ccca109c633b2351c67b08be18a434e46a18d42188c3514825890a22da1e8c3d1144231442598c628fdb121c29a47d98bf60e341f6477382f605fc757454b890a14da1e8c3d1099212dc66043d1948612bc52d420b8bf60ffc307406585960a7a018c4cb12790066105804107f600f40328017007e) (ReplayFast.packedGroup 6 0x42e63da847687d30fa43ff909707c217f41f650b7810201f424550b58b060b12859c497148d41b61a5906d069d42c604380bf014942462f4856089ff0f2c84844e589fe125c27250af86c61bba00ac01d002a05341bd8082a15b0dc404150638116418a12bc257014942ae1b783dd06951e6e3cd8062a1531a1c23b50a79e5e0d0a37bc1510ded429601180a88f171e2c23a50a382a61a5c16a50a18aee083284fc16b212542761bc8330a137054c34b837f091d426606d80a8a12f0c541b6832ca12b0ddc245509381120292848c359067d423e09789230239415611d8082a08b04b482a9044a11b021c05f80b4a117166c2f0860aa1130dc41a55087876a02aa842c441067d420e11a8f88a1030dec2958490a0ff03dc82d507d802a0074041507b8026006c0414f9d9f3a044283cc0f902213c961ac83cb07f139c67178e70801f003c00483ab1e4a029283bc07700f6124a83ac37b07b2112c1a55073801202927cecf9d01f141c633d8679069d353602483111a990a4614881f4a0df08ec2d2429d82260a4c14e8640a0db17f42bd506b862a0cb422787ff069619e41fe84889e8704d47a14095812a025c2e8506986f6051c226848a9f9b11e47e682c4a0cf156c1975065879e02d2733c3791ccd3cf61148f3ca0c70f3405a506180f2020405580270659410e01a9042988f0c442b583409147034c05446f78076036c04142538dee094a411c5e10d49094e129882311451bde37b825287a30f448308c470996131c50b4c47a0c228e42668c46a0c312e425884b51425417e27b849ca0bb03ac1438106814f09240534f41885a3d0282dc14d02213dd603d8f74a0b308540e881e8a0af08ec1198560a0ab382c0844e95819a3a52829c41320a317941e1409b813602ea7d2c17b03723e94084504f86da0f946af45ab81ca16aa826c08b016515a614e901082cf15a475081671d51354e6a9817d02ce35026e8c43b1ba1412e3e587d4a09302647de4d9f850a381472582891b3d36260608d88a08f04b4822c0e90235364e6c98e8306be3a4a70cc2891c31410e377870f0211354e6eb81651aa54106063903f8112028a722c5430a923912704c3770661368e0a080f502210a161428da305063662142c285050e382281ec039006e38326c9c36706c639ea0bcd03d02f2059c6c9503d9b46058c6eb503b818e033c6ac4e71923a39c250dca1d0b06286a81cc0350072369a81bc01b00ce02aa81ac091017540561b89014a06737cc0b18dd8a0631fa43bc82dca05f052408b4c4d989e31342c18c4aa05b04744688474a05703dc08a5029817e1bba12bc257037137762a185491bb9409e7b78758a04b008c05550238a9a37ca810c12f0239407e0118112a03b28fc2c18a3ca03718bc31d85450a8e118422f83d90699404e1bf85a49d1f3a3c8098dfa9d1f146428a8e8ea033150c2a4823503e9405e2a18547066140562a2854708960d3a41ac8351072020a418c8311066020a809c5111bf1403601e900ca023052c08b500f82f605fc69e4db382d236ca74ac63912313a2606f841291b318bc313837d11b1377611981f48da3134c3684dcd9d123a5421d8dcc9b6737740bd817f1b663584806c0f701263ef2805c6270d7540260a384510251401e0a3845106e2123a802c31506611e2e3c587b4a0070e541f6500188aa11643204fff845a083279ec1d303e12c5676a8f3904923cf253dca7b162a078c5724ffd8c0a18042e84ff9872212827f7c535039a073c7f185a11fcb184418686a09fc73e0404185a30d4135d61c683ff1ae93f7636389c49fb300a40fa4fd78bf2164c3044fd39fa61a8424284870c273f9c308c6130b7218427e9c4110a4a103c7c086a09fa3179420586088feb14f43fa489b8c72226a7c9c5451f253f261c887529f8b139c5a44fab872a0f9a7d4c4e71af126be4e386b98d7226562f186c08d733f0c32e89c10a76195c4e2865f135e26e43148f8505c21ae47d58fa9132a26cc2ec823f03c63f143e487450aa209342c0858304c21db44e14fc58d5a3e147b786f305ba106420b8157137a26ec273849e9f87178c35d4fbb8b1e17e43044fb9838a11fc29a4fab8cca27227d4c2f7135e09c44d84fa3846a07e27cfc37906653e167c28f9e9f430bdc35f4f859f42271c2f38f848d3f164434f4fa18c9a26e27b2c59b1ec93e7e4e0865113713e167c28de1135d3e6611f82d69f1717ac6f04f858caa26e27bdc23f13293de60e982089eef0c841e14f6d8c660a827b2c2cb0d413d8e0a6848a8ecf1d4410087dd0ece0ad27abc5a30032020a080c59306a103fe07f81011ea53b0e761832c9ea71a4c3488640824700a40118123083d3d3e19f87098f361c227a6c0e902150f162dc85c7077d0ef61e285bf077912a606784a907f13d2e0a481108aaf00cc06586da8767155c1d9832e9e8b053c06a8e3e8c07180c2ff85d09e8703ac0b181089e833e4423a4f318536044a797c79b0e3d0fbe0818287085e0a945b643e987d20fba792c3270f1e1bf2791c11b001a080a78cc37306a13c262dc85c707813c1e3c787129dcb054424843af875e0edc2e84ec987ba02ea3c1cfdb0f053b0e24583fd06953a5e01681f29d2303a40844e8b83ae07d22acc55903e93a06348844f091d39c60838009014539ae07b81109ccf156c198445787b2)) (q (ReplayFast.packedGroup 6 0xb843604c9d8c8e32727bec9951a720b8452f8f7d13494686267911787fe445a7d0c65f1f41467e139828e8f9f078c6f287cf051d2fde2648bf6a33b17ec1ff8473200a0eea813c273047e078c16e9027051d466e43a88150dd946662ec919784e60b8c7cc81e321dd3df6139823f0cca1aa429d8f7ca32b197c35f51939ede1f228c8c58f0c1517de2fb83830fd5454e1c49152a217108c885849ca31f160c6f2518d8c8e105c23586691cda1ff28c5d0fd224e183a8c3c395230d462650c832514bd461e27b84a0a30b13d45a451839eb618747a8518189922992408c8110e8945fe0ab8f5e8e9b14f42f882010e9945f61928b88a2f73e7c19983750c1145e629d879ea2ef08042b848758d5a3d6c43a447387fe11cc89e517586ee124a8b9c37308b9450e29e838922851fde0ac87f6a22b0ffc88a48758c3a21d28b8c58f0c1944f62f283ff227945be1ff838d077d363e0ef865d1b1d234e469811c8307060c7584f77813e3dda8b6c3770665323e36b812d191d45ae020803f0acd45a620585e507220f028b3c4c70996288a333c53d0ccd3da67b4856088e7228c1f5447188e211cc44d5165898e12c463251638b9619028b0cd230c81457e32686a7082e1d3a30ec5b30c3a0b5a8aec3950941456e25884cb14b9456608288caa2af105c52843f986ce0fe28aac6790af1454e2fb87e88e831d04396515184061d0438d472f8e5e07a28a7cfed0371095e04480c702ca095a8a6c5e91ed51d3e29e874ea2971d0c36e4885805600b4442514989d612828a3c53d0bde1fa28a2c41d0c81450e2f787eaa28313ac211513f89d63fe42118f709b3b3674379474f8ce61ff22b7c2590e9e15ba896c38d225944f61c683c09f1b17947c6513ba12e158a89cc67d0ed544de05085df049d44d62ef87e8a267052c735513184022e5a897c389093544b61fe83eca257123c29743b187620ee42e85129812a02aa893c0dd015d44962dc85c70775448e33c857aa243025462f457f8cb216442bf85658ac215941b683150bd20cb21a3c051068e00ba88fc0df12bd447626484b318c942460159090a2371aac20c8874a23319943378cb2a22f17942fd838d0fb20f9c4519005077d44561c685e50fb2228c1e05113812602b23b2c24104ea080415882591f5a1d927b6c6231ed944465208c4f01422aea5dfc6650ce22efa887c58104c218422a8c5d50c961542886c49f09421094885c399005d108e2118397093944262fd84e907d940c63569030a20f160c3a84fa9883a3ea2553c5d70bb22a9a3f9c6c10b7e1fca37fc40f0dfd3e6613982e31f3143be32987790eee18b43ad85510d120a2a7e6c13f1f993d5e2d08f569a0704d468141018a4a0402193c361064d35361ab8d4c853b052c14e4fa5826a3e92761c36f1d850c76028831ca1db0d94877508f86d243b2726c0f1211d048e03881228ecf19d43b34c9586ea3932409cc951025441613a8f98a1f30d6c87c410d826e04320a1c04d0285417609b905ca0c7031483140a78192029a832c0c520c9311e1b18c46a0d70dec83550cf898a433a70cc2151c313d1611d8f449f7313bc7dc4e5386f2394a740c37f1d010c4e29f831288a7051c22950f386e643ca878c23521e10ece1be83b287b70dcc1ed4559846a1562840c15121010a461198290a0d3149483450a38476428a833c37920cd428611790a0a0bf0e5482f504182ca4102798c14b1e611fd62f787f49f7717847dd445786de115a881c23103e51fbe33687ee8eeb04b43ba46b78cda1ada880c22b04193ec63568fb0914702444514f7984523de286fc1491cd5026e06b809aa00b0db4802503581a640d26afc377202d16f61b68d5e87af0dbc1eb408d8b7a023254ec03f1539348e13e90de8ba7174c8808cc5156e17746918ccaa203176455b50ff86fe124a7f4c2371fd10cbe19780270155114e22981288ad3052c2b45091865a424419850fd81be02ba87dc37b091d15a62b49078a1f310dc1e5833ea1ef011409986389b9f07c46e781f2a1eb19642b050f38aee0d3271dc3791c7543c62ad81f4a1df14141e783f8a1db089c09f8638a1d7429408850e981ba257a3d1c7a307f10436143810c9a0710c47d2444b9a0a1b1c681410187b2112c0808490a1cf1a5c187402180420cc200ac14d002a044218bc31706591cbe39b872ea1cb42fc5298a39097a296a871c67b08c943861da90968b5708e42d545738736425a1edc57307b60d32843c0df210d437e13d802e9ff717ec1c685e50ba13dfe813828c8287050c7bf478b84ea0ad47fd82d6864f1e2c19350dd8cae207a86dc6290c621a7286cc36f069924660608918a1af1ac41db809312a6025286ac5930d4143361758a0681f705240888e6b01f6128a861c0db12bd43060e590c1217f42fc25384ad0956290a860c1cb2186430465cca531972132c68150c18396433486090d3a19e28ec868c4c71431433e26684cb189143360e58a65199613248608c6aa187430c26184c5097e33048608c50a19702a41de50c58bf215e2861d0c3097a431452d50c98946064424e50c7867a160c3d650c5897a12ec8608a20900f13d440350c39472290c2608a1321830e44860504581d24112860c18f033a128285fd0bf14ca12c451d50bf897212cc66550bd86be0c441e590849d2304b474850bb8dde) (ReplayFast.packedGroup 6 0x2e2c4f047f183961a0418784eb0ecb20240a985308c0b0b245748a930c0a09ac273841d0cd6191c3408913056e0b543f88764922709847d484e7083a19ac323876512262e2e5ad8a8f0bbe028411f8cdf17111d96130866b13c23a5c4e382bb08fe04942fa876508be19f4538491385762a043f881168c0b0b245748a930d0218140e68cef05aa08ec409c80b0e9b16fc2e3860a8c0b2a4c5748fa9059219ac3238681061e0adc302874d0fe20b5411d822d2272204c3bb8a8f17161f9454147f189ce107413a807f08fe049422e845f0cfa1fc40ab88130eee3ec416c82e515d5204e13a875b0ec60ac489d913115d51d3613a8b8905d21ddc3ad8deb09922d6a302c9c71356278413a8b8923321de43bb8a6b1fb61d8c8d88601a37e29c22bec07900ee0b52164cae915261a04302891309d6072c59f82c9155613244d542c98d02072c275880904c21a0427581cb167e36d420b823f04ea1aa43358647059215f48db82e90ef21ddc2d38749231a1ff4127814d1bda05dc6d0457d80fe09846da823f0d52271c51085df1026053414f8f79228214cc20286070c0228cc1a583830afa1d3453848138a6a10143038a3309c6204a6dac23f149e36d462d4bf78dce44da59fcd79101214c4314863f167d244e549868119de0b2427581cb101314c487d85328c0b2ba4549841d09ce3ea44048913039609ac446888b0c0a2fda489cfa909ce107413589130c0b0b243024913839608fc1308e97236e0ba43bc8749226e244c4888bf69d2f072c434886b17ed181603f847f024a3ee422f845d080a181c30286230cfa3db484b8f6b1d2e0d326dac5df014246dc66fc2e90dce093a404ca931f52139c13a8cef056e0b241638cdf039619ac3238a83111a222c55586ff0c2214d42c084671b6a1a3c56d88090bf24644316880515ad337e5498cef056e3ea427382750cd6191c0e58e99236e1ddc3e684c91226244437f86110a6a160466f4e998cd6191c434886b1442271c37f86110a6a16042338db50d1e29c440485f9232218b44028a6a9caf17cc5854cef83960c3a574cae919471b1c6104baf9f4e0c3a574cbaf0d8e2ba2636c40b0c212e162fc857c95d32e1415d82750c8e2c9c5748a5a975f2a4c36386a9175e296c411cce5164e412c29d853d1a0e342c2f086610b1e208c2b085f91ed63de42de857c8f0714f43c18750975f072c4ad895909de2c9c651830f175e0b246364ca389de2fdc23f8530975f256c4ac866b0c8e0c3c5d782b705920b1c63186ff0bca14d430784670bf21a3c68588091fb61d42636c2c70b021bfc3084bf784d61bfc2778fb90a6a11ec7f34baf92b625643358647061e0adc16482c70dfe14d430884670d1e20243168fdb100a1d44683858f1a152e86205853297172a3c17289aa971346dc7cc89e096ff132c26389fc967f0b240a682a2964705040944a938c8e112c5bf82e116460bdc5d089f115262cfc7cc810504e61ddc3ad828f03c634e45e94b7f9646112c5bb8baf099227c2591c44b23512a0615d810505ca3c2a52fc38d2339112e52f844b15012ba608282e51efe1f92540ca670966341252fc44b185609d42258a671502297c2f386471bc23e0c1708b9115a60aec0828f7f1f312a0654085e314bd2a0652f844b0c8e2a046158b2f1a2e1ab429d904b19de469463685d7064a3a646518d1b0f92153c2c089950bf21efa540c44b14cd297e2258a670ed7132c68f444b8896191c2f18de10ed6297c13a8a8115d20aec1728105051a1d647b787e51b2e05645914ae989662dfa540c44b0bc637843238a5313b210647be4a5f8ed6281c2598c188ed7191c3b58a5f04ea2ba415d82e5020a0a343ac8f6f236e2a02574c2750896178c72b8de116aa2ba41208bf70ec63edc5c491b123722e2c3bc85f90e92182c1308a8b05d244da5fbc5e31bc21ddc8db8a8a9713160432387c50ec63edc40291b11712163c5c54a5f8ed6112c2f18e5717ed1dae22585e31cae191c50389bf143209d48d687790eee18b47ed87630ed646c42c08a61100a163c52f51ad8bc637848d6476b8bc637844ec82bb0cd61d8c7db82b1236207ec53085f90ed6182c31182fd0d7d46e68db844b0bc6378454551ad93b23e644d24e57903e0e443148579034e128a2bcd1b90d75112e8e1844b0d8e12bc635444ba3861aa4340844b0d8e30a46358275165a09042fa8e57100e46b42df83810b8e3ec43bc87771fb61d8c8d88d190af2345429d85d70fd1470e85f86a908961b1c6148b2d234a395e5328681091233b42358e572095470615d913b820a0b94146504b848209d43358647082e1ff43bb8fb102ea0b5a74cd1072096327272bc53b1a2a14f468c85f92322163c1808e990d12395a2bcc67d0af2163c89d51bf8bf246428dec96d0d8e25a28ddc75b051545fe11b8f9aa2771dac7bc913a99473dbc5978ca322fe3ec28dcc629093946de174910495031f9454051b584021ddc3b182b0a367041481351a384da360a0dec27509c2468a0ddc1bb00ae06f27e5c3ff1f9515e633e84f5083a119422d8579024a43fa8d4d1a917ad46c633582010ea21a2415851af9f62252c3a851ad82ae46128c8c5e1232146ae1be841299471ab46518b2f048217da8d4c6c717b1469e356823f226946961c88806a26b0e0c89a51a3883217cc376881510ea)))) (q (q (ReplayFast.packedGroup 6 0x9d452186470592106424a8875102a072c0de828d880a13c4299427f8d8e13b413f89d51fbe2074335839d09660a321cec4ed0d8e1b2c08c82c9198109fe36584ed0232125416486c70cd609fc7d48cb5163217d41208fb31fbe207455586ed190e133c88a427f8d8e13b43658119092a0b243358abd18a21ab411f910504fe177c30280a10ef2321c1308749072a13a42fd84051eb244241f381df1146425c58a8d511da23b3c361839d0fd10a366608b19084e323464384cf051913b608c899485b313ac3f941198d96046212dcfdf103a1dec371841b09be1bb42d7849a837b28cc2138a5a823304640de82e10cd61b1c6658abd220a3f7c40e825b1982109c64382b389e20a362028a8084b70b840de86c702322af488287791fb6290c335827f190e17ec2748405072a0f9c19a825b0c8a1a0c66886b71f76335212dc1190d8e06f433582e1157a290c13f8c87080a17ec2749003220a1ddc3e687791f5a08fc14680b1080a072c29a8b1908ce17d412d910f0d1d0a363638119037a17ec1ca83e7066a0b8455e91050ef23f6c3bb866b04ea1ab434486b719aa3eec668853b0ffa105424e427fa20a3f7c40e87790be62aac65a8fa918a2469c302853b0a7a098466891bf19a907ee2f187fa823304643218fc2823306f436582f703f604645b58ab70ba61d8208cc1bd05c219ac13a85e302322ad44d0815905b23f7c40e8427051a2aba08cc66b037a169c30d82bb0bc6105417b86af05c21a0413a91050eee3f7c2d6875b0ec61f3440e828b0566077c08c86670836109c41185430cba15842b3881f0b02163c2ce90970d1e0cb4233802b005a09fc320867f08ba133c27686ed0bda320a411c27505c244142d685e3037a208c51e8cb10ff613b4130830b1926181462546679a7232ea30dc5e305ee0b844e98a8916d2441420d8fdf16ce207430d87fb09da09841858c930c0a2d3a2d3c1bd0d960bdc3338b6b0cd60b8413a85a70d9606f455b8761a32e229a333c5e3051a0b8413a866b10ea205417b81bd0c36199c2138d391045199e33582e104ea169c0de86ad156a44148cb87771976199c17e91bf1979186e5af842716d107ee0fd84150c360bdc36581bd05c209d43b08b6b156e44142d688a79a7233123b0c5e305ee06f417082751ec234e43b088230be6229c55c84eb0f7e15e46bc815707022a9c16c903121de090453d48a78be606f4170866b04ea44142d687791fbe469c40e8c4b15563ea465847618d5a2a245af823f220a17cc3bc9135169e18060e582b189d62e820fdc2f70d9606f417082750d5a178c0fd8b6b156e44142d68777198a199c17e91bf198d07ee17082750cd621d440a876105ee06f43568d3922821aec314862b1ec2180415d82b103f6208c2f986ed099e1efc2bc81570b9e0b643bb875b0ffa0a2c29d81df125a24bc0ee8f70904706f41708275155e32042d691048c0309d43568a8916da45e488245ad83c6176487741bd837a1b2c22543478bf63f2a0dec1bd068e0b8432386c70cd609d4356882314b626ac3008419220a20543bb87fd0cce14ec2d68a7114d61bb47dd84e1080a28ca411c1bd068e0b8445384b30cd61b1c4ea89d10eee1d8c3bc8fdb04ea1ab44118b2709da46c46858d750992318a4eacd97220a056456549d189663f7c40e8c9b0be61bb426781cb0a66268e20583d0914f06f417c460184ea3d6c43a91050832268a213c5f309c21bb20dec5e3037a0a3617e87fa837b178c17b83470c8e0b8433582750d5a229c30091050eee1d6c3e689d105760a3414581df03c606f432e881f0ac216042c7868f084e199c50e84af14ad06f651681bd14a927464e881bd13ad229e170834705ee229c6cb91051f6605641208a7e914f34e42f186470cd609d435687771fbe1d6c40e87f1114e102c4ea853b0ffa10645b085f30dda133c540c1cb0a6527565c081bd16c5229e13a86ad114e1ff420c84c916a5229e29d8b81095e2d5a300c9a3037a267a1a3c6c7068e18023dfc49f094218a4453434784ea0b8417b89d51f8a055c16c87770f9a1de4316880b0732171c2e78fa909ce178c35d86291ec218ac31191411a72072c0ae853108ce11ec1a38a810b021efa540c6470cd61a3c15d89cf100a276a1a3c27505c2055c16c87770eb61fc417e81a10c1611948798fa3069a07741a384c9117127562f186bb0c523d843158d390c8e19ac34082750d5a13ac0e585791af2127c40485cf02ae057403e807100d20b6488581f90eee3f7c0ee8763103a07ec15882bb150227542648b509503105c3fe853b0b5a2a045b14aab8be62a0627186ec8c03180417084eb03962e8454084050a652a0633586471502205413a891315561bb45c484e315d12e262648c4295d3132462d4aab949e28cc20b84e323352a0613a8f5b10ea441420b8ac48fe3191c13a91c08c0b08fc5fb91b68c033ea417086ad05fa181448987f1138e28844d58a33048244143bc91350a7614f43008a6a922717d472b47f19f5209d435684c915562c0c11f91b70ef21ddc7ed8763236231cc2fc919118de14ec2ec87e90702202a302c395080a3d7c0d1910885931b1c5748a93059218140e587f104c213ac5d0912712260c0415d866b0c8e2e2454082e520563b2c78f81651e2d2e2613a86a9149e26ac20b8b8905c61ddc72487fc9227) (q (ReplayFast.packedGroup 6 0x2c45dc4b2b95d2093a556c46f152520062ec880095433ea4501465b8d8e093e5a7824f0d92196a406c4bd19b5093e127865b8cb6336c5568b4e849f196c127880d15422f545b68c9f0cc22cac2fa91a117012db632d824f101a2a842f98b6d17aa2e0633886ec96db196c127880d154218a426784e11af23402550cb4f0cb62a845b18c85099628c25b1c66109e2445a550c629154e2d3c32d8aa1084e32fc2658a5895432d3c32d8671179e12c45df480d969e196c59f424f90322d8c2768b4f0baa1a9c330865b0c8618a45508b3f0bca102c1c78a5f013e093c25884cb14b23ea47b3895f00f601dc0e7848f0a6d093e2f287490c5a14ec55d8c85162e200411e8381049e0eec1308321101a184259fcb3f148213346274aa1969e196c5b689a905da2a825b6cb4f0cb60bac17a8a0c96c72d3c32d8b579992132c5314b4f8cbe196c697865b0cbe2d3c61b4b538b4a18425a8c6290c4613bc2324b4f8cbe196c5f4865f0cb633643148b4f19522d4420c905f1a1d2d4613a86710cbe196c59b86a909da14ec32186290ffa1ddc7d881571c8e343c0ac8a74969f09d433886a90cbe196c66c84ed0a76190c5a78cf7082e33fc3eb4b4f8ce2197c32d8b370bea33642768643169e1bb421384db1a1e34747d48c75099229d25a7c2750ce214ec40c88151eb6446c7d88d0f02ae1d4c1c0839104ba31d230cc6a90be60e0c3f487791032186416b479f8d5209d43cf8fb2967f131c2658a1e962b0bb453b4aad899629da276c4ed0cc22ab432d8a690996333a556caad0cc213b43638cd2955b13b433086c7155913b6330865f1a52198432d865f1a4e33442768ae98d962a4a276c65f0cc2196c6938cd1185a13b45ef4aad97c204646174a8986e20d3a540cf570d3529fe1be90549417282c60e8a891819282e53f8c25150224bc5fc8a0b09923032555cf7508292a066198a81181a2aac2588c1c9557303427581cb1742131c5fc4aa789d635e2544c4b3141529fe53f8c33186a1b2c50e8c309503309453fc6c9186929ee012802902c115ee2fe86230c4a15ec7c98a558456076410447198e321cfc7914a2d810e02ca50ec5e313ab195c35d49d19d72061477b49cf871a0ffc1dd48758bc246fc2c78f689047179443a48098bb2463a355c6ab228520163588f8c8fe30314876412380d2048a1cec5e107391f5e3378aaa8aab19442aa47738bca45ba3b2c65110091d862ec8de48523012c7a241d783ae0a421f7c2b707dd16d61638760889717646f281e30fad0ac62f2860a8233046415880b122cd046605884ed0896046441145ad85d22b8a08cc119097e112a08cc0b10bc637844f189ad05c60aec225846f0c8e19ac13a811914da16b43bb8f988b5b1d6c3e6828b1b1e1a3a08cc0b10bc637844f18119135913b627680b114f20ac42648c7889db13b47d0899505c216b469c82b10c8e02c427587bf02ae13242da46218ee63bfc0c28ec08b5b13b469c80b104ea29b44f189ad0b5a08fc275862105b91d6613a91b50b3918860ab87be89db0ac405884ed18ca132452e44ed895e0ac4058911d144510561bd8412877b09047bd42b1856210521c7c40b07820ef4784838f213a3f4220ac415016218843b2844b09da29e417287f10eb23dbc2ce8b3a89db105415d8647016219ac13a86ad097e29748d2915709d91d9631084150576191c058866b0d0209d435681cb139e29e468881050fe23ea4275875910121d9467d8531029a105c6ce49cf882a02c44978d391a120464566492f89d6229a276cd3909da2652310c6ad082a19ac25984190576191c058827514f22ddc69c84ed85c229b44d6853b09d9105631084150162132c4f148a7872217ac2bc4621914e105432380b10cd609d43568b9f170e2ddc8d2881f1a720b845be8629172a105c7b3853b02ae18847ef87e3047e2a42453c415016212cc4f148758816183a20ac41505631b3454980b103960ac48ad47bd85d626b22d9c7bd0f821ff47ef85b305b9105620a844b01623e2c411c4bf14f110567c58647016219ac34082750d5a29e44c88993039612cc6888fa909d644fc7fc8d79167e2024298876504f6055c314841505c205341528ae303da08fc69491790fc51eee10086e08ef70ffc1f34761846a0a7a3afc75f0992131c4f0475f939e132c5ad46dd8dba12bc26489d68dbb2d4c25989ce8d871b0c26584c714291b0e5748a4e8d070b8c571467f99ca12cc527466784620c3a322c1572291179e2f3916a8c37163c2b146058dce3d622e9c077082516d66388aad23662d722d7c08b0e45169e3ce86dc8b3b09d444144ed83c61d7a13fcf5b0f7609fa24dc5f322690e762fc9170859304cc81642b5808e011415a427f8b6a126a12ec53b0bae06f635685f504821fa208cc64504ea0aec0f18f9905c646ec3bb40b189da1b1c36580b10896332a058c4ed0d8e09fc08c82c9081617944e381bd0bf6082c35282610b0213c489680b104ba445c2c78a70837b09042fa86c709da296c33582750d5a06f45198819102e20541c48fdb0ec646c45388fbb14d626ac29d85d91ea10b2636384ed04fe046452d8a21095e290a08cc27f09da1b1c3658119092a0b24521427f84fe0ba427686c70b3a0e742598abc8b3b09fc17484ed0d8e1b2c08c849505922af213fc27f09da1b1c36581190cd6) (ReplayFast.packedGroup 6 0x189c0ff85810d3615144a68119055d2b4e505820115f525e66f589ac929b34ac5f58201167107fe0ff85c30b760c04305482d9bee378c2b58dfe90430d8c1b48e7c8ed715142a48ffe8d9f1b3c5228a79097a299a367c6cf0ed63332367c4c5089712fc66e4435869a39e2157c5430a8a32f466941ff889613f472386970d0215142a4823b041a16042dd86271722181c0ff82d304da352456941ff8c5e170c2e5863b0a861514026804b00a220b44728979130e0fac2308925129a0cf469a8e851c5636147438dc506ca07fc062843521ee0abc410864b0d9d345e66b820117852e4672385a108961a5c2a28549047608342e185bb0c1e1fec1b98b910a8a013447289871162406c100894d1c6236dc21d8e2a9723391c16585a10896170c2dd860f082215142a4823b041a3e6c7c088e3130622bc49e82011926366a569c6bd1ead112e72386970b020adc2a185bb0c4e0b2c17d830320321af474c8ddf1a2e2f645c88d1f15a609c432982f10895377e72382cb20320c0c34b85450a9208ec10685431d7238546ef82011d2e2cca75cc54317c2391c34b82cb060640645a28ddf03c62a6274cc5430a8a349468d8b9915ba078c6ef487b847618bc313887b1a25385671885211bc5377e70a85211bbd3a5e5768e5783c62a12723c23b1906170c2dd83010c1d37ae6f58c3b05ea28426f5c2eb05d229e26f2c74b04a136d63b091931f31367606e8d97a0f602a26c7c37f1af1361e11d8c829af308e45c54cc98a8615146648ad89aeb16ec2e18608875335541d48e7a9a93170c2dd83070c1d32c64638cb1173d231e46382f105d62d32693c37f171534762a285492201344e2e185bb0c1d340631786270d3909a611180cd04d133fe2a2854708a20d3a66fc4bd0982314a667c5c30b76182a386c2f10e193326570858315b932f666b858319b532ee8118dde996334a40f18ae2851709cc173828a921b08bc48643738a8a151c1b94ca38a8615248814c9f84e6194c11f81e3116e25241454c9d81fa4122631cc6314c5324e8ac886c99070df45c54b95973a2e542c18b9898e3124c87f8c6f86f61842634c6cb15261b1c6654c6395263332625c37b1fe1093e12790bf21ca12fc6604c359526298a619c5a10b46020a618c6230c522fe2616c41d1af1309e0368069091530962fd805100960e347ea43e786e20dec1f34c1d88463dc488647db8b2645523d7c41b0fb61ebc2898442981b00fc841434b86e24024228802b0695300e116820897f30134028846492c3258405a4bf78ea2282a5dcc2ad040d2e3602890ac96af0ba46c345b18be2096212dc66f04b50b7e0508ed484ff137c20d825b04fe0b7c40a85b10dd92b3e20d912e94c72d5c68e8bf7103e2ee46808bf716ae34745318c270c52190c0de865d1ece2e346898cc902ae0b940829027159d2fde5318c69099233225f4c36f069d2e063398b8097ab3dbc2ce4399837a1ac42e5839922c11296358916309492f3e33686ec8eb319d43ac4bbf9f323d743eb4bb9999212cc5314b8b8a8a150c2d247a585d6441212cc59d04021e9412c4b89846a07ca5c0c5ef1f690c7e1cb831e96db024c017461f8d62451230bc61f0c2e1df44014b63837a00fc01e82a487bf134c1ef42a7837a0a842b482a6954f0cf45db4a5f8bde431a3bdc38d0ef5197e5e58119182d161e19185870a9d093e26290e4837b297c0de865f19ba093c5b18c530d9a3334522862909722a9c6614b63837a297c52281bd0cbe297c2668cdc86e70dcc1a648018a762002595c1d504852be62f2840b07220eea52fc24f14be2a4c36681bd0cbe2fb432f81bd049e046461d4a5f837a197c57c8bed14be18a455381bd22b52be61278119037a197c61d84cb1421297e2638a5e95d316fc2e3860894bf06f4629824f17fa196e08c8bb2837b093c5b6865b0c5206f42678d790d8e197c52f8bfb0992283a52fc1bd0cb618a42678d7916da093c32f80b113f213245d847cd89b2305a32dc24f0d8e093c5b681bd0f9a135454984e10cb602c432f82b3176d1f36127865b0162197c5e8465b837a093c32f865b0396328c27086c7051a300a347cc0901622ef20dec24f0d8e06f2330c251019209320dec1bd0cbe2cac12744ed81622f0219ac5e514bd06f619a824f15d206f4127865f0c522a9c222cbd10162308219ac335049e2ba40de824f0cbe2d8c1a4cbb70162300a19ac495037a093c32f83352182129c549840b0a6613bc33f433589da093c23584190be6431c0de86610cbe189c31284b3094e2a4c53885f90bca208c890838e855712ec25f8a20837b093c363824f0cbe06f457a80b115f106f65b6865b049e1994276853b0cbe18a42fa82ab01622ec437685d7095e20645e881bd09d60e0424e42ab96da0d2420b824f08d617d433286a909da14ec32f86430c462e8c3768819102e2e243d587cd0ffa11146a482ab066a1a3c2c090c514150d2632f84ed049e2db45c08c170cbe13b41278b6d0cca17d4376881917120d246194b899fb618b48838c9d17610d265b6865f17f6093c33285f50dda206431686a909da14ec32f87650b020d245518c03047a126a5c0c5f50cca14ec0588bb117961bb42eb88190c5a06f464e876507062f942c08349176d2db6127865f0d8e2cae5e080b11821196e595824f0cbe196c3658cca969f))) (q (q (ReplayFast.packedGroup 6 0x151c21c84411cfa2a2473c42c3808e086c3744203861a37ca001cda71a3a38a431e85450c4e0adc0018ca304023834152828713b9000e34280030aa2129410c85430a920b0c3b4873b040607448818e0c8aa304ec0988df31b860dce07a8f4a8007000c10c80470a8615241568dc30aa206a40d08df31b023764881813b11f2413481e8daa850735541918d8080071a1415b862f0a86151431384a5124a370c15680031d061a6c5ee858517c5000e15b8685124a370c15684a500be016c1aa862f0b86172c3138d790d3a181c0a68e7b05060d641408e7900060dcc80a8df4924b0d5401e862f0c4e01340a087bd1d0635e42d5894d0d391a1615b862f0c4e328c34282ad1b8624941aa87bd1d0635e434e8607129b33fc73d83591cf124966518685055a370c1828df311f2369c7068287026e40e410c80470dde1dbc47ec4a5058923e606088b183523602407c5831d051ef61aa882106ba1c3667f8e788d0b369c09b82191c1a074414382030e761da415f42838432391470681d104061cec3b486851be60a0c3868da7026e0afa386ce451c1a1a146f9828304320744101873b0ed225746e18131094a0b02342ce7b019e04ec70681d1207a086402382030e761da436d8d930b520b0a141c2811c8a3834141830b1cbd129625285a98d0235e41bf868b1cf9000e73d8219008e0b043b4876f0e76080c00181d10dde38346c98359007e08c47c48e788aa30ab40ca8dc2894b1a2474143238122317a18ec31d1cf10af606080cd1ae509a61178c8284b3150c2a2807504b216920ffc62f0c4e1a6c34e814d186505e62a1817917c207fc317862704d20af434d85810646129417b8a99168a36d45d244a582f209a415e81ff0c5e189c34e869b11c623942e185bb17da183c2d185a917b212f45e143238c5e189c0ff869b0d3a23942dd86bd061e05442e185bb0c1e038c7ab42bd84d2150c0bc8be103fe170c31e85bb0c4e0af435e8bed0c16183c641823505422a643868b44857b05e45f582690b8616ec30782bd17da1b345ec840b1766131c5e142bd8a8605e45f082f715322d148cc8ba484d305e417e88e311ca07fc317863d0a86152431382690d361a7411c85a104da020c0f9814d0542367c5a242698c4e16ec35e8bed0a8a2f9c2a18be103fe18f42a48beb0b060af41358a9903e60bc41508b44813300f42a48547013203dc01742598b7600620bcc25902f22cec1348b2f098a2722134c259139209640bc8b3b115e22c42a484b9099a2ca489f8b0483eb30cc667417982f20bdc12c81ff0a8615240fb82691c0a07d472b8b3284d309640fa82bb03fe18bc2a18b3315f62a1459c8db50b02203a0fac25915d905e612c83230aa207fc72582690c5e18ec31e862703ea36fc0bc8b63054603d40d08195035206b47de8dd7094a37bc6be8085027603040598afb16523fac0ac8727036d05e60bc8aec850b18f4106c5430a92189c88182a083eb05e40ff8e4b0c5e18f42a185450a92189c1568e25041a3e1c11782a11cee1a6c5ca41798a8a15240bc82111c4905e60ff8e4b05720a042a18549055a36fc342817900fa05040fa82848d0b0a040ff8e4b0a8615142a4854701ea0a1480c81f51cee02042b58e65024e0d3a0bcc1a1032a06a46eb8def1afa03048268feb0e4e06dc089817884d3013402782688d07231c61d8683173d154612c86270b76154457d82ed05d21af4571455194221ef431385bb0d7a29e2191c545166a096612c85450a9208440ff863d0b76189c569832305fa1af47128c3b19460a8446343238a8a152410881ff15a6387c2e185bb1c36154417f8de3064630e415d8b4d1bc230ec50886cd185613344118bfc864715142a4821103fe2b4c70f813b0446282c2a18c2f0c5e16ec313869b0b021d443ea87cb064630ec6f08aa50ec22d32191c8fd11f2192c2ea854f0a363a541918c128aa323fc0ff862f0b76189c35e8cef061e30ec61581c3038e1b345408c38855f4034033895e84d336fc1568e2484b30abc13a85450a9208440ff854304b20b8444187790c5a3f6c3a88981130a34943428d2d0c9617542a882690a9e387c17f8de30276146c66b821f05fa0c8c74a8e1a8d0b16ec6f0868484d315144c189870a92151c1348f7112a509a62a28d0d0962345a12cc62f0c4e07fc134869b0d3a0dfc2a28549042216ec35e825919de0c3c0a88199038e067449282011a5a346c2628a72924b170c2e58b911ade38cc01f8c0d046a38ac1f8808307a6249212cc6270b761af40ff82af048215142a482110c7a150c1308ca305421a142f8820104b232c470046858a8615146928add1b6a2e6215ece4b1cee1a2c6bc837f1cdd09a62a28269129a046468b4269855e15142a4821103fe38dc70f8b15023219ac342868b05760af4718837f1af22e2c11a82691f422dca134c5450a9208447008e1b03fe387c157824104ea1ab429c8b9105c20bfc441878b1bc61de43bb8fdb0ffa1d445398269098a34b2134c0f3019a170c2dd860f0a8a06fc393872d0e2a1d5c68d902104d2208c292843d0492462c6ae4b919c0207fc31e85430c4e38941508cb0962b151415785bb0c4e34ac3a887d51eb6167417086bd162a34ba157c5450a9208440ff862f0b8616ec31385810d36182c66482af1c3e1a2417e86bd1c4a0bac69742af8c5e) (ReplayFast.packedGroup 6 0x369c6d182a9063a370c73e825909fa172c7a58111022a37cc03f901b001a39e421d810d1bb2128c0788169148e0b2425784b1142a3e2c33f410d9cfa000c6d38da31b860aa4088807f2036003473c843b0296393c0868f4b1be60c74099804504b213f407682831b0228dc42780c102890aa607d853704b103ee2dd85cb0776000c6d3862701f61aec1e842898c5e18ec026805108c1096612c8df30a36000c6d381390c76172c2518289007a15242a388571ee1096600182591b4d0a2609c85cb0c76128c14190c91be50a0e0018da702fe0abc6aa42598272172c07d42478d9607de5498a3a83cb1b2c3638a648287150c2a28a1a827304e42dd86270d7642fa09cc1031972093c081c5bb201503be281817f025e06e2076c04b0131028e73c800d8a8a151c5f4400788ea2ab423b4003800e000c006817b1be500360038003031e37640b682ff1cbd001e09c8e4f0446087c2a84003814604e472781370006370c074800d020e0a0c003400d8272050c727400781d2011473d81391c9e04dc01a85450a8e1c2c38787150dde0d546c983591cf20d3c219811f055a24347144003814639ec09c8e4f026e040c01a863d0a8a189c02680ed01de1dbc3878247000e360402186e90e6a07dc70682a5050e41740838dd901ce00340f281e9049635541248e4113ba000c16085a9101d092e2a4854700762db20fbc0a30b86150c2dd854919462e24306400781de1c3c02681391c9e04dc2a18549000e383401f8c9d1bb203ac083828103ed001e077870f049639040518e7b048e03b402681391c9e04dc01a828720ba041c6ec8007001a3274374803b0e6a355412481e4849704e47278ca31c1a41740cf8dd8848f03140678d81032637ca077c0a3050600d40518e7b01da04e4727813701de1bba0f0cdfd1aa903be0238e290272393c2a180ef05523834143883681df040c31e85450c4e3e1c15240ed86aa0d941ac870d1cf9028e09c80a3020618f431382a301da0bfc6f940ed81da376407581391c9e028c14081030c7a189c1528137020e24743948ca3048d028e0768dd901d604e4727813701de041c48e8729014637cc0f082479c8203340db41e1827203b46ec80eb1c9e04dc07781070e221dc408688fc81470c141238e0d01da376407581391c9e04dc07781070e1e1bec72081e11aaa092405141e19c82091c70680e301da376407581391c9e04dc07781070e221dc4387870b021a0fcc01a85c30a8615144cb883713ba276c87e88a30152092c0f08d81010a435c21080c313ae0e2c4e986ef093210b419b831306d5092e09c8e4f026e42d2123c0ed1bb203ac09c8e4f026e03bc08387110ee2043480c8e830d120b12051c0890192028a077c13901de393a0a1c28101df0a1c0778e0c81db03b40c78df281db03b406680c7048e3902076c1391c9e04dc07681b6821b089c111863481db04e47278137006a34cc29c85430a8a1ca4395891d1f9e03b47068ca31c82088c0778281020e0b1400386810d1218e474183551f2d03be2a1854903ed03b63958fcf0e521cd448e8137006a087c143810d020e0b1415f8007001a03bc076866b0c8e18e40f281e90de617643e485868273161471783f7027239041818df302f603340a185bb0c4e096412582fb0d79096609c8cce8497151411d8c8306fa09647c0876b10c220f471482011065080e292849c8287037c06c8d551b021a1404380a2827304e40bd8202827304e40a18247a1d235520a1c247028616144928e0d061a37cc09a8e7104962602123c0c70405051623890ba82870a046ee8e0d0512260209cc1431be616147178dd9027235540b58145061a39020a2c0c90d0a40fa0a1cdd9027235542c28e2f026a41040a18685060e397a09ccdd901d6091c1fb8585123a04e46f99033026a041c1408ddd1c1a0514458821d044218d672086071d0505161fb85450a8e0d5402d81450c6a3a0c3de835d129a39e438d834d0e0a0f1c1ee8e271b01051606f803b1cfa208418e835b1d06051473c823b1f11091e023876b1c5104e61868e4102721d540a1c0eb0b0a24740b6810705020a246ee8e0c8273053c1fb80df0076161439a8139025a39f46e1837b1f1e050c71482331c1a0c2472f82471c3122c66ec80eb0b0a24746f99033026a041c1408ddd1c1a0a2472f88b1060f0c1c72048b1806a37cc09a80cd206636b21fbc3f71a251d561848e5e8d0b150c2a482490d090fde10188b11b0226146aa80870b0a1dac7148283008e1d5473d8e2f006a04d465181771c1a42c410a86390e561c0c05a83f70371261618385490a86440c7068585123a397c1448c5f01263764075816d020e04d410148b186461dac71485850e6a24947068d55116226061838e5e924b08dc2a1854903e522c61258e18850739ec06880c501960a0c720475586aa24922c2c76b1c521d546e1812d0b0a00d40238717129a1ba418088b11c8125366e185450a8e0d54492831d0c6a3a0c1ae8e79069e10cc3ba463584761a5c641431d86aa18bc31e86350a8a189c73e835b20360c72492c5430a8a249473d47558eaa0c0472047558eaa22c6066894c8eab38a410b88b10eaa099a4a6c3031be522c671483011c820954458492586ca364c73e869720dd23e606781b88d0b390c7064585842a085c2a8ce0d19463902252c4330a8a)) (q (ReplayFast.packedGroup 6 0x237c08c88f4894723c41fb88f48933238c49e898d023223ea238c53b0fd61d1445b4435864a3d52200c6c712690fde32e85e687df00cc0219028875301e403e901f01510e2e70b81bd20f10dae03e8081022e04440de909086a330d451d4323816227e215ec6c9142107e60fc8a0714220af4506865705831b2450742bd83f20af2122c6750f0507e65088245141a195c5078a0103f212c450241f9933609145068323058227fc0de89cd0cae283c500865914120e2c50181e305e20be41b581f90b2616847d18a0b06a20cf479b41f98c2209ac0fc84eb1e710b0632b8a0f1402210441f84050962281427482c0871711f4420883f06d613bc7f74323848a283432b8a0f1402210441f84cf0646280c23e8fef06d7102c5bf4323899e09145068841107e138c4ff84050583072c29a854b0fda1a4c3094245848a1b1c507424fa242208a122c65d141214ec32b8a0d037a2734500824f15262844354899b0bb209142fd85f913fe1ae4505823d0b0620243e487d30bee1aac3fa89fd15422812122c65d1412266c2ec81bd139a078c35485e30a762804160860f0c161fec41184110b023e8c4ff89fd22f602bc3b285f307060c943e48ec51e6609143f542c18cba28244cd85d9037a27340f185e30d820b8450086270c4a0984890838f0d7227f411e87470aa9093e32b824f14190af6503824f8d9628420dac5bb0c4e06d2103c49d07a106d635d90c081db093c85f8cb8801b016c00180c701820af4006903b1a6e181c68e8d611a8e0dac6ab83110ad606d469f80ed1a8203c410382c106863cbc81042c186d6355c2198441087635746ad852506f63d8a103c00d018e06d469f805b2076030469b82bd1a3a351c3038d6106d6355c2b5820700060c4402580bd0c7a15143138d3d055e10ec6ad837b1fd2328c6a782a51a8a0a1c1568b4081db000c1b58d57062203b40d28d3d1aba1104157d0a70ee9081e00185430a8a00fc4b7854d1a8906d6063800d018206a469b400d801a0af419182ae801b0af468e80c1058206d46c5800d1b0a000c15e86071b2215242a191031ada153431785450c4e35bc2b582070d323482103c6070d0e36420dac0c1058200346c28003057a181c6c885490a86440c6b6854d007602f42a2837b036a359c68e8d6f0ad625c47f48d77055a2f6a0dac37b036a000c06082c1001a361418882bd0c0e36442a48543220635b42a6803b00b602f42a2804d028e3fa40418d77045635bc2b58ca503a241a43cc8d8d02f2138c1a141d183a2016c02c87430e6e1e7410390590576162a0dac0c10582003415e85490a86440c6b6803b0b86172c1f881b520d200ec1608549057a150c88180c11ada00340da804d078e361400186071b22153402d80bd0c7a189c6c58403071635bc115876b010635dc0a083ef1ac50e2e00183110a9a311c3c987350f0e41641958281085e25746b141b5878e03046c28003057a181c6c8854d0c5e18ec2a18d6707160dec2008d8b08c210ec67481b514950e2e0608d6700060af43038d910a9a150c2a2838b1b16406c21d8cf10ad634746b7438b8182359c001854d057a016405e85430a8a34746b78c470ad61e644b887431fd239546bb400d80060af430380c1058236442a48543220635b42a680bd00a200341b7833f07b236341d4850f07150ea606082bd0582000c3038d910a92150c8818d6d0a9a0dbc19f83d91b1a33fc6c585091b16000c1d4842f1b46358a1d4c543080a33121c5c03b036618bc2e1863b0a86359c22f8fe91aee34746b782ad17a606c48968e6086d70f7419fc5450a8e436219dc311067d0b0619182bc8237454408d42bd8582228c15e433786ba1bba18ec16521250c4e5388a3f0962295a186ca37147e0cf4512430782f636ba164c04311350b0606680c71a950afe09d8e58855f033c6c442a9998e160c66242839d363744746425993da02c450142578cfe132c2588a46849708ec7cd41e190ce02c441e41bb9b3e20e20a2c7430e0d043624b84410e4503ee19d86d0814b3734051c0a3086e10e46e240a39d0e11046e54091809a03f41254003800602441ba9016813336540c28d428123000c80b83791ae9000e05180911bb2000c83f8da6812302446c080a304b213f404c85270a4a40546f98e7b1cf205a407d9062813302446c080a304b213f42a285471cfe02646f98169014a0dec08683c707a610d2086c0c11c4e03ee7f5810c814b026429982588133028c12c852b01f50246051825909fa000c6d3804b013237640a280911b86029473f85271be604bc0dd8d550752095a0ddc1450b76172c1dd8dfc814b02942dd85cb028a0eec02580031b4e02646ec817303c1029602580031b4e02646ec84970b76172c0a283bb0c76128c6fe83a9142d02460a28e7b0096000c6d380991bb2028c12c84fd007a03d40d58fbd1cfe02140488d55075205cc06580a50dfa1ea47928e7906e233fa0a2c1450352370a0a2c259014614ac6f9804b0006369c04c8dd90a4a39fc0b484fd01e212948108715021b1c9c0dd40a38006369c154810d004603dc6ec80a302d205cc6f98d5501c602a2051ce7d0c76000c6d38da31b860aa405185cb021a03dc2518dd90046096431781451be614a473f845f2165028e219843b0145051612c84fd1c9a02f40638d55081602aa086c63b0006) (ReplayFast.packedGroup 6 0xd5c195423384660a6c7ec8f30873f0d7c01c80cf02761ba21c5c033017e1b6a1c2c56d0abe0f5218ec0130c621a6486d823b1afd0aee09d850f037d0936063831c82d705341c5407580ea347c2618a7880eb13042668a66801f334c0f186530bb209cc11f82e3001e1d843e787c90fa23dbc3a582dd04a205ac522400f80ea0b8c11f827319a6078c32985d9127e3374126828b051e0e14113813705ba1de431687491eaa19841288363030a003a126c5d90b020b8c11f81e30eba18b43a48f55049a09441908261013e0eac62982bb0c22082c63684090b8e103482943858bb2337449f82e3047e09cc0f1865312760a2c1478227026e03ac0b781090e1e3e643bc862d0e923d5433090ae85770b8c11f81e30bb21d7431687491eaa0934128826107560ac462940758b020b8c669807519b632f42f185f90c1609843448c9e80eb0b8c11f82730d5a334c0f185d90cae2f0c03a86630cf619e465b8cd71636167468b85f10ef21ddc3c58fdb0aa210fc2b8407584e61fe45ea8b1a80e7009c015816080e30364764406f8266047201fc01301063fa411c869a807b004c07285ab1fd21a6a018c5e10b3643d200cc013009a227a00bc5e50bf210242ca86088027005c0098498802f004c4578073002e006410481bd059610a4319869b112a00fc00c803d05960a7c170806f0b0200c442f883b00831d444a5859c80630104009803080df004c47d4065847a0ba489b86e70b3901061c28013132100661c282f90031003e00790428033004c15d88cb070a004c00c899100ca20a200cc3850032179402083fb002e01cc104889500de237c449887711ae233c46e86a7047a17c41cf406f8026223c039804107f6004c038806f00ea3fdc039801704122254009803f03c63cb4457820113050aee009898d00260fdc44783850026264417888af00e201bc00b803f00e601d410488e305aa0aec79a8f3b03c608047fb861b13050fde00988ca879309042d8438587ee004c4bb8fa111960f244c6838512d6223c0f18071007a00fc03a893d092611bc6498f048793004c2a543a184022e021c2c385002624f21c2c01310da250c26489148077178c307401387420f2420989110026005c238838107060e1449089590bf61ac401d89730a86178431a403b87920e842098911126e11c419284a30d021b7c1e483a1082624441c18921111600f401d804109fa101436987c310d2072c39880a11d7a3b5c7558135019e06fa251c3c9074212944c4447187420f2444583a10792104c48884a30bae11c445585f50d5208f43f4877911be23d48db886889470e841e48413122222ac445823d0bbe01041d083c912e6178401f85630b02186c4be8471115617d43548f510faa1d4446f449b8bf610142748faa88e314ec29e89730c3625f2209c3c90bca00644a18566880309043fb43c987921004417887d10fe15ac259888088030f2441784c910fd0f262db823d07ee0e8401d8041093617dc1e48909125a3e842b587731182254448f82ef08320e2427087f709450f262db849b0bee08f42fa86a90076010429d85d90792240c7d0856b0ee622f4493891705de0e2427091530de211c440c87c504c21d842c082b10bf21b1449943c98b6e126c2fb86510d5e00f401d8013002e00fc02085e31f420f242fd87730c4a22e40f18d9911ce090c29c85d1072a241a1e4cfa10ca20f2445d8901020a15ac48d853911d10f267d086510bea1aa433f83c90eba12cc200856b0c4a22e40f182ef0cd510067d08651117e078c1778105051e09cc47643c9802601bc05d8fa10bb214ec11e803d002e00fc039862d0e921fa48a983c90ad622fc0f182ef020a3b7445b825504123c021e4c01300de02ec01e803f00ea189445c84130b52078c78183c9080119fe7d085e30bb214ec11e85f50d5201c401e803f00ea19fc31687e922a60e044ea8943121e189445c85a9120e078c343880b091e3c1233fc75d1f4219444a189950c4a22e417081e30cd70a3c13988e68bef210c425856b10a6129c4a18854893716dc11e85f507ee1abc354807100de004c00b807300ea177c24d88591096178c7d0853b064a20d40018f550f921fac2fb8381108e17ec31ac2430ba1126e2ef85b7047a17d41fb86af0d5200f401d8013002e028431a82430cd624b42f18fa111823e6408287791a7a34ec24d87e9123e0e047e3466b8c0a3e84335460585d2078c3028f988cd7132445e4635899223aa2dbc07100de01cc03a8fa1112221c44188897113a0fdc4528653020a132429c88990ad622822a6c6570d79100601e803f00823b742a68ede8743100431a84cd10950e7e17885db0a76078c1d08f55073e0eac6f285b687430bc42ed87c90fa21fac3a583a104a1191e2fc87da880318d420086350d6600642f289028c37178430d46358c6a1b1c35980410c8e159c57c84c7121d191e263864680cb00f401f82e100ca21ca30dc03f0082186a323c6b30032179426588428c6b1acc36384b112ae00642f284c7120d18964218105117118360de85e785961a6a2d4c7610eca22e22c3c6790b261a622c2c6710f3d15ae2f5803b00820e441e145678ace1b1c36589668acf298c36489888aab17842b345518a763fd22a5c93d10da132486e89148a730bbc0ac902682cb3aa477c81651ddd140e19e8fae894b))))) (q (q (q (ReplayFast.packedGroup 6 0x294452e84dd14690af609a8108830f061c0b4817f1d69061e78a81731d8106060c08a6709a229420c0c76109a20af20bac85f030e06040ba8eec90bf061c0c08ef890bb217478a816f1dfd21760b4817b1de52166874880e8cc319846ff484b9096216475881851dd921660b9816f1d4521568128f4a90a70b2c187484f8fd6321c2598c9a8fd7289451984b1145107c61e581f08f9f1f3c3f54297852e08d47454187830e06040b78f1084af095c51b484b82f605a40bf8ea08f9f03343e7403f81ba00fa423c027151117a621883a314250c5e2f483171df517a60bd81691de106060bd818102d23bba14ac2951ad507562f48561229a07541d8400982620022421cd5f107d20ee0c0883a831305d40c48eb0905f20bc0bf817b1d491f4e0a387d2907f16ec2e583ba8c2716ec2e583c2853f0a8c309829e862f05bc789418381ea2c8a004c2ad001105b61bb831680f701ec03b848e82cf051c3e2416582ce05940b681831dd920ee0bf81691d6520e611c80d6906f276453282e7140d20d66a98def02ea374a417c82f1de920c686580aa901f20c4407818703123a8a418c18102f605fc754480f9d76061477c47f78fee203a417c1851d6d20a611f9030901f203c77481311ded20962a388848fef04d43fb4821809e08ac04145238a1e148a408c08720c9203e09b8135025a3c32404c35f0655035e02580d68ff3013c04147eb8fd63b8405f8eb683d707ac15247f7827604bc77547ed8096034c04147eb818e030474f47e98cda1bb23edc3b520cd1f4e01181288fa304d40db47cf8186032474e433780920cda3e2c0fd02511f0e2f289ce89a313642688a5c8f7b1dd47058e90867710cc19d43bf8b76172c1df433b879a418c384833a8b8b06f414b864082fb3c1c1fb416782ca05f40b341718cfa11820b6c16d02e23a8a0b2c5c502c9002612a800889ab28bc3a889b6857b13545234245848a3e84507424593ca18cc137862b0d4e284415e8a070d8e28341658ddb14021a6c501864d0b02164c20b8a0b048a26ca3d7c12502a90c7e0b0831f005d1ea623e8fc08f43053c07184288da7012c36941f186b242120eac1d503e1075e2ad81d70e1e19023cfc0d90096054c21447838ab62a723b8c15109151dae2648c5c84ff056413f474b8a7a1d2a3b2c27304ea2d123b0ca4909be294a336c6710cda19bc5e441558386055206bc0d701051d767578ecd050e3b1a3aac04f045e020a3a5c4170b09157e09d855e89c3137c2708a268a47148c2908f488e8f0b2c7b6829f02d636ea007cb73157e003c60944db8cf645cc34c44d389b6186207dc4d301f51d1683d907d02c10f7e2f986ed0fae1bc43388bc881f703ec1ef8d0484e32e941388b4c8e471c8c54f47318bf6400a391ca950e462b640588a1d15a91c8e56c8ad715721b1c3918ad48cd7070c0e386c48c2709ec0f941cd839e073433586c5090a14ac309466b839e073433586c5081e3f92391ca1d15ae132c4d343998cee080419e87af17010b6e12082da872f0e5c1cc466783e60b1c33347198be245da104c209045a08bc34d47118d9a33e22a8c2730aa11c3e1bc831906610cb61da832c8e1b00cc06486ee88ef04cc23b88d100dd046e078815a801712fc61a4009842e1c6438180b30012002c08d470b829a4252382c0f10872047237fc6790b22196434d46fd8d92336237dc6f119a91bce4d489df1f322832378c5ed179d123635785f909191b9e2ba8f868dbf40bc7078eac8c13071c0e18082815f02b405780231bcd08f6327823c8393166c30441c5838a0724041428f89ce14c211ec037006a0b9c8cf41f5847a07d4485423d90ba132449841f5847a25540fa897b051e24bc4b1428f90ba12fc498423d926212cc42e421190221bb2107c28f129209420fac1f5041e08440198037110e094411e88a884231d147b788db11521674505420f8bba221a0fac85d05ea221a040c20f04220204016834c8027004c0fa41ff802607fa369c01318951b46009887a8d8b004c619439980260e6235cc01317191aae0098c1c8c27004c309468f80263dc2344c0130dfd1a160098d228cff004c7f445ab802616aa335c0131fc519860098db28c6f004c7e9441f8026107a31ac013104918960098fe68c37004c7ca461780263e22017c013005d020e00980828bef08042fb460595362acc176899e8bef2e047df87d68b73004c1bd8fe086d70ed483041ef86d601f40408111022e00ac0f78330814f087405345b7847e1812077c0c701dd09fe337827e87bf13f41ef45b195261a3a1c6c5fb071916a631b816a8517193c14545958bea185a155c4bd0555041e096810686770d5c19d4571817e28b2150c1bd05410a8e0de82a28ab306f42ac447382960534350438f8bca0e3a1c6c38d08e504061be81008adb00e46a6456b862a3b0a2b3c01306fe08e46334563a0ca14348a7455f84463a52083c0e9020d09361d2824c8957157c25589388abf24a425e895a87d716e42df83ea83c30784420454b80a2013420e90e28a73146c28b8f28894b317c1ce42a5837a0a92251c16320b90f867c88006802f179432388950a8a02343d08fd7002e29541f08ffc8933165c3b6447180263e02214c01314fd029e12480a70016079a209c377200e401484b831520e2114436a859f0bd22e4c83643f78622) (q (ReplayFast.packedGroup 6 0x2ef2255c4cb198d10f64548667087a2f1458f8ceb0b3a1d643bc82b71fb61a842c0864a887b12ac21e84cb16d510f62658b13177a10f46634667802e0bc22c3c5871a322cb45eb87590b3a0adc3bc86a11fb63722325cbc5163e1d44675443d84821a1429e82010b0a10f43c544ab8c9a12aa13dc64d0c96331207dc6790cb21a7a00ac0150911025607d827a802b287400a8a67149219bc04a84cf137e269450382f51be220547ad910513e1174e33b82750ff9005650e80ed143a230c33386ab1eea0b2c17885e507223d9c00a863f1176212c152859b0ba602a2355ce1705f205d200ad0b71eea1c2c00a83ba8d0b221c3f24667834e02520ffc1ff0fad08266f88f5d100507fe7ae82da812b230c50e808d012a098418082fd04da0bd4613868504121aac0b2870b029a385c08881ff07f61d1c01486668d57228c62f87d303611a1653289bf140e27c451d83c9098e298400b8a18841341fc136895f05fa203a04aca1d0412025407642099116309c7ba8471143a08240768f7512be41fc613815f08461aac34282a503da3824178839120a10826461888b184e3dd42388885061d076e0ed82089197214c70b418781f6061a461c3050b8d00260618008918306f415186338c661a6a45dc6290c621a6a347c37f0ee1171e44587708b7f1ac42df85c7072244a2237cc03175d0efe0018321077d11a6347846f08d22de2347cb6708da2dba291c8bb0a461a3a45dc5231e56142c79348b991722b8c3668ae091731b2c3648ade914b0dd46b2489186f21d52347c51d0a0e3ca203ac0750c4e16ec35e80ed00ea12862a485470d1e254a03ac99500e907de0fb8a62812b12841c882f080eb03b403a809508460bc41c8849d0c6218a41c885e5106e1a6486d88c30b460b4c84e88a5077520de53187239526224204ac99501291b867f68e2685eb22e4171c2f515a20ba461442c7906e0bb41798b46812b025407641f783ee0b1c39184b9183202c45e64095834e01d41788f67084a18c42d886cf0d62025400b88bb1b7605d417186e114c922fe75d81731e21025689e83ff012922ee31890db1b760b4c08948b994ca43344d242f585ea132c55b42f1a1a631ac8c08cca85c722e417182f111a922e65c78b4705d62a2a171cad105c630a203ac99500e90ebe06f83ae916f29ec0f9435386a63c747718f211e1e002478d43afa1fa360c1d748a18d921b2c67b407580ea03b22e9c0251711129650789e105c626aa1c6d0d701510d4e1a980cd01823b9a1a9cf1d01863b8a153c0df1cc101d603a889e812b17942fd8335071a0254252835280eb01d4206840911763d9c153847121b50a9e03a840907fe22ec7b38c8b084a18c431f89950d62174c0ba81150ad20a9c67e8f79170a1b3c262800b116d225e05483b5004a373a2e9c995113901d645c85d31176265403a8897022e228244bc8530596225a45ecdbb0c66369203ac99500ea433c44e48bb834e217245cc4f710b922de64388b7163117562ee85d4916f32d45e085f719a922ce17a8a8691630bac17889cc80eb01d419184c317f622be63a80b117610c8e507832314e922ae5998af315ee02c4598407580ea31e2454c66f0ce22f122a8c6ad0aa10b3e3658b78859b0b3c16648a5881a102404145d380fe174a2c6c2250b1922860ba82ab14861304509489f8a2e146c2898f26912f181c350485d8a02144c28d8f2a8043168401047239a0a12e453342c78e4630a20f5c2c703d5111644b8a7687db12b42628444812f228c05690fd012e0fb213dc62112be21720f5c27b03d50c8e1918a788e471c8c68f4897912e29120f2c1e514cd227644e86cd0d9629e244eca750d9229da44cc88b16a5225e508811913f51bf637e86cb0d9a337237ec6fd19b5224e00183ab07463562448cc6919990fc62fd83f0888b343c2228d10911f05348ba488b86fe31ba391c0b117ad152e69691bf1a510a5650e82950b96152a14ac2fd0529134e2df85c70c1d12ae3278b6a859b0b3404142958e4619ec24082e10956221414a888b111e19ec0de82cb0d36164c50e8ccb18a22af46088a4319a222cc11f85d9096e134c66084f3190d222e25587231116223e36490d2911728744458a65099231aa445ca1d0555221e7ae8df08dc31aa436489a5140e27c45308a2b137e177411f86710dc1201e3648856895719ec50e82f9037a0b2c34d85e50956103430785c70a97201c07644ab890612ac2a586c48dc308043709104852b023432c85e1052a167e82b859e8e47287436745d58baa1c8a2a5c4f50a95221650e82f8852b00c432c83fb052a35c2010c59b00421b12255c4ab0d89195e32b849291030d64157487f94c62a4c62445638116158a43ec31106ae0d0a43dc50d037121de3c8834290e71c9c39487151c5e41cc08e4871825e06da436c0f120411d9606081b88ac7033c2b142718eca09c2382c13d0e090e2e021838a8a73140429c4215842a3952434c12d1e99215606d8854865b0dd4196448d8a8a12323bdc5fb0ef516a631885a8807b0dec01e43858bde0e1242fc7150ee912f65008a07097a283a2cfc6590b3e1a6a255c4ab125625a4258894e8b63298c2d88c62909f15dc040411b8116046a3f5c51911f11d861bf8691091d13863f5884f099612e463e41e183c221ba268c4d109c228a42718a4689a3) (ReplayFast.packedGroup 6 0xb1c2fd83ff03920cd2163c2d90062287416384fd04a507262f081c8858f287416386c905c70b6c1718b4a85b70bbc17282f315450b6616c8a1d04b600c216cc031143a1a0c163ca1d09ee0be404b85fb09ee0e548c382c708060f9c398818d11e50b1e27e839509ee0b348c3905f20560b1c40742cd809601441f842c78c52071c3b8831c84b713142568d10849f27440bd817f1d4d025e2fd88a30fb2025a107c49507a105662658b7280f7102c2f283c080630b34007c00f0062005403d8c1302b212cc6114159982613ac45384c917f901ee0078031002a28740ac84b302b230145ff8c0f09be106c1078d39181634e41c7840b039614dc233807b14be02a46c18a0b07261232107c4b717e105660ac8c05182a13ac45384c917e505660ac86af09c6096c20b85e3041e24bc69c8103183e0e3c60d846b14be282c2fc824e841f138c7d0820f09922fd2107c4eb0f7e40ac107425b980e13ac3df88a71f8605740de8115041f072c889862082b32ffc60084eb114e13245f7400f8062003c00a409f96e6336c6618c8905ca0d22007c00f013e056459484b3163505660ac84b3143a2c940588af082b32c4450e8fa115ca0b94276409f801e096c0ac82c721ba3e2c5bb8d391c3a0b8412084b3170e3424566838f04e604140f185d9013e083a163d11d02b3322465b8cc31c42056421e840118a6437440f8f8b16ee336c3218b7305c219a4163425b801e154486e8f8b16ee34e4170825b05b212cc25c80b10cca152c5bb82e11f16138c3428b3c84b70bd40ac84b305b6096c63d454b958233848cc854a85eb0bd464c8c9723322ac22a8c00f1a7228747d085510b2a0b6417089948b2b12cc36e84c918aa2efc55442d9a2320b640ac8cad16d22efc55a45518aa212cc2648c3e8aa32d7c6408aaf0b6e30f22a5cfa116e90bd67d08b6085b30b6c0ff8fdf195a2074213400f89d6229c00782d9160a132458d42d9801e13ac0e58a1d1f420b643df8d392056178c88985790c420bf445586a90e9a138c2c08a7d1b6a2b9a007c2f5143a3e8469c800f0992196a17aca1d09d60b643df82e102ae0b6c7ef881d0a960bd4264864a85eb1f5c17a80b109922e9a17ac4c905e9152e32887d70e8d13b65838b1722322c3c2a88ae48973338c64c8ac9177e2e0a200c4b719850d26334855085eb31040ff8b0085771c9c15d42e385ca0ba45474261837a0982018c031059b0acc00a4261859a1a72018c015006209841718261002a00c417a8b3b19f632ac688843d02b21f047ef8fb117d90bd617a815912ea0d246488b21071216543028400869319bc1a4843d0dc6206c3eb434996161a7c64642f592ea339459382f505d22b2a17ac66f1be220547ad82411f662f42130c01504c212e41a4803105e90d2625c8031099609fe3638cbe84c3005413080310972132c60342618062098425c82f484c300c40e5834904c21c8c00b866d04fe133c5d043498cde1384271827f0972132c588427f85da32346f888151eb616742658bba84c312e458e406589da3362018c6ab0c0200c459d8cab187631e45f6827500ca1de42d6888280cb0e0c356824115c6177c0328801228e09842a540318c021aac0188bfb09923042018c9130c0200c413f88af0692194432f8cf686930d2430e82e9152e02c456f461d89c619bc6f888151eb6206430e91a70ef50d2657a80b1166d09fe1a48ca88063180413f8c911642316c5e5838304ea00c4302c2e9158900c612088830ef21d2412e8cf30062380c562427f8c021d2c32482e505d2181454b8a83151e17dc13f86668c93244c32487d7103220547ad861d234e2a0c3bdc59d152d19265858bb7048219242ce80310ef22acc0ef8e128e97310c5d88b030fae17dc40a86671eb609fc2ce82e516b51aae30086ab099a132c5f8465b98ee196c6294747990a02c45da46ab8d5613ac0e58ba10e4713342658c448d571aac27581cb174213342658afc8dff020c31284988d5713ac0e58ba10d561bfc26584cd18a51bfe17687d7102a3d6c2ce84cb099a2ea2355c4cb099a30f2354cb0d161202c4577469f85d21812333cbe50fae20547ad91b715b519465a78cb28c9731640588baa887b137421e459989d614ca13fc1bd0d52151433c82cb1b8e1bfc34d827f0b321ac40b5864b05c20a7a325c6490fae20547ad91b70b3a2a0a324cc871616329c20b82410a7619442c245518836056426e8551087917f65cd8b3709570b94342427f922625d413f82e3982212cc610427f9c6a19dc13a827f0dda33041718d0685eb132c66142e38ca23842163c273095509ee3b987ff0ef5005600a82e303cb28741a841818bfa448a00ac2e3140e269411f82f5030229945248a67002a07945318dc71eca298451d827b0e9627c20c0c64905c629944ec8a67149219bc50382c7134a192c8c381810d0a26fa325c2e314ce29245df8a2a8c930bc40ab82e314ca27645248a07058e09cc4d2823f05ba07943bb8a63002e29848af8a3a8c3303143d18e268b67138c30c42e385c628742d84587867a0e122a8c2730c9212ae35685b2887b056456742e3802a0b8c3918a63087a33b46148ccb082e2f5c68f8ced0cde2cb42c3859d037a19643bb8b8f0aa2345221ec43d0996302221ec2e30e46298c3678015087a371c16586a10b0212ac2658b130082))) (q (q (ReplayFast.packedGroup 6 0x18ec2dd849d078627541e84091812211f4163428f860e37ea048c27b0c7618bc147809108be0b1e27e8030851f09ec27e862f0c76189c34c869d04760a3c06d814f0c2e116c01842a9807e183a147c5bb13aa254c31785c30c4e1a6429b860710460f4213dc4fd09de00c2133c62f0c4e41fc899869c83c7298c54982a880e3069c005806502ea055403884f5037a078c2f286bd01d9078e0f18065034e02bc0ba4155803a055212dc88b092107de16781f70d9a1b244c741f793261b2c4c541e380ca069c0ac416580da01ac5c5415580d20442032c00b05ee07dc27a80150d9e131425f80651821043e0d3884a81331dbc3ab82668127000c1909113223e20fa03ac95301d901ce807809880e3122403a400b80e60c0c0398301001601c4049847d052a0b1c13d880f00e60b440ba848102a6043c06f8155054d043e049807100e61a5c308409380e640440b28073058e0c0404990110a660b6420582a6812701cc166807180e601c4087809302cb0bec40740718126002c163807104f6212a038c09300e6059404981e300160b1c039895d1942052c22e802305aa0c0411d80710c21078e163807303620bec0f1409380160b1c039828f12be019c2be867b04b6024a16cc2fb02e90b1e0d382c6859b054c638416585f60592163c19d051f01cc17d8175202201ca0aacc2d0e890206202852c80e70204005818f034e0684163902b059a01cc135826d05fa05543f9847b08fe1d12039c2cd058e02040d081a7031e002c03985e30ff60a3c7e185330af2222c23f8b511862104437f831a80e70b1c040818f034e0b342f187fb00160684815807305be014416c888b08fe0d3424c86890a650b663fd853502aa103c16c42df8016178c5a886ba859b02040d382c7205628740c785b1059a140431042d989320d32166c95f223e41dc291415588ba055429a80510d110b1e163808105fa063c42c902b01010b1e040818f05990206040830501020bf40ba808105fa0b1c0ac40818016020416c81c3039606740ca82ff0d7e0584445865685b717042e442d9a1820202167d1bd14c5027e7e487531ebe134c8d5874c8103002c04082cd143a3f0c311809f1096228c0d881250392222c2498ba121fa14ca0e4c53110ba16c20d7c3d31c4d020600584ef09ea02041878295001f16c40e486cb001d02060d6800b09f206bc16685e31f86188c3148461109e1db404041af861e22140d781ad001613bc2d8851b0a260d4a166c2f9061d0b1e08b811500ee429213dc67b013d07de1f681f684b719ec27a9185083a09460d0845e83c725740b241898b9616fa0b0c6230c52117a0acc83b031222fa093c24903cd048e17182db0691024e0498a7b083e049c0b040b98906120404140a1827a23ba04fc117022a385c091409783c6176412840178ce6140a007c4ad097e330a005c00b012e003a005c017143a027c0508cb309fa002a050c09f0d9612fc65b409f802e00c450e809f0172028400b80b9013e00c40ac8a1d09862d6205cc031013e1b2c5a68b7302322d1204fc017143a00c404b80b9013e072625684bf197d027e365825b097e027a05cc0310172135c0ac84c3058e12fc5f8866f0391056600b8a1d006213f4244839102b2207c3148f672192227c88f85130a363afc0c28efc8393314c2558afc8173025c0188017143a12fc05c4159a05604542128f66817332243658c84802f00c405c801716f61b245be40178172025c0188159173e2d940e4827b002e2e5c19e84d90cde2dc47b987ab102e37c457541c98172056401884c316b5056601886c902b202e604b803109fa072416680b910f2305c1728c1716421a143388bca817302e40e442cd8062072436484d90cde0b3425584bf16310b3601884bf1821096e25f8c12839300c42258105898a00c205cc6c90061025e01881c9020a025c1678b7c812f00c412d82cd0d96136404b80a1895a2e0a04bc4fd09ee02e404b848908d22d640508eda859b00c416684ad170d0b3605c8b7309922d7212dca8d0d962a42082c1c900620b34082825b0d9612b4671425b895a339a082c03105b20bbc12d84fd09ee229c24482df0d96251c62c8cb3014204142f1809705e6141c28786df1d7d0b7e12d84f7114e1dac65b42d995861b2c56342cd839200c416682d90d960b7c26c866f095612b459242df895a307a16cc1c905b20bbc12d86af006213f40bc82df184a0ffc10583471ff609ac13684891b061dcc1bc860905fa23ca16fc1c900620b3418e42d9859a00c416c86cb095a2b2216cc4ad15990b3612d803109fa0e5427b88a709120b7c17782d90d9613642f182cd012e0bcc25f911085e717ec76d8ed50a3a148476c8ec108060c24185902f0c12182c11a875c85bf00c416c86cb097e2aea16cc4f7114e0b1a12dc03104f6096c450871119f509ee17986c90d962e6a12dc03104f60bd412d427b806222e417784f70172025c17c827b0d921b2c26c82df18e909ee01880b909ee025c45c82ef05b211b4366833518f2143c28580a11d763b448408ed2817313dc04b83950bf61ac42f283ff0fb20efc13d91170ba202e4595858f073a15ec2b0434985da22ca19ac4f7006213f42448f46863b130c2568c6485eb1b243658cf7186e19bc26c85fc85e72e7c3668b9c85b331dc2668d2e858f12fc2618c528393) (ReplayFast.packedGroup 6 0xc6c0358d9c863731b42058537090a2ba403d85e50776037431a823121ea0cc40138c5e862710b423a431186fe16d404141238be208042b740a38246028a07cc0f91e621582185c0e908620422183c04d11690c0e18386b3106e0054185808d06062dac0de867b0d361a742d1859b052a05ac14f430b86060b2c5b5430799960c0c7d08b6a86070a0418142618cf60982181c00b14750bde20e83970ea50bd6140800a85e70bcc27e803114290bce17a8c5b05e6315a17acc57143a31643658c5c85e71b2462e42ef903e102c411865d071e449430885f9213a0de401385a500f202a2174c2e913e6046451e42e985d204644e58db513310ba64e98db513410b9e4e482e7137e1b2436589c7143a2712173c9af05ce26ec1728fdd13910b960e584ef05c90b9e4e4866f13661ab47c289b104ea02c44e282e7099e13ac27889bd136e106c21388170f561ff43a7853b138635a44e042e7935e072c29989b9098e102c4da42e588fa14c2171c2ed05d222320a2c1450ae10b7e0de867b059636ec34d84830d89028e05184a485b311ec23f8624859f0dfc57483e6859b184484d830e857f3e840054139827227f2155ca0113d602c452042a98ce6161a14eca5113f628d41d08a728007000c301428f80061712144c003075d075600181d483af000c0eb4285800644a2141c003076109a600185a882d7000c0b5426780064482130c0030c3d095e001880484a7000c2b4423b80060a72106c0031f3907b60018ffc83c7000c80040ff800603fa0ddc0031ea503e600180f8836b000c2e84179800619020b2c67b04c105860de81ed0aa9053e2f28fd682870c441a1413993ce02c450f41038f8e42e2052c5dd0bb62672051c8b113360b9c4cb409387be1bc4517400d89020032027c13d07c100f626b8398802721640ba400d82c2136a001c1b50026000c19085430a8a1524006806b009e01440b2803d105a37fc4b881f3197500f60068155007901d643b86da807b0034034806d0146004c249809303760a3c28a892a801b0034051813900060c8441f861301be170c1c6400d8146003400985430a8a078c01e84c30976029403a400d801a028c009848920ee36a40818dff02863a4c20a84f304a5050e00980030746146443f41038026349a052c5430a8a407203ac013148100f605284bf0286004c50f400d8146004c2a28543001a0afc0f1400d801a028c00986611bfe099c1a8400d8146004c00183210a8a151c081839b107e10243e186071b0e09a41a682bf00ea00f45318a93198e31fc0a783110ada0cf400683271bf5053e743868b1ca1040e0518103057e0bc2051c103029e028c20585250555053e6ba80a30026170c2dd8d8f0c1d029600985430a8a3132051c5310a6e13ac4d140938512004c0b28051009a150c2a2885110ce216c4308583050501ce072837b0cfd00f61668e1b0446387a009c0930146004c295803c8027000c190883f0026019c00d80731062224c422409380260a24028804d014601cc001832110a2029401e8529107e024a01ec01300e6215c50e817910d5004e051820d029e0544071862f0c4e00f4009414f9a02028c10680e3029e0dec238414f8146053c10680e3085223320bcc6c902f1083610680a30c5e189c1678d130ace1a6a106c62f0c4e1a7431786270d32028c2d086d083770aa400140a38476095c16f863d041a028c034801d0226095c72282df014608ec03981ba8147095c317862705be1a6c30380a306fe08ec03982e3050a391416c814d0c490b660018321107e367c16c851b1b2a17a46fc42e384ae18bc31382df0d36028c1bf84870c490b7e180825685b3000c2a18b6b22fa2d5212bc5bb0b86182c11d90e7014508ee12b80a30c5e189c11d88430c0e3fca155c5cb0c76081a11dc25701460a54039862f0b76189c4ea82d9184e0aac34d8153007a08ea155c2d90b76275412b80730c0e08ee11d91270556224c50942d98146095c24282d88127000c2a1809284af028c2dd89d504ae0a5461384a101d9095e05185450a8e0a5454480730b9618ec2dd89d51a26149424e854507a20c4c12b83fd09a22314270429588fa0a5216cc0730006150c24380930c490b56456897f07922382167c6971ae9028e0518d00859b086410b8e3884cf145474d40a384ce028c15f85bb00e6000c19085cb059a0f0c11d42cd91b201cc06f885708e10afe28d85131bf5099e0518003064220fc7478266855310ac2188dae84cf01cc11d42538206094a11dc0030a86462451d40a38c5e189c34e853705a60fcc039862f0b761514313869911b21604303823b0ff610442058689067e0064430828910a22124422867301460cf41c183848127216c426832510890246277818280eb0b3415f8dfa80e701cc005863d00ea0b2c6d2862f0c4e1a6c0aa866a80eb01cc1678091052a18bc31383090d1e1a6a039c2cf00e6385c133862f0c4e01d430385e680eb0b3c03988cb059e01cc0a6826706f6024414a848a80e7040c0488073012601d2133c00b04ce18bc31385e684cf0b54167809105520b6414a826710690b6616782d5029a0dfc048848a85530b3c0a6837f0c5e170c2dd862702aa0aa216ac2cf0d2e170c31e85bb00160a94651860e859f18bc6dd800a821710bc08542cd827e04f46f44091812209ec00183210b96)) (q (ReplayFast.packedGroup 6 0x4ca09bc5410a760a1c0f441358a7a14ec346822706d2162a099c53f0a7610bc195412f9c92426c73a412d819e21ea095c4511cc60124029805f06ba1e6a07ac0cf019a39a471e822b0339017e29f853d08661144731835d0685017610b821b1c7a055473a4057828e14fc29d832b10120fdc1aa83631cd2398c73a852b01c611440418ee480a7014c6f6812f1b7a04d46d0813b1c9204f4736812b1a6203d2029c053031636f409690df1b41014e02b805f0a7e37540298e49027e04dc0988e6d1b4236f40cb81831ce6064c21984511af6398c1e9832680a737540298da1025a06546de40558a7a14ec2c4405380be34c429f853d05ee1e4c0298dbd0306257421981bd05260d0c0f18e6280a70154029805f00ba04ac2a0853f0a7604cc0788e6d05f60b8c399873908421e3c04580891af6354406a8dfd07360ca472e8377052207bc00e42fb85ee1f8402f805d0a7a14ec85185891ce90bde02e873520220b8e2a0853b05020a6c0f48e06801b1194006834c83cb0b8c0f280ec85c7005427a8c2d0606434417142ef8396000c29842e383ca299216fc49702d2294a13fc42d030a3a420eec1dd14b909665288259149e1b1c52686c9149200fc3618a3684b3294450e82591499077600581dd088a28742588a7883f7228c84c81b083bb002c522411989de14c208bcf8b001504566d1816b022e0454230807f195d027604e8fa10231027662881dd013a313a0eec1dd05ca13f40188a1283bb314418186c918a504660058a12813b1b1c629403b839a184429b826d04d6012a00fc09d0076007c661409d998600ec660827f05ca13f40188a3880770afc51c401f871a3302001c01f08fe11ec01785f9104600ec2cb84990006178c1e8403b88fe11ec017801f0bf2208c16f847d00d600ec04e8119098e0c8a08cca230d8e288207ec6c71421027650f84c714e9007e00f82e305be11f427781cb088a02742578ba102710276502811913dd007e171847d003e0c8c3638444803f1074273800308fe11ec017847d03f63e843df8fc31a72108c24e86230c56404c7d1834d0b9e0274117846503ba03f400f42e388fe11ec017847d14de283453b853d0bda0b8c50f82ef09ce0bdc0fd8fa10fe61efc51889df1a720b840ab838304e629a44d485d710510bde23e82e3167e29d2177c47d05c6287c16f84af14b10b8e23e847f08f600bc16f8fa914b212c41778a7485bf291423e82aa824304bc4918120853b0a743b742d9828e0672001c003068d0b5600183108547000c17b426580060b7a131c00305b101ce001807282cb000c0b2425780061e8205cc0030171092e00186088487000c8bf41f780060c7a0e6c00303990786001866a833b000c2dc418980061bda0aac0030acd02ae001824a8107000c362406d80060e5a035c0030d1101a6001867e80cf000c2d54051800618da026c0031c7d012e0018634805f000c312402180063e6a00fc003005d00760018082803711c4001c01b0396000a00dc0510d6607dc0f08003003600c400582cb1b820a540ce867b17f2055431f82a28007019c034806b000601b43a2805103c2131426584cd003e0c0c482801d00f5007e0f08051099a132c1c88904803b019c0c4801d206e01a4036880b081600fc895401d83c209ec00d84f50029006e00d81e100a20074262896c803b13f40f0803105ca263c4a088e5023223fa00dc6c900a1000e0f08069003a006c03380030156098a001c1e100d2019c035806d02aa000c6cb880e80070784025804d036209ec612826509ea309c1c886b100e201a4033801b003e0bec12186a10152095c0018021078909960f08155009a012c0d8827b00e2002c27d867b02ea0a546dd42638222212a028c1e100a20df43408a1d0c8e20ac47b88ad12fe090444682e307260a04470835316860b544c991b706f21e2c13282630ef204c41628fdb0ede1c6419b87ee86fb0e3c1be89928727002c0f0438f857e0782101c8bb04050e36364830286fb238447b80b113150de647b875912fd0d4e456897f04022382104c4dd0836110a0f0c20910d628740f0420990de201c0e5883d00960d4c02681b102ae0144231884910de21040f082e705ca0824271885086a70de427784f110a22124437805106fa0d4c430437d907a21bc2fb883286f3215c364886e86a7191c363886686a319d438c420984ea19c410443498016277a1a3c2d9102508ee2ad870f051d05f60b48e4c81eb03d40948453047504260be8108867f17ec7444335a0ee0a547ba432f85363cf2193cf4f1c4d0c96797886c82e70ab40978e2c821b02240b9810c864304f41b4850911350c6e14a84928477112411d430781821b843b242cd86fa1d5214ec227066d0a1609a81630ac509be1ec85bc848b0a142f0832e838b181c29b414f8df63372091c03f07a1024e33a8122807f102c18d85a30b4200fc23e87a909de0c1c0e2403f86420c6c2d085a30b36102c0a790dd011a0b1c19384870d221a4c1338325038a00fc2cc882309a20b9c892870f037609bc16682e105f2091444187791fbe3f6c40e809305390c9e2058325038a14da192c01b00ce02a2133c5e50bf6099c10543218636166c1c7431d93f229e45278a330bee29c218dc31b039a31b42058ae900f601a4035806d1b390c6e636840b15d201ec29b8487090a) (ReplayFast.packedGroup 6 0x74249877104261a04219858b10fa39d473182570eaa012202bc0011b7a14f41b0835f06c60d5c7368e691cea398c0a880e3059a095c024cc0d0087388c72482151c0d00663c78713000236f400c8da11d220bd443440198f0a00e40008dbd008a150429f8f4b01ce03dc2108dd5011606646bd40078f0a00046de80450a8214fc0788421011602246bd88a31aa100160008dbd008a150429f8191033637546bd80f102cd0006002800106e63682000c005031637540008e5d0072150429f80eb032635ec021808b08421e1409d8e6d0862015a002c059000a143c6f64005809237540038da10306006421980051cc5001e0248dd5033e35ec0008e5d000e39b41b08ded00a604cc3c3872902f61d92024c0011cba001c73683611bda01246d0842f02663c1c7a14049800239740038e6d06c214fc29e853b030610cc00c8e6302861e4c3c3804788560caa00cc1831bda006406680cf1c7a39a41b781028033060c22a84591bda014c69885410a76257414081bd051e078c70382931c92087c39781be800f051c00387c51baa37b40c18da102c604a407380290056000472e803900a60064731834b06e20f1c1838d7b215602dc734801d06be033c109889b008e11bc711401980a614ec2188108800f37b40008e5d0a7a10cc22684511ce6398c1ab81430f021c0c0028dd5032e03040d74005800239741ab853d02861e046f68053033e24646bd4001834201646ea80011cd2001473683650a0a01247318007032635ec1e785730c31001e6ea80011cd200147368505099e0d9400c8e3d01a2014c6f6852f035235ec14283cf0116368405a81830e0610cc3d980068093000473480051cda14142678365003238f406880530a7e43e41e584370f220c9c3d88d7b000e064c29740058342375409e8035032a37b41bb8147003238f40008e6901a2014c0b18049000a022c0448d7b1aa21fb41098dad06b2104c731404981d606546f68163006a0ddc0a380011cd2014c2a0853f00be35ec0d58e73025a1c9c2108049008e398c711834b082602dc3fc405f800239a41428059835a39ca000c059000239b40a3837500be13f424580011cda11342878e7280bf04f403e8e630092006471e80cd000239b40a38053006a05ec0dc87270f221cec8348e7300be04a43e280ff0056375419680891aa1017e0a3853f0a7a10cc02f8343068a39d403083d3036e35ec711822f0da501f60008e6d028e11442b5400186ea01f4059800080eb14fc29e835b00e902ce01a80331b4235440a080df003900060008e7506d2006471e822500fa06546f680cd06ea014c10d8e63062a115c7398509016610cc092801d01be03646a88d7b07de010c3da86e90642157c0488735038102ce0298183215636846bd817b059100060ca8ded003238f469880b30002388c0da8e6303b2086c111821d1c92381c0e985590dce075a0eccd310a7a00d401b81f503b236847038575005a08ec878421b80920334029853f0a7a1bbc36d872d0f220d0c21981831b4207be0bd87d083b300dc0198e070fb635420dac31507b60ecc0da4001842e0002059c0191c7a06546f680cd00a634c4030835b1cc60c5422b83db076639cc28481b51c4602cc0db41c1801639241718da0836b42842bb81d907ae06d20dbc5410a7a070203ec0191c7a06546f680cd00a6150429e807900fa084c0db8e75059a388c000835b1cc60c5422b8e730a1206fc393873b0383081412a8196836f084c06680530a8214ec1b480011c4608b41148e491c0e04d43f087950e6a1cac0f482f5036d000606680530002065e0d48d7a81671d040df4001808e150429e8255040a1cec39f86db0e06000405941678116108200cc01900b306546f6404d8a561dc200cc04d0032392402c81831b4205ec0cb8e6d05b2059c10982311baa381c82e8e5b026d065e02680191c9201640c18da102f606cc290842d03ca119c02985310d1609bc731835b08f21edc3ce81350c0e39d202cc04d003239241ba81971cda148402c419781ca051c16c80671042084c1188e751c46065c7034019846e006202cc04d06ea040c6d0843300b202441b48e75024a019a048c05306250166233804d06ea040c048843300a61edc3d887b30e6e1e743c8872b026a39d402c805b038101666d080910366013429f853d04360d0c02c80c71cc604dc6a883150fb6381a081c43301ca014c0a0824300ce00744108e491cea084c1188e231c0e065c736804f8d1a0da40818134809b06546f6804d03de10cc02780919b4605ec6d0404f9bda39a4736851f06ca033c10d804f012214ba10dce6d1bda014c7a08da083df06a46bd80430306368401a81951bda39a40268e6d0a3e0d9406783011c92014c0f7872b006206e20f7c053211e18e473a821f0432381c095c7831c4503fe2a0853f0252039c2108727037101360ca8ded060239247348d31028e0ddc0958e75047220e40268d7b01ba35440f7812901fe123a0f7c53f086611342288e731cc6204438484fe8257051c06780530a8214fc113836703de381c118801d01ae03746bd8d51008600cc2ab808702561084073812883df089c01b812b02ce060c6ea8da1026e396c2514197806e14f429d805f025607443cc401986ea039400c413f8e6a38bc29d90e1212e35441cd80a6827b368c6d0413b86c2)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc73480011b7a014c73984970eea16bc38f8d7b0efe139403ec3c72069015e0a880051cba0ddc0008dbd08661dc424785271ce611047318315200a1b54838859e8093001472e80091cda0ddc0008dbd009210cc3b885271ce6110473185bd031a0fa2024c0011b7a437c6d080e9006a01142a0853f0eea1c5c38d86d700ae01f46a88087009101f60028e5d001239b486f8da1006a0ddc73480011b7a01140298189031a084c6bd80c50ddd015e0028e5d000236f473480091cda437c6d080571cc6425c1cd83150eea1c5c717871d0e6e14ec1b38e7502aa399c71e8e07014e430c6a840578a7e14f44404049831a35ea023c39b212e398a004c0091bda39a40248da1000236f402380f100ad011e73480091bda0d940028e5d000236f403e8d7b008e01bc38d87970072398c8028f832181011e0008dbd0872011c739407d9cd200246f680491b42052403e80910066354406d90ea812303140028e5d000236f402280530a8214fc36b80690e2e0f1c1e6811d1cc610cc2de407d809236840458057a1be3752024c0051cba00046de8045006a03a40248e7300ae10cc21d80471cc635ec2de80c5078e01a404581911ba901a62a0853f12c1015e0008dbd06ca1dd438f87b90a220242024c0011b7a03a41b280051cba14fc29e84390a0a1dd423b82af0e36398c84b87a707361fc46bd868b0d0e39241488e74801339a4067851f0012368421680011b7a03a47d24047800a39740008dbd086610ec8278e62801339a40d98467001214bc004851f019e0d940028e5d000236f4029827b03721c9c3c880391cc6425c1cd84a9078e13bc2de40398a7e14f421d83428013147c067836506062ab453180a108ce001472e80011b7a34c4219843b1cc60db418a87ff200a1b54729907101f615942ae80f8800b14fc29d8005001239b41b080468013001429f853b0012368401c8431065500e60248e6906f600e46f6815101c6007410980091b420d8c1ab80571cea398c39e8257181a1cd4031ce49026e381a01cc0011b7a00246d080e9000a14fc29d803909fa10c4681805b065500e60248e6906f600e40008dbd008a014c29d80631c92054c03984931c7a1a0434b80cd1cea0d8c2c64063801236840bd8005000236f429f853b08620cac1fb90450f7a0d8c73182ad086639d44b28e22809300246d080050a7e14ec21888088013001401c853f0a76002473a836306520e6c0248ded00d239240318e69074a02bc6a84063800236f402280530a7a14ec0398e3d044a033403187e70b1101a60048e75044e01246f6853b0a7e00141b183290736053401c80011b7a0114698854120fe04441348e1702d6375407380691cd20e941cf8d510dae37f40458d7a80d30dec02e8525093e46541e8405d891619ec24940498a7614fc00280091cea0d8c194839b10aa0eac6a84009829a34c40248e63001239a40b580671c7a014c29e87610d2210cc87f887d09fa14ac3c88ded0e4e03340df40098092398c29d853f000a0024194839b029a34c41d28d511cd637546fe816b1af60cec3b04049829a34c4740816a80130dfc0a685410a76018402d835f06ae39a473180671c7a001c6f6805701c61cf400e8c0d0e6a381c0f481e7050209241d48d50800f05341bf80071af61e7c06c8e4900b2040439d82bb1ce5001e0a680671c7a0dfc0008dbd000e02ac3aa8e490012388a003c5410a7a037c6a880071c4609540a28204800f101c42740058f1a1e143c387431fd61ca40028ded000e0d54030805b06c20d7c1b183571cda39a473a8e63009238f40f78da100b2036406f8d7b1aa215c48468255078e213c7114059800236f42a0853d029a02ac3aa8e491772388a024c00706c639d41af86071cd1001e0028ded0f0a1c540008dbd000e39b402e8da1029a016405e80cd019e03d40248e3d1cd2388c6ea807302e6392202cc05d1b4200e43c780071cda00046de804500a6018c02c8e3d0446085c112821d1c92388c73a8e070d2e186c14d857c80b300046de804500a61e3c01c80630426001c736805d1b4205343c3819d1cd201646bd80d706fe39d416182211c463de47034059800e39b402e8da1029a00146f687890df21e143c8803900be398c02c80dd1aa2093483f8dd480bf14fc29e83cd068101760028ded0f1e1c4c0008dbd00a605ec1854019844608940974007800a37b43c78713000236f402980071b4203a4085842f05ea0af2003c53d000236f43c2879100ba398c01c878f000a37b40038dd50f1a1e740228053003201dc0a58e49026a39d40248063043e08647038e2303a6428202ec43b10f90126063895f1aa1006601c8785000a37b40038e6b1ba9001e38a80011b7a01142a0853f10da03c4382843b084239cc7318085011602246bd8d5107ca034c05d4005807200640028e6d085e36840a48e6b000e3752002c78d0e86015c3c78785007200046de804500a6150429f8005017a038406a80db00c638f46bd8d5100ba088c10e80871c4639247038421065e03a46d04005809239a40a8878d0e86015c3c28791007200046de80591cc642f40028e7280b31e3c3c680011b7a0114029853d0a760dc435c821300c603140688d7b1c7a20e44108069046239d47118e4903a2381a024c1510f1a1d0c02b87850f221e740008dbd0a7a14ec071837b0a56) (ReplayFast.packedGroup 6 0x13f429281b91ce61c9c220885e804f001c6d080191bda05ec28d81e4803300646bd802b1cc600746a880011b7a014c0c68dd50336043473940198a7e15040008dbd000e36840748021008a00746a880870dae1c5c38084210056398c0048053004e1dd4823857108660ce41c581fd1c463de47038019043e38f40398e48804f00046de80071b4203a40108045003a009c6a8402b803a35440008dbd000e36840748021000a397402285410a7e0c540159089086600d46bd8087191d00d601b80051cba0c5400e8d51001241d4739802b211210cc64a839b006900de00e8d510012001472e802b1a62032405f8c951c7a35ec1d6809b03d900d60038da1030a00046de80530eea21cc38b80ef1c5e37b484f818d1ba900ae0008dbd000e36840748021001201141e383dd1af6009e05f808700d100760028e5d00120cb40138009000a421c72e4007800a39740048375005605340038d51076a037c830801c800f001472e802b029a00241ba80011b7a014c29d8037000e38f403980e500ce067441082310072392473a8e231c0e1cf43a1835d055a1cd438e8e6320b215ac14084330226039c08f4007806e001472e802b001234c40038e7506ba398c835816a800f00d4015814d000a397400483750a8214ec0218707000e007402c82350e7a381c39a8126808700d40028e5d00560534010800906ea00046de80450a8214fc3a1805901b235ec04380070e061b640738110800f00ac01b805b006a00240718ded000e398c06c8d7b000a39740a683751a6242342b883d304aa39cc71185250e16223c02e844703761a4c0ed4037806a00ac01080051cba00241ba80011b7a0114029853f0a7a00dc3c88feb0e7600e471e80c90dd61e740218e7500b2038c06c8ded1af6001c8468e6307a60d0c73984330a4a1c2a021c03500a900e6015814d000a39740048375000236f429e807301ca06744108231008500de01a802b004200240028e5d000236f402280530a7a14ec3ef86db018e03246f68e3d0a5605544478e750d02162a01ac0051cba00ac0a680090426067471e8223044a08747248e751c0e156c119402b9cda00d40158d50806b00cc00480051cba00046de83b521c221541538e631bda37541ad8325007100ae01a8e07006e00d47038047000a39740008dbd1a62150429e8e490056012473a8e670ab600b418c8315052e1564731817906b600e437387991c461d0c5dc40498066014c02785151e9637b2015c021000a39740008dbd008a150429f802b01ce03dc7338dd51cea02242d38134808f001472e80371c92089c10c812b1ce900de14d9010806b001472e800906ea00d410e821f1c7a39240728242806b00dc28a8ded21be00d46ea40378066014c01b8e7506d2013c72480470f6a42a2023c021000a39740048375000236f402280530dde1c3405e82431c7900de0108009000a39740008dbd008a150429f853d006e39240238ded01c6052486f88911baa388c078808922960852023c033004200240028e5d000236f402280531a62031c0bf80750242398c15681b51c4500de0198021000a39740048375000236f402280530296095c05580671bda02f471e817f00ea06e4731813f0e5100d60198021000236f402285410a7e03c404486d70e2e01ba019c4330012001472e80011b7a10e421d8e7304de398a010c0051cba002401a8da1006e381c0198d51008e39b406f83b50a7a07d41ba80011b7a43841b588a5066638ec731802102e239d421d8e4901f61a344a2404781be0dd40a6836b003900260028e5d1a6214f40048e6d06ee011c01a81f51b4205340b586790cfa123a023ce69008e37b406780091cda001472e80011b7a014c29f80571aa2017c739850d00923684074817703721c9c394872d0f221c5439a87a703e24084731843300c1012603c804880bf017c0d2804880af39a40238ded0092001472e805f0a320024736907f1b4205ec0008dbd01d2033c02987eb0e4e1ca439687150e6a1e9c810843300ae398c030c3150b7a425c1e3839b09520fe40308e751cce426c031405f8092011c6f68e69000236f46bd80791b4203a404880871aa205ec0008dbd01d2011c6f68d7b1cd2001472e80091cda0ddc0298d310fd61c9c39487910e2a2474810810708660a0402f8e630b7a01f41f484f10911017e1ac805e80fb16f43ff9097200a1b5472983e907c606041dc8b9303a901e6004907f1cd9012673480011b7a375407880491af6022c0484049808e37b40008dbd1baa39a406780051cba01240448d5102d214640be843300ae398c82785bd1ce6457429982de80af39a40238ded00a61fac39387910a7e14f41ac807d068101260238ded000236f407880450a8214fc36b872902d2011c6f680011b7a39a40678870808f001472e80091cda0ddc73480011b7a011402985410a7e05440248dd501e2015c6a880330196022436b84210dea02846bd80d5003a084c03c86e91b420d64023909e814300046de80f1012101e629f8541000236f40248dd501e2015c6a88033008a022436b873d1cd2032c0028e5d001239b41bb805300f2084c374805906ce39d202bc0091cda054406d805721d6368202bc0051cba00247368377031241840028e5d001239b41bb8189009237540a883b900ae0284293877109263f242a680ec8143)) (q (ReplayFast.packedGroup 6 0x7650e8a1f05ea0072017ca1d135100767d08348801f072c18281c7001e063c04f400f85fe072c0e181c7001e007400581e5143a07743648a5b094e290a00ec67b059636ec30680b905aa08d400e400f8396003c2d886cb0d9200bc44e84ad1a1d00be7d0800b0556129c52c400f8396003c222402d83c21a82012c9f3004a0afc5ef4025804a00dc5e94025805a2f1c0128be0805b00b45ef802f006f1b245f0402f886600c44f9402d9f42002c4f9402585ca1b1c5ee401f8106184200ec01d1e95006e1db804280270bf400d826b060a004c0a6802f033a0ddc1bf8ae9003e00dc893401f80360c14009907f02b1006e0148305003609ec038401b80520c140e4400d803613d40068b48803719ec15180210049003620e84f5005a003200cc019003600ec00f85930052012c02690d48077287401f820e8037006450e801b19ba287401d8041024500ee50e8019003633542f6804b05ca32d4339803f013a1a0427e8c8707060cf4271803b0b02166c7cf8f190fea0e1466887d507460e9c1fa87cb1e7e153c2a986150ca6087c7e687ac807700ec50e82e50032006c65a8cd5007e02741f98405190e0e0c19e85ef19ba138c1ea85cd1032053a00dc019007e027425a801f0082006c2c0802900960134350404185ca10142fd84e90936020421182cf069d006e00c803f00820b9451b809d148a28fc2ed830d144a1adc27183830faa0aa435a87cb07e60e8c2a7803b0b3628f200cc029039a012c50e803f003214c4299841100360f42025c1cd05ca0b4c168804b00d6426c29b4019839a0a34028859300310136308874d0405011e8b38a788033287401f82e509d600641798047096245945d68aff18c217dc61f404b85a601ac01d404785e6310c63c8bb1160617dc6394019895e131c00c8ce51a222c9c64d85f717a1006e24380830e9a121424e801b1175010626684cb013900e617282c6806b02341334009806a278400489e3139a02c44e5403593c600d44e986b30ebe278c01f86c7069100d636481e4805b0a5433d8250801b19ec20e84f50052068422f800d031e2254187804700590036014867b083a13d4358905f0342063c006830f0d2a2092016c69504c1009633d815d1b76183482d84810b6a092c01c8852801328741a44005800a0b2c014830f039a07840e386a104ca171a002c2cb0052287401a874d1176001401f8051040d00161658029006a1a844458021000a11cc2454005804a00a41658009006a18443508021002a22ec0248a1d054a00141fd802d21fa01040258a790982288a025d05f109642dc45b4041800a00a401a8611059600843508049054a2aac016c6110bca00b485b8042805b1d348284005804a00a41658009006a18440de869b0cf2198c45d874d00420b840468a1d000a00b4105840d0082212c0d3849d012901065088a7913f626b45398a350d5a09042ce85dd0f7500b6014861105961a8455585fb211645b2012c0290596002401a8611037a1a8434d86790042023450e802507f6422c00285fb0e1600543648879063a043c31040258bea00a41658009006a18440de86a10042005434d86790cc6222c45d80490e9a0b8450e805d216e0cd40a682a503be07cc01683310d9200940208be517962f0412084d9082e0134376882704162a9a012c02501520054829905f14f6212c025404d976227e45e58a9709b208447ac4009859600a401a86110d42222c004404b8bea096426c86ed102a3d6c2ce82c080831b245d140358b26166c2c0802105c228740f0804b04b2010402689e513f227d412085d50a7a00d401f89e7051a16cc4f4404d8b02164c0f0804104b228740278a0b009a17dc0f2828d13fd013e2fa859d0ef23f7c7ed881d0fd21f5c26c84d5051a0792020ca1113f60104539404b8b2600841708a1d0062012c02784c517d9012e50e802100620b8402986c90b2619b42fa858100aa1d440258cf50b3a13643be40558bea1f547db8f5b102e16743e687e880a7164c02a85f5004228740298fb7102e1fa436484d917950156010803080a717d401086c900a612b450e8593111216045f28bcb152e2f4426c87f50dda2edc40a8f5b230e055c5ab4053943a2e8a027c581009e1f543a881051a59013e7ad859d020a30ea026c2c11421012e2c0859317ed01263158632808f18ac0ed40458d5a174a021c0df112d00a617e826d04d601141828301008600e4023814d0e1600a470b404784d60c0417e804900720c1413680430026079450e804704b1012614f859b1181011e182801305ce028c01a86770d9e140425e86c90d0a2782022c30506021a84303889f04da09ac02180390029010e02581c50d4100e6180826b04da02e4350808321aa436c33d8265011a00e427c81150f5d00e609286a2806f17941dd403593f627c436489f8806722740f2402987f600a2015c15500ce14b2014c29f022200a4881801c804f19ec14a869c80430a546e0401d84fa0a8200cc019003e131c6854019895e12d466a4009800e14ac0a8831a800f0dec0264005876a0dd406f833f0489000600c8e6d006600046de80071b4203a40108009000a397402285410a7e01bc38b86d7003a02148438d50803b006473680011b7a001c6d0891d04fd006601380071b42002400c8ded02f600746a880c70056398c0008dbd00a6) (ReplayFast.packedGroup 5 0x104141846b002e17e4028404b8d5a0e24400804b03963eec29b805108ce0cf4104401980fe01dc2418164801b00640298009805e015433881e5008a0b9c0028009001a096426c80630d0900360068059094e010a029c01903ca011401ec03d05cd0116029804500320792001c0030231014e50680fd00a5011650886c900a500ce4fd8275148a105c017864d0eb600cc022915f0a7629cc53685910afe19640ef869b056e0a2c3068008806700bc33c8a7313f609d48af401f803e073c7ba401f83960c140a48007800e007c12d401d803a00ca023c01d008d01ae00e889c80d300744bc4067803a0c8a031c01d0145018600e82f080bf007437e405d803a0f4202dc01d14e9016600e8a5a80af00744d54055803a27e2029c01d141d014600e8a70809f0074519404d803a0be2025c01d14d5010e00e8a428083468c16d403f81320b1201ec03d0d9a1b24406403d805200f42fc85930562010201ec0050d92010c01e864f001609c435388830ef21ddc7d68fdb0eb608f4025803f13f5012e3648005001629ca01ec6cd0d9209045a288c9173216742f882010cea00f43ac83c90ef21e2c1128fad1fb604c412f8351058a030c14e4043800a231a020c6c919bd00f613a86cd048217c43b38db9235e024c10087510262088c16280f10faa1f743b48f5b0dca3fac38a87210b3a097c08e82ed0186389c01e811a807f1d8c13985f10482080433a8759079236c43a883510f16097c15a8223057203cc061843f06ba234a015c5330a5a134c5748151005500767d0801c804b28c451a86c7004a28ca017c02f14f100ee2738fa9083a003c172853108fe000c131800b1f8a057c0ae907f007619f4227803f02da202a01fc1f702c207ac03588988077139c00785310006002c20e806d101500de26184bf01390076005802505ce007401786651f42002401b8b77114e207c17084cf0d0a07e2012c025005e287409c4025803a00bc3328fc3037a00244ca81f905c200ec00e802f1f8600dc0fc80b1132a0b842f181bd00121974267857907020b9c3f2877904ba009201bc995003a00bc7e181f9007e00dc0de80090cca0b8401d84cf05de134201fcfc3037a00dc2f186a50b0219740fc82e9003900de00e8247005f0afc50e8444803b00742f586c1005e007450e8f8b06920b8401b8a411352283452c8a770caa106411f881f0cba29a429d858513ed00ee34282e6806f045c00e402f803a28747c583490bd62ddc40f839105c218a432e8f6702ae002c0fc89a914d208fc13982dd0ef218b43a48f551eee025a00ec2bf005e3e8450e82bf148200741a48d3914d210d43e48f6f0de5))) (q (q (ReplayFast.packedGroup 4 0x1c445181b080330024005867b011a00641064001806e002c00f81590532000489e802700763fe47b3801d00c9009e00581bd004e002201dc4fb030d00de00f802b800209ec5d0401f8002007c03d827b081600aa00fc00f003e004600480110059000602e8001006d00262d884bf00bd0006004803b000100fe2c9864707b2184201ec223007d007613490da801b002c001c03d00020034001801c8043003c0104037806e0182010c0210051006e00d90fc8053214c009c029060a004c13181188027004c0004029802600a400e403d801e0002019c25321b500be0108014804b003c003c1c703960c140a88006802f012415240118596002a004c4fd007600c2000c2590002111400089ad00d200244fd8045047e00bc5228033008e1ddc8ad87e307221912004c045000200bc01e81e4800300040f286c9001201aa000c00d05660114008840b004a17cc03386c7014a26a450f82eb00021de43d289f680030e0c02289a9047e1ab43a49135228e14ec0008a6f14d201340de887480230acc022801100ce1b1c50f84c71481004635682e7077a17d400b86c710ca218c4d48a3105d617743eb81ff102a3d6c8c182d70712023c1c3827904ee0044392815a802f0b9c3378057009e016c27187d71032205c3d5804b00b21ac48b48af90086) (ReplayFast.packedGroup 3 0x600c801d0022007c005801d007200041658021011a005428b831700360a242ff80168037023414485ff003642dc350401f86120094016401d803a0bfc008401d803a002413d8532803b006487e840b00110066000884a80230064008800b0002003c00388bd00110066008800b00520022008c001058e003c0ba4001800200640078007002100660e58001803209ec298801904f613f4018800108fe04446d1802303f5006600080190306007400f81b1004e13ec01a8019003e060c0d88001003a009c27d8015224e17ec01f918b21fa02b41f58847113d009e00080af0d623d9c31882690065007e4518000803b)) (q (ReplayFast.packedGroup 2 0x54007911f0012004c14080010d020b2c00281a103461f3c83f882f0fee002a007c007002214e40074015800e004442e800e8023069c000400f800e00ac007800d005e0022007c007001a00a40084007801a072c007800700120b2c016401180560022005c03d049d0006005801d00420b2c00080070059) (ReplayFast.packedGroup 0 0x6001c00680010056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25897 : (runProg 6 (evenMask 217) (s25897,get4 s25897 0) p25897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5980 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h46 h64 h78 h79 h86 h95 h96 h106 h120
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25897 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3841,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,(R (R (R Z4816 u78 78) u93 93) u106 106),Z935,Z935⟩,⟨Z2061,(R Z5534 u93 93),Z2061,Z2061⟩,⟨(R u120 Z2895 120),Z6350,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4158 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1288,(R (R Z5066 u86 86) u87 87),Z1288,Z1288⟩,⟨Z2276,(R Z5711 u106 106),Z2276,Z2276⟩,⟨Z3052,Z6620,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z428 65),Z4470,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5255 u87 87),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u64 (R u46 Z2457 46) 64),Z5820,(R u64 (R u46 Z2457 46) 64),(R u64 (R u46 Z2457 46) 64)⟩,⟨Z3384,Z7082,Z3384,Z3384⟩⟩,⟨⟨(R u46 Z668 46),(R Z4705 u127 127),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1871,Z5391,Z1871,Z1871⟩,⟨Z2666,Z6070,Z2666,Z2666⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3889,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),(R Z4847 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2125 121),(R Z5564 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),Z6408,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z248,(R Z4222 u87 87),Z248,Z248⟩,⟨Z1336,(R (R Z5112 u86 86) u93 93),Z1336,Z1336⟩,⟨(R Z2345 u110 110),Z5736,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3103 u128 128),Z6732,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z518 u15 15),Z4546,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1712,(R Z5283 u87 87),Z1712,Z1712⟩,⟨(R u64 Z2473 64),Z5854,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3441,Z7439,Z3441,Z3441⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨(R u46 Z1933 46),(R (R Z5424 u91 91) u93 93),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u120 Z2709 120),Z6129,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3996 u78 78) u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4865 u78 78) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2207,Z5660,Z2207,Z2207⟩,⟨(R u121 Z2945 121),Z6462,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4290,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1418,(R Z5157 u86 86),Z1418,Z1418⟩,⟨(R u46 Z2362 46),(R Z5766 u106 106),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R (R Z3208 u110 110) u128 128),Z6790,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4588 u106 106) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1788,(R Z5322 u91 91),Z1788,Z1788⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5966,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3503,Z7724,Z3503,Z3503⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4778 u78 78) u87 87),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1974 u110 110),(R (R Z5471 u91 91) u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2741 117),Z6196,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4032 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1182,(R Z4884 u78 78),Z1182,Z1182⟩,⟨Z2239,Z5682,Z2239,Z2239⟩,⟨(R u121 Z2981 121),Z6540,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4364 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1500,(R (R Z5191 u86 86) u127 127),Z1500,Z1500⟩,⟨Z2415,Z5790,Z2415,Z2415⟩,⟨Z3335,Z6934,Z3335,Z3335⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4652,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u4 Z1833 4),Z5365,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2608,Z6022,Z2608,Z2608⟩,Z3574⟩,⟨⟨Z871,(R Z4797 u78 78),Z871,Z871⟩,⟨Z2014,(R (R Z5498 u91 91) u127 127),Z2014,Z2014⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6296,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z4820 u78 78) u93 93),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u120 Z2068 120),(R (R Z5544 u93 93) u106 106),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u120 Z2906 120) u128 128),Z6362,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4170 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1305,(R (R Z5078 u86 86) u106 106),Z1305,Z1305⟩,⟨(R Z2289 u106 106),(R (R Z5716 u106 106) u127 127),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u64 Z3070 64),Z6642,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z462,Z4490,Z462,Z462⟩,⟨(R u96 Z1644 96),(R Z5265 u87 87),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2461,(R Z5827 u127 127),Z2461,Z2461⟩,⟨Z3390,Z7105,Z3390,Z3390⟩⟩,⟨⟨(R u46 Z672 46),Z4722,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R u53 Z1885 53),Z5397,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2689 u56 56),Z6078,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3915 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),(R Z4851 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2145,(R Z5570 u93 93),Z2145,Z2145⟩,⟨(R u121 Z2933 121),Z6418,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4233 u87 87),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1340,(R Z5130 u86 86),Z1340,Z1340⟩,⟨(R u46 Z2350 46),Z5750,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6738,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4560 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1735,(R (R Z5291 u87 87) u127 127),Z1735,Z1735⟩,⟨Z2489,(R Z5862 u127 127),Z2489,Z2489⟩,⟨Z3470,Z7476,Z3470,Z3470⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R (R Z4765 u78 78) u86 86),(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨(R u46 Z1939 46),(R (R Z5444 u91 91) u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2723 53),Z6140,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4008 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R Z4869 u78 78),Z1088,Z1088⟩,⟨Z2219,(R Z5665 u106 106),Z2219,Z2219⟩,⟨(R u57 Z2950 57),Z6493,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4309 u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1432 96),(R Z5169 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u46 Z2366 46),(R Z5771 u106 106),(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨(R u64 Z3267 64),Z6808,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4614,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1808,(R Z5334 u93 93),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5980,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,Z7834,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z4783 u78 78) u87 87) u127 127),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1981,(R Z5476 u91 91),Z1981,Z1981⟩,⟨(R u117 Z2745 117),Z6212,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4042 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4891 u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2243,Z5690,Z2243,Z2243⟩,⟨(R u57 Z3002 57),Z6545,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4378 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1508,(R Z5201 u87 87),Z1508,Z1508⟩,⟨Z2429,Z5796,Z2429,Z2429⟩,⟨Z3351,Z7038,Z3351,Z3351⟩⟩,⟨⟨(R u46 Z656 46),Z4668,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u4 Z1838 4),(R Z5374 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,Z6036,Z2613,Z2613⟩,Z3581⟩,⟨⟨Z888,(R (R Z4802 u78 78) u91 91),Z888,Z888⟩,⟨Z2025,(R Z5506 u91 91),Z2025,Z2025⟩,⟨(R u117 Z2785 117),Z6306,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R (R Z4825 u78 78) u93 93) u127 127),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u120 Z2076 120),(R (R Z5549 u93 93) u106 106),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u120 Z2910 120) u128 128),Z6376,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4190 u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1316,(R (R Z5087 u86 86) u127 127),Z1316,Z1316⟩,⟨Z2293,Z5723,Z2293,Z2293⟩,⟨Z3086,Z6664,Z3086,Z3086⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4506,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u1 Z1663 1),(R (R Z5269 u87 87) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2465 46),(R Z5837 u127 127),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3418,Z7297,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z735 79),(R Z4730 u127 127),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u117 Z1905 117),(R Z5402 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2694,Z6094,Z2694,Z2694⟩,Z3642⟩⟩,⟨⟨⟨Z35,(R (R Z3982 u78 78) u87 87),Z35,Z35⟩,⟨(R u68 Z1008 68),(R Z4856 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u46 Z2154 46),(R Z5578 u93 93),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2937 121),Z6430,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z281,(R (R Z4252 u87 87) u127 127),Z281,Z281⟩,⟨(R Z1363 u31 31),(R Z5140 u86 86),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u46 Z2354 46),(R Z5755 u106 106),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6764,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4569 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1762 u106 106),(R Z5300 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5914,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3475,Z7494,Z3475,Z3475⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4769 u78 78) u87 87) u91 91),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1957,(R Z5452 u91 91),Z1957,Z1957⟩,⟨(R u53 Z2729 53),Z6160,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4016 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,(R (R Z4875 u78 78) u127 127),Z1101,Z1101⟩,⟨Z2224,(R Z5670 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2954 57),Z6506,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4328 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1438 96),(R Z5176 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2402,(R Z5777 u106 106),Z2402,Z2402⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z6842,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4626,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1816,Z5354,Z1816,Z1816⟩,⟨Z2582,Z5989,Z2582,Z2582⟩,Z3540⟩,⟨⟨(R u1 Z814 1),(R Z4788 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1990,(R Z5486 u91 91),Z1990,Z1990⟩,⟨(R u117 Z2752 117),Z6226,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4122 u86 86) u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1239 57),(R Z4896 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,(R Z5697 u127 127),Z2256,Z2256⟩,⟨(R u57 Z3012 57),Z6552,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4398 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1518,(R (R Z5214 u87 87) u91 91),Z1518,Z1518⟩,⟨(R u79 Z2436 79),Z5802,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3357,Z7062,Z3357,Z3357⟩⟩,⟨⟨Z660,Z4676,Z660,Z660⟩,⟨(R u68 Z1853 68),(R Z5380 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,Z6052,Z2639,Z2639⟩,Z3586⟩,⟨⟨(R Z911 u86 86),(R (R Z4806 u78 78) u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2029,(R (R Z5522 u93 93) u106 106),Z2029,Z2029⟩,⟨(R u53 Z2819 53),Z6312,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R Z4842 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u57 Z2089 57),(R Z5559 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2922 57),Z6392,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4206 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1326,(R (R (R Z5101 u86 86) u91 91) u127 127),Z1326,Z1326⟩,⟨(R u46 Z2302 46),Z5729,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R Z3099 u128 128),Z6681,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z493,Z4520,Z493,Z493⟩,⟨(R u65 Z1694 65),(R (R Z5275 u87 87) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u46 Z2469 46),Z5845,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3425,Z7398,Z3425,Z3425⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨(R u117 Z1917 117),(R Z5411 u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2701,Z6114,Z2701,Z2701⟩,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3988 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4860 u78 78) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2196,(R (R Z5585 u93 93) u127 127),Z2196,Z2196⟩,⟨(R u121 Z2941 121),Z6450,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z322 79),Z4266,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1397,(R (R Z5151 u86 86) u106 106),Z1397,Z1397⟩,⟨(R u46 Z2358 46),(R Z5761 u106 106),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3202,Z6782,Z3202,Z3202⟩⟩,⟨⟨(R u4 Z561 4),(R Z4584 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1770,(R (R Z5311 u87 87) u127 127),Z1770,Z1770⟩,⟨Z2507,Z5956,Z2507,Z2507⟩,⟨Z3496,Z7528,Z3496,Z3496⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4774 u78 78) u87 87) u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1969,(R (R Z5464 u91 91) u106 106),Z1969,Z1969⟩,⟨(R u117 Z2737 117),Z6184,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4026 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1151 u31 31),(R Z4880 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2235,Z5677,Z2235,Z2235⟩,⟨(R u121 Z2974 121),Z6514,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4348 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1470 u31 31),(R (R Z5182 u86 86) u127 127),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2407,(R Z5786 u106 106),Z2407,Z2407⟩,⟨Z3321,Z6871,Z3321,Z3321⟩⟩,⟨⟨Z609,Z4642,Z609,Z609⟩,⟨(R u4 Z1825 4),Z5360,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2601,Z6006,Z2601,Z2601⟩,Z3563⟩,⟨⟨(R u65 Z849 65),(R Z4792 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2008,(R (R Z5493 u91 91) u127 127),Z2008,Z2008⟩,⟨(R u53 Z2760 53),Z6262,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4134 u86 86) u93 93),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1254 57),(R (R Z4903 u78 78) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2268,(R Z5707 u127 127),Z2268,Z2268⟩,⟨(R u121 Z3027 121),Z6602,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4417 u93 93) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u93 93),(R (R Z5233 u87 87) u93 93),(R (R (R Z1551 u78 78) u86 86) u93 93),(R (R (R Z1551 u78 78) u86 86) u93 93)⟩,⟨(R u79 Z2445 79),(R Z5815 u127 127),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3375,Z7072,Z3375,Z3375⟩⟩,⟨⟨Z664,(R Z4692 u127 127),Z664,Z664⟩,⟨(R u68 Z1860 68),Z5387,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2660,Z6060,Z2660,Z2660⟩,Z3594⟩,⟨⟨(R Z916 u86 86),(R (R Z4811 u78 78) u91 91),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2052,(R Z5527 u93 93),Z2052,Z2052⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6326,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z938,(R (R Z4817 u78 78) u93 93),Z938,Z938⟩,⟨(R u120 Z2062 120),(R Z5540 u93 93),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2897 120),Z6351,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4162 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1299,(R (R Z5071 u86 86) u87 87),Z1299,Z1299⟩,⟨Z2278,(R Z5712 u106 106),Z2278,Z2278⟩,⟨(R u64 Z3063 64),Z6622,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z440,(R Z4474 u106 106),Z440,Z440⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5256 u87 87),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u46 Z2458 46),Z5821,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3385,Z7089,Z3385,Z3385⟩⟩,⟨⟨Z669,(R Z4706 u127 127),Z669,Z669⟩,⟨(R u53 Z1874 53),Z5394,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2668,Z6072,Z2668,Z2668⟩,Z3621⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3890,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R (R Z4848 u78 78) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2126 121),(R (R Z5565 u93 93) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2930 121),Z6409,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z249,(R Z4228 u87 87),Z249,Z249⟩,⟨Z1337,(R (R Z5113 u86 86) u93 93),Z1337,Z1337⟩,⟨(R Z2346 u110 110),(R Z5737 u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3104 u128 128),Z6733,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z523,Z4548,Z523,Z523⟩,⟨Z1726,(R Z5285 u87 87),Z1726,Z1726⟩,⟨(R u64 Z2474 64),Z5855,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3445,Z7447,Z3445,Z3445⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R (R Z4760 u78 78) u86 86),(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨(R u46 Z1935 46),(R (R Z5429 u91 91) u93 93),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u120 Z2710 120),Z6130,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4002 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R Z4866 u78 78) u106 106),(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨Z2210,Z5661,Z2210,Z2210⟩,⟨Z2946,Z6464,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z340 4),Z4294,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1419 u32 32),(R Z5162 u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u46 Z2363 46),(R (R Z5767 u106 106) u127 127),(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R u64 Z3219 64),Z6793,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4592,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1789,(R Z5325 u91 91),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5970,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3505,Z7730,Z3505,Z3505⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4779 u78 78) u87 87),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1975 u110 110),(R (R (R Z5472 u91 91) u106 106) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2742 117),Z6202,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4037 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1183,(R Z4886 u78 78),Z1183,Z1183⟩,⟨Z2240,Z5685,Z2240,Z2240⟩,⟨Z2999,Z6541,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4366 u91 91) u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1505,(R (R Z5192 u86 86) u127 127),Z1505,Z1505⟩,⟨Z2418,Z5793,Z2418,Z2418⟩,⟨Z3337,Z6941,Z3337,Z3337⟩⟩,⟨⟨Z653,Z4653,Z653,Z653⟩,⟨(R u4 Z1834 4),Z5367,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2609,Z6030,Z2609,Z2609⟩,Z3575⟩,⟨⟨Z882,(R (R Z4798 u78 78) u127 127),Z882,Z882⟩,⟨Z2020,(R Z5500 u91 91),Z2020,Z2020⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6298,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z966 u87 87),(R (R Z4821 u78 78) u93 93),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u120 Z2070 120),(R (R Z5545 u93 93) u106 106),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6364,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4182 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1310,(R Z5081 u86 86),Z1310,Z1310⟩,⟨(R Z2290 u106 106),Z5717,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3071 64),Z6644,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z464,Z4493,Z464,Z464⟩,⟨(R u96 Z1646 96),(R Z5266 u87 87),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u64 Z2462 64),Z5830,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3412,Z7118,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z732 79),Z4724,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u53 Z1888 53),Z5398,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2690,Z6082,Z2690,Z2690⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3966,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),(R Z4852 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u46 Z2147 46),(R (R Z5571 u93 93) u127 127),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2934 121),Z6422,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4246 u87 87),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1344,(R Z5136 u86 86),Z1344,Z1344⟩,⟨(R u46 Z2351 46),(R Z5752 u127 127),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6740,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z546,(R Z4564 u106 106),Z546,Z546⟩,⟨Z1736,(R Z5295 u87 87),Z1736,Z1736⟩,⟨Z2498,(R Z5867 u127 127),Z2498,Z2498⟩,⟨Z3471,Z7480,Z3471,Z3471⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4766 u78 78) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u46 Z1942 46),(R Z5445 u91 91),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2725 53),Z6144,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4010 u78 78) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R Z4870 u78 78),Z1093,Z1093⟩,⟨Z2220,(R Z5666 u106 106),Z2220,Z2220⟩,⟨(R u57 Z2951 57),Z6494,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4310 u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1433 96),(R Z5170 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u46 Z2367 46),(R Z5772 u106 106),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u64 Z3270 64),Z6829,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4616,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1813,(R Z5338 u93 93),Z1813,Z1813⟩,⟨Z2560,Z5982,Z2560,Z2560⟩,⟨Z3534,Z7846,Z3534,Z3534⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4784 u78 78) u91 91),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1982,(R Z5479 u91 91),Z1982,Z1982⟩,⟨(R u117 Z2747 117),Z6214,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4044 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z4892 u78 78),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2245,Z5691,Z2245,Z2245⟩,⟨(R u57 Z3003 57),Z6548,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4382 u93 93) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1509,(R Z5206 u87 87),Z1509,Z1509⟩,⟨(R u79 Z2431 79),Z5797,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3352,Z7042,Z3352,Z3352⟩⟩,⟨⟨Z657,(R Z4670 u127 127),Z657,Z657⟩,⟨Z1839,(R Z5375 u106 106),Z1839,Z1839⟩,⟨Z2623,Z6044,Z2623,Z2623⟩,Z3582⟩,⟨⟨Z892,(R (R (R Z4803 u78 78) u91 91) u106 106),Z892,Z892⟩,⟨Z2026,(R (R Z5507 u91 91) u127 127),Z2026,Z2026⟩,⟨(R u117 Z2787 117),Z6308,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R (R Z4839 u78 78) u106 106),Z970,Z970⟩,⟨Z2078,(R (R (R Z5550 u93 93) u106 106) u127 127),Z2078,Z2078⟩,⟨(R (R u120 Z2911 120) u128 128),Z6380,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4194 u87 87) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1317,(R (R Z5095 u86 86) u91 91),Z1317,Z1317⟩,⟨(R Z2294 u106 106),(R Z5724 u127 127),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3092,Z6666,Z3092,Z3092⟩⟩,⟨⟨(R Z490 u106 106),Z4508,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1680,(R (R Z5270 u87 87) u106 106),Z1680,Z1680⟩,⟨(R u64 (R u46 Z2466 46) 64),Z5840,(R u64 (R u46 Z2466 46) 64),(R u64 (R u46 Z2466 46) 64)⟩,⟨Z3420,Z7301,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z736 79),(R Z4732 u127 127),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u117 Z1907 117),Z5406,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2697 120),Z6106,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3984 u78 78) u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4857 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2189,(R Z5579 u93 93),Z2189,Z2189⟩,⟨(R u121 Z2938 121),Z6438,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4254 u91 91),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1364 u31 31),(R Z5146 u86 86),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u46 Z2355 46),(R Z5758 u106 106),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3158,Z6769,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z555 4),(R Z4570 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1764 u106 106),(R (R Z5302 u87 87) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5923,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3488,Z7504,Z3488,Z3488⟩⟩,⟨⟨Z758,(R (R (R Z4770 u78 78) u87 87) u93 93),Z758,Z758⟩,⟨Z1962,(R (R Z5453 u91 91) u127 127),Z1962,Z1962⟩,⟨(R u53 Z2732 53),Z6162,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4018 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1132,(R Z4876 u78 78),Z1132,Z1132⟩,⟨Z2225,(R (R Z5671 u106 106) u127 127),Z2225,Z2225⟩,⟨(R u57 Z2955 57),Z6508,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4330 u91 91) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1439 96),(R (R Z5177 u86 86) u127 127),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2403,(R (R Z5778 u106 106) u127 127),Z2403,Z2403⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z6843,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4628,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1817,Z5355,Z1817,Z1817⟩,⟨Z2583,Z5990,Z2583,Z2583⟩,Z3543⟩,⟨⟨(R u65 Z840 65),(R (R Z4789 u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1995,(R Z5488 u91 91),Z1995,Z1995⟩,⟨Z2753,Z6234,Z2753,Z2753⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4126 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1242 57),(R (R Z4897 u78 78) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2258,Z5700,Z2258,Z2258⟩,⟨(R u57 Z3013 57),Z6557,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4402 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1519,(R (R Z5216 u87 87) u91 91),Z1519,Z1519⟩,⟨Z2438,Z5805,Z2438,Z2438⟩,⟨Z3359,Z7065,Z3359,Z3359⟩⟩,⟨⟨(R u46 Z661 46),Z4686,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u68 Z1854 68),(R (R Z5381 u106 106) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2645,Z6054,Z2645,Z2645⟩,Z3589⟩,⟨⟨(R Z913 u86 86),(R (R Z4807 u78 78) u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2030,(R Z5523 u93 93),Z2030,Z2030⟩,⟨(R u53 Z2820 53),Z6318,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R Z4843 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 Z2095 57),(R Z5560 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2926 57),Z6402,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4212 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1328,(R (R Z5104 u86 86) u93 93),Z1328,Z1328⟩,⟨Z2321,Z5730,Z2321,Z2321⟩,⟨(R Z3100 u128 128),Z6682,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z514 u15 15),Z4522,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u65 Z1698 65),(R (R (R Z5276 u87 87) u106 106) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 (R u46 Z2470 46) 64),(R Z5846 u127 127),(R u64 (R u46 Z2470 46) 64),(R u64 (R u46 Z2470 46) 64)⟩,⟨Z3427,Z7418,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z740 79),(R (R (R Z4754 u78 78) u86 86) u93 93),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1924,Z5415,Z1924,Z1924⟩,⟨(R u120 Z2703 120),Z6118,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3990 u78 78) u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4861 u78 78) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2198,(R (R Z5586 u93 93) u127 127),Z2198,Z2198⟩,⟨(R u121 Z2942 121),Z6452,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z330 u87 87),Z4270,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1398,(R (R Z5154 u86 86) u106 106),Z1398,Z1398⟩,⟨(R u46 Z2359 46),(R Z5762 u106 106),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R (R Z3205 u110 110) u128 128),Z6783,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4585 u106 106) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1773,(R (R Z5312 u87 87) u127 127),Z1773,Z1773⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5957,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3498,Z7578,Z3498,Z3498⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4775 u78 78) u87 87),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R Z1971 u110 110),(R (R Z5465 u91 91) u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2738 117),Z6188,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4028 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1153 u31 31),(R Z4881 u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2236,Z5678,Z2236,Z2236⟩,⟨(R u121 Z2976 121),Z6524,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4349 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1471 u31 31),(R Z5185 u86 86),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2409,(R (R Z5787 u106 106) u127 127),Z2409,Z2409⟩,⟨Z3323,Z6875,Z3323,Z3323⟩⟩,⟨⟨(R Z621 u15 15),Z4644,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u4 Z1827 4),Z5361,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2602,Z6010,Z2602,Z2602⟩,Z3566⟩,⟨⟨(R u65 Z851 65),(R Z4793 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2009,(R Z5494 u91 91),Z2009,Z2009⟩,⟨(R u53 Z2761 53),Z6284,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4136 u86 86) u93 93),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5063 u86 86) u87 87) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2273,(R Z5708 u106 106),Z2273,Z2273⟩,⟨(R u121 Z3028 121),Z6606,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4418 u93 93) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R (R Z5234 u87 87) u93 93) u127 127),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R Z2448 u127 127),(R Z5816 u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3376,Z7076,Z3376,Z3376⟩⟩,⟨⟨(R u46 Z665 46),Z4701,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u68 Z1862 68),Z5388,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2661,Z6061,Z2661,Z2661⟩,Z3595⟩,⟨⟨Z917,(R (R (R Z4812 u78 78) u91 91) u127 127),Z917,Z917⟩,⟨(R Z2055 u56 56),(R Z5530 u93 93),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6330,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z940,(R (R Z4818 u78 78) u93 93),Z940,Z940⟩,⟨(R u120 Z2064 120),(R (R Z5542 u93 93) u106 106),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 Z2901 120),Z6358,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z175,(R Z4163 u86 86),Z175,Z175⟩,⟨Z1300,(R (R (R Z5072 u86 86) u87 87) u127 127),Z1300,Z1300⟩,⟨Z2285,(R Z5714 u106 106),Z2285,Z2285⟩,⟨(R u64 Z3065 64),Z6630,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z459,(R Z4476 u106 106),Z459,Z459⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z5257 u87 87) u127 127),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2459,(R Z5822 u127 127),Z2459,Z2459⟩,⟨Z3386,Z7090,Z3386,Z3386⟩⟩,⟨⟨(R u46 Z670 46),(R Z4707 u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u53 Z1879 53),Z5395,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2669,Z6074,Z2669,Z2669⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3891,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),(R (R Z4849 u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2128 121),(R Z5567 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2931 121),Z6410,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z250,(R Z4230 u87 87),Z250,Z250⟩,⟨Z1338,(R (R (R Z5114 u86 86) u93 93) u127 127),Z1338,Z1338⟩,⟨Z2347,Z5738,Z2347,Z2347⟩,⟨Z3105,Z6736,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z526 79),(R Z4552 u127 127),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1729,(R Z5289 u87 87),Z1729,Z1729⟩,⟨Z2485,(R Z5856 u127 127),Z2485,Z2485⟩,⟨Z3446,Z7448,Z3446,Z3446⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4761 u78 78) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1937,(R (R (R Z5430 u91 91) u93 93) u127 127),Z1937,Z1937⟩,⟨Z2716,Z6132,Z2716,Z2716⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4004 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1079,(R (R (R Z4867 u78 78) u106 106) u127 127),Z1079,Z1079⟩,⟨Z2212,(R Z5663 u106 106),Z2212,Z2212⟩,⟨(R u57 Z2948 57),Z6468,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4306,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1420 u32 32),(R Z5163 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2364 46),(R Z5768 u106 106),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R Z3237 u31 31),Z6798,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u68 Z580 68),Z4609,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1791,(R (R Z5326 u91 91) u127 127),Z1791,Z1791⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5974,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3527,Z7754,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4781 u78 78) u87 87),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1976 u110 110),(R Z5474 u91 91),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2743 117),Z6206,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3757⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4039 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1185,(R Z4887 u78 78),Z1185,Z1185⟩,⟨Z2241,(R Z5686 u127 127),Z2241,Z2241⟩,⟨(R u57 Z3000 57),Z6542,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4368 u91 91) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1506,(R (R Z5198 u87 87) u106 106),Z1506,Z1506⟩,⟨(R Z2423 u15 15),Z5794,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3339,Z6946,Z3339,Z3339⟩⟩,⟨⟨Z654,Z4656,Z654,Z654⟩,⟨(R u4 Z1836 4),Z5371,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2610,Z6032,Z2610,Z2610⟩,Z3577⟩,⟨⟨Z885,(R (R (R Z4799 u78 78) u91 91) u93 93),Z885,Z885⟩,⟨Z2021,(R Z5501 u91 91),Z2021,Z2021⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6300,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u91 91),(R (R Z4823 u78 78) u93 93),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u120 Z2072 120),(R (R Z5546 u93 93) u106 106),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2908 120),Z6370,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4184 u86 86),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1311,(R Z5085 u86 86),Z1311,Z1311⟩,⟨(R Z2291 u106 106),Z5718,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3072,Z6646,Z3072,Z3072⟩⟩,⟨⟨Z466,Z4494,Z466,Z466⟩,⟨(R u96 Z1649 96),(R (R Z5267 u87 87) u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2463,(R Z5831 u127 127),Z2463,Z2463⟩,⟨Z3413,Z7191,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z733 79),(R Z4726 u127 127),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u117 Z1900 117),Z5400,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2692 u56 56),Z6090,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3970 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),(R Z4853 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u46 Z2149 46),(R Z5575 u93 93),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2935 121),Z6424,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4248 u87 87),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1349,(R (R Z5137 u86 86) u127 127),Z1349,Z1349⟩,⟨(R u46 Z2352 46),(R Z5753 u106 106),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6743,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4566 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1760 u106 106),(R Z5296 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5868 u127 127),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3472,Z7491,Z3472,Z3472⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R (R (R Z4767 u78 78) u86 86) u127 127),(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,⟨Z1951,(R Z5446 u91 91),Z1951,Z1951⟩,⟨(R u53 Z2726 53),Z6148,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4012 u78 78) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R Z4873 u78 78),Z1098,Z1098⟩,⟨Z2222,(R Z5667 u106 106),Z2222,Z2222⟩,⟨(R u57 Z2952 57),Z6496,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4314 u91 91) u93 93),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1435,(R (R Z5171 u86 86) u127 127),Z1435,Z1435⟩,⟨(R u46 Z2368 46),(R (R Z5773 u106 106) u127 127),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u64 Z3276 64),Z6836,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4620 u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1814,(R (R Z5339 u93 93) u127 127),Z1814,Z1814⟩,⟨Z2576,Z5984,Z2576,Z2576⟩,Z3538⟩,⟨⟨(R u96 Z803 96),(R (R Z4785 u78 78) u93 93),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1984,(R Z5481 u91 91),Z1984,Z1984⟩,⟨(R u117 Z2749 117),Z6222,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4046 u78 78) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z4893 u78 78) u127 127),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2248,(R Z5692 u127 127),Z2248,Z2248⟩,⟨(R u57 Z3010 57),Z6549,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4390 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1510,(R (R Z5207 u87 87) u127 127),Z1510,Z1510⟩,⟨Z2432,Z5800,Z2432,Z2432⟩,⟨Z3353,Z7053,Z3353,Z3353⟩⟩,⟨⟨Z658,(R Z4672 u127 127),Z658,Z658⟩,⟨(R u68 Z1848 68),(R Z5376 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,Z6046,Z2634,Z2634⟩,Z3583⟩,⟨⟨Z899,(R (R Z4804 u78 78) u91 91),Z899,Z899⟩,⟨Z2027,(R (R Z5508 u91 91) u127 127),Z2027,Z2027⟩,⟨(R u53 Z2817 53),Z6309,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R Z4840 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2083,(R Z5551 u93 93),Z2083,Z2083⟩,⟨(R u57 Z2917 57),Z6382,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4196 u87 87) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1319,(R (R Z5096 u86 86) u91 91),Z1319,Z1319⟩,⟨Z2295,Z5725,Z2295,Z2295⟩,⟨Z3094,Z6678,Z3094,Z3094⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4510 u127 127),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u65 Z1689 65),(R (R Z5271 u87 87) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2467 46),Z5841,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3422,Z7304,Z3422,Z3422⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R (R (R Z4751 u78 78) u86 86) u87 87),(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨(R u117 Z1911 117),(R Z5407 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2698 120),Z6110,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3986 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4858 u78 78) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2193,(R (R Z5580 u93 93) u127 127),Z2193,Z2193⟩,⟨(R u121 Z2939 121),Z6440,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4258 u93 93),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1367 u31 31),(R (R Z5149 u86 86) u106 106),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u46 Z2356 46),(R Z5759 u106 106),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u64 (R u46 Z3170 46) 64),Z6776,(R u64 (R u46 Z3170 46) 64),(R u64 (R u46 Z3170 46) 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4578 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1765,(R (R Z5306 u87 87) u127 127),Z1765,Z1765⟩,⟨(R Z2505 u128 128),Z5927,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3489,Z7512,Z3489,Z3489⟩⟩,⟨⟨Z773,(R (R Z4772 u78 78) u87 87),Z773,Z773⟩,⟨Z1963,(R (R Z5454 u91 91) u106 106),Z1963,Z1963⟩,⟨(R u53 Z2735 53),Z6176,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4022 u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1135,(R Z4877 u78 78),Z1135,Z1135⟩,⟨Z2230,Z5672,Z2230,Z2230⟩,⟨(R u57 Z2956 57),Z6512,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4344 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1444 u91 91),(R Z5180 u86 86),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2404,(R Z5781 u106 106),Z2404,Z2404⟩,⟨Z3317,Z6845,Z3317,Z3317⟩⟩,⟨⟨Z595,Z4629,Z595,Z595⟩,⟨Z1818,Z5356,Z1818,Z1818⟩,⟨Z2585,Z5998,Z2585,Z2585⟩,Z3546⟩,⟨⟨(R u65 Z843 65),(R Z4790 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1998,(R Z5491 u91 91),Z1998,Z1998⟩,⟨(R u53 Z2758 53),Z6253,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4128 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1248 57),(R Z4901 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2264,Z5705,Z2264,Z2264⟩,⟨(R u57 Z3014 57),Z6561,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4414 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1520,(R (R Z5220 u87 87) u91 91),Z1520,Z1520⟩,⟨(R u79 Z2440 79),Z5809,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3372,Z7070,Z3372,Z3372⟩⟩,⟨⟨(R u46 Z662 46),Z4688,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u68 Z1857 68),Z5382,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2648,Z6056,Z2648,Z2648⟩,Z3591⟩,⟨⟨Z914,(R (R Z4808 u78 78) u91 91),Z914,Z914⟩,⟨Z2031,(R Z5524 u93 93),Z2031,Z2031⟩,⟨(R u53 Z2821 53),Z6320,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z4844 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2121 121),(R Z5561 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2927 57),Z6404,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4214 u87 87) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1330,(R (R Z5108 u86 86) u93 93),Z1330,Z1330⟩,⟨(R Z2342 u110 110),(R Z5731 u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3101 u128 128),Z6716,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z515 u15 15),Z4528,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1700 65),(R Z5277 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2471 64),Z5850,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3428,Z7429,Z3428,Z3428⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R (R Z4756 u78 78) u86 86),(R u95 (R u79 Z741 79) 95),(R u95 (R u79 Z741 79) 95)⟩,⟨Z1925,(R Z5416 u127 127),Z1925,Z1925⟩,⟨(R u120 Z2704 120),Z6125,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3652⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3992 u78 78) u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4862 u78 78) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2202,(R Z5653 u106 106),Z2202,Z2202⟩,⟨(R u121 Z2943 121),Z6453,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z334,(R Z4274 u106 106),Z334,Z334⟩,⟨Z1404,(R (R Z5155 u86 86) u106 106),Z1404,Z1404⟩,⟨(R u46 Z2360 46),(R Z5763 u106 106),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R Z3206 u128 128),Z6785,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4586 u106 106) u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1782,(R Z5319 u91 91),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5958,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3500,Z7649,Z3500,Z3500⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4776 u78 78) u87 87),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R Z1972 u110 110),(R (R Z5466 u91 91) u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2739 117),Z6193,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4029 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1154 u31 31),(R (R Z4882 u78 78) u127 127),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2237,(R Z5679 u127 127),Z2237,Z2237⟩,⟨(R u121 Z2977 121),Z6537,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4350 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1472,(R (R Z5186 u86 86) u127 127),Z1472,Z1472⟩,⟨Z2412,(R (R Z5788 u106 106) u127 127),Z2412,Z2412⟩,⟨Z3325,Z6887,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z638 79),(R Z4648 u127 127),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u4 Z1828 4),(R Z5362 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2605,Z6018,Z2605,Z2605⟩,Z3568⟩,⟨⟨Z859,(R Z4794 u78 78),Z859,Z859⟩,⟨Z2010,(R Z5496 u91 91),Z2010,Z2010⟩,⟨(R u53 Z2762 53),Z6286,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4142 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1271 121),(R (R Z5064 u86 86) u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2274,(R Z5709 u106 106),Z2274,Z2274⟩,⟨(R u121 Z3039 121),Z6610,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4419 u93 93) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z5248 u87 87) u106 106),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2454,Z5817,Z2454,Z2454⟩,⟨Z3380,Z7077,Z3380,Z3380⟩⟩,⟨⟨Z666,Z4702,Z666,Z666⟩,⟨(R u68 Z1863 68),(R Z5389 u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2662,Z6062,Z2662,Z2662⟩,Z3596⟩,⟨⟨Z922,(R (R Z4814 u78 78) u93 93),Z922,Z922⟩,⟨Z2058,(R (R Z5531 u93 93) u127 127),Z2058,Z2058⟩,⟨(R u117 Z2844 117),Z6340,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z941,(R (R Z4819 u78 78) u93 93),Z941,Z941⟩,⟨(R u120 Z2066 120),(R (R Z5543 u93 93) u106 106),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 Z2904 120),Z6361,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4169 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1302,(R (R Z5074 u86 86) u93 93),Z1302,Z1302⟩,⟨Z2287,(R Z5715 u106 106),Z2287,Z2287⟩,⟨(R u64 Z3069 64),Z6634,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z461,Z4482,Z461,Z461⟩,⟨(R u96 Z1643 96),(R (R Z5258 u87 87) u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u64 Z2460 64),Z5826,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3388,Z7099,Z3388,Z3388⟩⟩,⟨⟨(R u46 Z671 46),(R Z4708 u127 127),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u53 Z1883 53),(R Z5396 u127 127),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2680,Z6076,Z2680,Z2680⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3892,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),(R Z4850 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2140,(R Z5569 u93 93),Z2140,Z2140⟩,⟨(R u121 Z2932 121),Z6412,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z251,(R Z4232 u87 87),Z251,Z251⟩,⟨Z1339,(R (R Z5128 u86 86) u106 106),Z1339,Z1339⟩,⟨(R u46 Z2349 46),Z5741,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6737,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4558 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1734,(R Z5290 u87 87),Z1734,Z1734⟩,⟨Z2487,Z5860,Z2487,Z2487⟩,⟨Z3469,Z7474,Z3469,Z3469⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),(R (R Z4762 u78 78) u86 86),(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,⟨(R u46 Z1938 46),(R Z5443 u91 91),(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R u53 Z2722 53),Z6138,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4006 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,(R Z4868 u78 78),Z1087,Z1087⟩,⟨Z2216,(R Z5664 u106 106),Z2216,Z2216⟩,⟨(R u57 Z2949 57),Z6484,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4308,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1431 96),(R (R Z5164 u86 86) u127 127),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u46 Z2365 46),(R Z5769 u106 106),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u64 Z3265 64),Z6803,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4612,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1805,(R Z5333 u93 93),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5978,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3530,Z7760,Z3530,Z3530⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4782 u78 78) u87 87),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1977,(R Z5475 u91 91),Z1977,Z1977⟩,⟨(R u117 Z2744 117),Z6208,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4040 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z4888 u78 78) u127 127),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2242,Z5687,Z2242,Z2242⟩,⟨(R u57 Z3001 57),Z6544,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z387,(R Z4374 u93 93),Z387,Z387⟩,⟨Z1507,(R Z5199 u87 87),Z1507,Z1507⟩,⟨Z2428,(R Z5795 u127 127),Z2428,Z2428⟩,⟨Z3341,Z6977,Z3341,Z3341⟩⟩,⟨⟨Z655,Z4666,Z655,Z655⟩,⟨(R u4 Z1837 4),(R Z5373 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2611,Z6034,Z2611,Z2611⟩,Z3579⟩,⟨⟨Z887,(R (R Z4801 u78 78) u91 91),Z887,Z887⟩,⟨Z2024,(R (R Z5502 u91 91) u127 127),Z2024,Z2024⟩,⟨(R u117 Z2784 117),Z6304,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z4824 u78 78) u93 93),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u120 Z2073 120),(R (R Z5548 u93 93) u106 106),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u120 Z2909 120) u128 128),Z6372,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4186 u86 86) u127 127),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1313,(R Z5086 u86 86),Z1313,Z1313⟩,⟨(R Z2292 u106 106),Z5719,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3076,Z6654,Z3076,Z3076⟩⟩,⟨⟨(R Z487 u78 78),Z4502,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5268 u87 87) u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u64 Z2464 64),Z5835,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3417,Z7197,Z3417,Z3417⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R Z4728 u127 127),(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨(R u117 Z1903 117),Z5401,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2693 120),Z6092,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3978 u78 78) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),(R Z4854 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2151,(R (R Z5576 u93 93) u127 127),Z2151,Z2151⟩,⟨(R u121 Z2936 121),Z6428,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4250 u87 87) u127 127),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1355,(R (R Z5138 u86 86) u106 106),Z1355,Z1355⟩,⟨(R u46 Z2353 46),(R Z5754 u106 106),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6745,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4568 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1761,(R (R Z5297 u87 87) u127 127),Z1761,Z1761⟩,⟨(R Z2502 u110 110),(R Z5872 u127 127),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3473,Z7493,Z3473,Z3473⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R (R Z4768 u78 78) u87 87),(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,⟨Z1954,(R Z5447 u91 91),Z1954,Z1954⟩,⟨(R u53 Z2728 53),Z6150,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4013 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,(R Z4874 u78 78),Z1100,Z1100⟩,⟨Z2223,(R Z5669 u106 106),Z2223,Z2223⟩,⟨(R u57 Z2953 57),Z6502,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4322 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1436,(R Z5175 u86 86),Z1436,Z1436⟩,⟨Z2401,(R Z5776 u106 106),Z2401,Z2401⟩,⟨(R u64 (R Z3285 u56 56) 64),Z6840,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4624,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1815,(R Z5353 u106 106),Z1815,Z1815⟩,⟨Z2581,Z5986,Z2581,Z2581⟩,Z3539⟩,⟨⟨(R u96 Z804 96),(R Z4787 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1986,(R Z5485 u91 91),Z1986,Z1986⟩,⟨(R u117 Z2751 117),Z6224,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4048 u78 78) u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1235,(R Z4895 u78 78),Z1235,Z1235⟩,⟨Z2254,Z5696,Z2254,Z2254⟩,⟨(R u57 Z3011 57),Z6550,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4396 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1517,(R (R Z5211 u87 87) u91 91),Z1517,Z1517⟩,⟨(R u79 Z2434 79),(R Z5801 u127 127),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3355,Z7058,Z3355,Z3355⟩⟩,⟨⟨(R u46 Z659 46),Z4674,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u68 Z1851 68),(R Z5379 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2635,Z6050,Z2635,Z2635⟩,Z3585⟩,⟨⟨Z905,(R (R Z4805 u78 78) u91 91),Z905,Z905⟩,⟨Z2028,(R Z5521 u93 93),Z2028,Z2028⟩,⟨(R u53 Z2818 53),Z6310,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R Z4841 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2086 57),(R Z5557 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2921 57),Z6384,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4198 u87 87) u93 93),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1322,(R (R Z5100 u86 86) u91 91),Z1322,Z1322⟩,⟨(R u46 Z2299 46),Z5726,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3098,Z6680,Z3098,Z3098⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4514 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u65 Z1692 65),(R (R Z5274 u87 87) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 (R u46 Z2468 46) 64),(R Z5842 u127 127),(R u64 (R u46 Z2468 46) 64),(R u64 (R u46 Z2468 46) 64)⟩,⟨Z3424,Z7343,Z3424,Z3424⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4752 u78 78) u86 86),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u117 Z1914 117),Z5410,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2699 120),Z6112,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3987 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4859 u78 78) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2194,(R Z5584 u93 93),Z2194,Z2194⟩,⟨(R u121 Z2940 121),Z6442,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4260 u93 93),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1394,(R (R Z5150 u86 86) u106 106),Z1394,Z1394⟩,⟨(R u46 Z2357 46),(R (R Z5760 u106 106) u127 127),(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u64 (R u46 Z3174 46) 64),Z6781,(R u64 (R u46 Z3174 46) 64),(R u64 (R u46 Z3174 46) 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4582 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1768,(R Z5310 u87 87),Z1768,Z1768⟩,⟨(R (R Z2506 u110 110) u128 128),Z5954,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3495,Z7524,Z3495,Z3495⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4773 u78 78) u87 87),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1966,(R Z5462 u91 91),Z1966,Z1966⟩,⟨(R u53 Z2736 53),Z6182,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4024 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1139,(R Z4878 u78 78),Z1139,Z1139⟩,⟨Z2233,Z5673,Z2233,Z2233⟩,⟨(R u121 Z2973 121),Z6513,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4346 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1469 u31 31),(R Z5181 u86 86),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2406,(R (R Z5782 u106 106) u127 127),Z2406,Z2406⟩,⟨Z3319,Z6857,Z3319,Z3319⟩⟩,⟨⟨Z599,Z4638,Z599,Z599⟩,⟨(R u4 Z1822 4),Z5357,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2598,Z6002,Z2598,Z2598⟩,Z3548⟩,⟨⟨(R u65 Z845 65),(R Z4791 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2004,(R Z5492 u91 91),Z2004,Z2004⟩,⟨(R u53 Z2759 53),Z6254,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4130 u86 86) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1253 57),(R (R Z4902 u78 78) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2267,(R Z5706 u127 127),Z2267,Z2267⟩,⟨(R u57 Z3015 57),Z6562,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4416 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1539 96),(R (R Z5229 u87 87) u93 93),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u79 Z2442 79),Z5814,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3373,Z7071,Z3373,Z3373⟩⟩,⟨⟨Z663,(R Z4690 u127 127),Z663,Z663⟩,⟨(R u68 Z1859 68),Z5383,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2649,Z6058,Z2649,Z2649⟩,Z3593⟩,⟨⟨(R Z915 u86 86),(R (R Z4810 u78 78) u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2032,(R Z5525 u93 93),Z2032,Z2032⟩,⟨(R u53 Z2822 53),Z6322,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3887,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R Z4846 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2123 121),(R Z5563 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),Z6406,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z228,(R Z4220 u87 87),Z228,Z228⟩,⟨Z1335,(R (R Z5109 u86 86) u93 93),Z1335,Z1335⟩,⟨(R Z2344 u110 110),Z5735,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3102,Z6719,Z3102,Z3102⟩⟩,⟨⟨Z517,Z4530,Z517,Z517⟩,⟨Z1706,(R Z5278 u87 87),Z1706,Z1706⟩,⟨Z2472,(R Z5852 u127 127),Z2472,Z2472⟩,⟨Z3430,Z7434,Z3430,Z3430⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4757 u78 78) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u46 Z1929 46),(R Z5417 u127 127),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2707,Z6126,Z2707,Z2707⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3994 u78 78) u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4863 u78 78) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2204,Z5655,Z2204,Z2204⟩,⟨(R u121 Z2944 121),Z6456,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4282,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1415 u32 32),(R (R (R Z5156 u86 86) u106 106) u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u46 Z2361 46),(R Z5765 u106 106),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R (R Z3207 u110 110) u128 128),Z6788,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4587 u106 106) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1787,(R Z5320 u91 91),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5962,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3501,Z7705,Z3501,Z3501⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4777 u78 78) u87 87),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1973,(R (R Z5470 u91 91) u106 106),Z1973,Z1973⟩,⟨(R u117 Z2740 117),Z6194,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4030 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1155 u31 31),(R Z4883 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2238,Z5680,Z2238,Z2238⟩,⟨(R u121 Z2979 121),Z6538,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4362 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1473 u31 31),(R Z5190 u86 86),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2413,Z5789,Z2413,Z2413⟩,⟨Z3331,Z6893,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z640 79),Z4650,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u4 Z1831 4),(R Z5363 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2607,Z6020,Z2607,Z2607⟩,Z3570⟩,⟨⟨Z864,(R Z4796 u78 78),Z864,Z864⟩,⟨Z2012,(R Z5497 u91 91),Z2012,Z2012⟩,⟨(R u53 Z2763 53),Z6294,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4150 u86 86) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z5065 u86 86) u87 87),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2275,(R Z5710 u106 106),Z2275,Z2275⟩,⟨(R (R Z3050 u91 91) u127 127),Z6618,(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4420 u93 93) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5250 u87 87),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u46 Z2456 46),Z5818,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3382,Z7079,Z3382,Z3382⟩⟩,⟨⟨(R u46 Z667 46),Z4704,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u68 Z1864 68),Z5390,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2663,Z6064,Z2663,Z2663⟩,Z3613⟩,⟨⟨Z926,(R (R Z4815 u78 78) u93 93),Z926,Z926⟩,⟨(R u120 Z2059 120),(R (R Z5532 u93 93) u106 106),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2891 120),Z6342,(R u120 Z2891 120),(R u120 Z2891 120)⟩,Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25897 ok25897)
