import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s25952 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424613) (lf 90119) (lf 90119)) (node (lf 26941189316623) (lf 113262583201856) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 7969633027961332547596) (lf 121510062301325) (lf 121510062301325)) (lf 15906513073)) (node (node (lf 3288604689) (lf 1144013269854748679) (lf 3288604689) (lf 3288604689)) (node (lf 16577257623) (lf 9298194958719975735382) (lf 16577257623) (lf 16577257623)) (node (lf 48934106488855) (lf 7969876223440722624526) (lf 48934106488855) (lf 48934106488855)) (lf 16577781975)) (node (node (lf 1302559) (lf 138549069316126) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 1022418280415428628) (lf 16980091053) (lf 16980091053)) (node (lf 69825364451359) (lf 936853181466918938) (lf 69825364451359) (lf 69825364451359)) (lf 3547567)) (node (node (lf 88255274414891845003001860) (lf 8412553066105004310580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1022425978204897318) (lf 1613893) (lf 1613893)) (node (lf 1908967) (lf 8191327247407931654200) (lf 1908967) (lf 1908967)) (lf 3424565))) (node (node (node (lf 122887) (lf 3539307) (lf 122887) (lf 122887)) (node (lf 1466419) (lf 8486529200181396406336) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 5534689832924518449166) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 679987)) (node (node (lf 46732801155093) (lf 1144019866924613639) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 139654889193596) (lf 16711622837) (lf 16711622837)) (node (lf 8191327264458147414166) (lf 8191102047635353419796) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905641238713)) (node (node (lf 52231030431771) (lf 9298086849239174463532) (lf 52231030431771) (lf 52231030431771)) (node (lf 12953575583) (lf 1022425977131155478) (lf 12953575583) (lf 12953575583)) (node (lf 140202699514015) (lf 7231979448788838760480) (lf 140202699514015) (lf 140202699514015)) (lf 3260687)) (node (node (lf 2751782949) (lf 12080283700) (lf 2751782949) (lf 2751782949)) (node (lf 12027736550504854511622) (lf 1022431476971077688) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 109412288176133264657432618) (lf 8191327249606954909756) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3547567))) (node (node (node (lf 5033271307) (lf 3391869) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286613) (lf 139651667968076) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535523155985) (lf 855761998686928910) (lf 44535523155985) (lf 44535523155985)) (lf 9224480056518695862450)) (node (node (lf 2214797335) (lf 17046683653) (lf 2214797335) (lf 2214797335)) (node (lf 1126003273486450858) (lf 1022413881831981068) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 52232909905947) (lf 6936696430122569564182) (lf 52232909905947) (lf 52232909905947)) (lf 2056379)) (node (node (lf 122606218043535) (lf 12080021550) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222010417) (lf 118753900298266) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876069) (lf 8117414159328276348964) (lf 1876069) (lf 1876069)) (lf 3408159)) (node (node (lf 12550774955) (lf 8043645209526441345082) (lf 12550774955) (lf 12550774955)) (node (lf 1908945) (lf 1022439173821022268) (lf 1908945) (lf 1908945)) (node (lf 8389501029) (lf 8191246189211708604484) (lf 8389501029) (lf 8389501029)) (lf 3457359))) (node (node (node (lf 43433863667727) (lf 810742494416699399) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 9372081009808703979598) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 7674638246268285353998) (lf 14698569875) (lf 14698569875)) (lf 16980549813)) (node (node (lf 10404369013426501148690) (lf 9371756724247253647390) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139101174472891) (lf 1022408384407977998) (lf 139101174472891) (lf 139101174472891)) (node (lf 51133398294605) (lf 8191291199919214952470) (lf 51133398294605) (lf 51133398294605)) (lf 1148555360443678942)) (node (node (lf 12886220958) (lf 1135020364117164078) (lf 12886220958) (lf 12886220958)) (node (lf 106115557171361) (lf 1130525562998865952) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731273252903) (lf 8191183127821809025072) (lf 57731273252903) (lf 57731273252903)) (lf 3227943)) (node (node (lf 90673421238059478307602444) (lf 117660227125306) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698504387) (lf 1044959921273897028) (lf 14698504387) (lf 14698504387)) (lf 8523735143) (lf 3211609)))) (node (node (node (node (lf 548875) (lf 3408231) (lf 548875) (lf 548875)) (node (lf 91277957943850287122169870) (lf 12885590080) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 7231844329804901122060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1071986469257216176)) (node (node (lf 1543675923) (lf 12482723845) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675349635222) (lf 138553095848026) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103367511432038939215151174) (lf 8117540248023215046670) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121147497)) (node (node (lf 52229017165851) (lf 1144008871808188460) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738356244511) (lf 1022424877485293588) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364353055) (lf 999917870841004058) (lf 69825364353055) (lf 69825364353055)) (lf 3227913)) (node (node (lf 98967590576290) (lf 8043645206227906461748) (lf 98967590576290) (lf 98967590576290)) (node (lf 11953868503918561476612) (lf 1044959919260631078) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 2040041) (lf 7969849227131725791292) (lf 2040041) (lf 2040041)) (lf 3211577))) (node (node (node (lf 139271) (lf 3391859) (lf 139271) (lf 139271)) (node (lf 3959840787) (lf 9372081002112122585152) (lf 3959840787) (lf 3959840787)) (node (lf 122609573945487) (lf 7969660050658608447502) (lf 122609573945487) (lf 122609573945487)) (lf 2007267)) (node (node (lf 12080816274) (lf 1144026463994478597) (lf 12080816274) (lf 12080816274)) (node (lf 1531963) (lf 9372081021903331885156) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 8191237155624174780436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1121531563521933496)) (node (node (lf 52231030431759) (lf 117659287601196) (lf 52231030431759) (lf 52231030431759)) (node (lf 17114325179) (lf 1022439171270885398) (lf 17114325179) (lf 17114325179)) (node (lf 1144036915530023070) (lf 8117450185926272122912) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3293461)) (node (node (lf 3288670245) (lf 125356405981236) (lf 3288670245) (lf 3288670245)) (node (lf 118211393151171) (lf 855787289937690684) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941707) (lf 7674728344649111994430) (lf 1941707) (lf 1941707)) (lf 3195205))) (node (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337380) (lf 9372062994310682837068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448525) (lf 999877188910268430) (lf 14027448525) (lf 14027448525)) (lf 8121131093)) (node (node (lf 5972893717) (lf 6641602572536254922782) (lf 5972893717) (lf 5972893717)) (node (lf 35738222026797) (lf 1022421578413490188) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608357357895706) (lf 8117288050842128351254) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8389369917)) (node (node (lf 999903581619609750) (lf 1135009369000722478) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362575921) (lf 1022407286104293408) (lf 4362575921) (lf 4362575921)) (node (lf 107598678076773038304280612) (lf 8191210142822503530532) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211553)) (node (node (lf 837764100167843978) (lf 9371810782835944980538) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5167996995) (lf 1022431477373730878) (lf 5167996995) (lf 5167996995)) (node (lf 8389500973) (lf 8191327260602071187536) (lf 8389500973) (lf 8389500973)) (lf 3244369))) (node (node (node (lf 10604372106) (lf 11543085061) (lf 10604372106) (lf 10604372106)) (node (lf 9002857885867424645268) (lf 15435874388) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 7305739393590442262542) (lf 48933972254741) (lf 48933972254741)) (lf 8121147495)) (node (node (lf 14832378005) (lf 9371810767442782191646) (lf 14832378005) (lf 14832378005)) (node (lf 12685107373) (lf 882783598934523918) (lf 12685107373) (lf 12685107373)) (node (lf 1567320846287716428) (lf 855771894291628058) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 9408965512754617893054)) (node (node (lf 11476967587) (lf 14630469678) (lf 11476967587) (lf 11476967587)) (node (lf 869299194305118384) (lf 1022418281489170468) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143297191) (lf 8191246178216592326704) (lf 131407143297191) (lf 131407143297191)) (lf 3391789)) (node (node (lf 97318390243469) (lf 126456320278586) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1022435876628267088) (lf 42336231399437) (lf 42336231399437)) (lf 8523735087) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3260777) (lf 1335435) (lf 1335435)) (node (lf 35737416622121) (lf 9371909865326282195008) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695823) (lf 7010609501709550452748) (lf 1695823) (lf 1695823)) (lf 958563)) (node (node (lf 10134659219) (lf 918839882200645639) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 136354743648356) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441748119) (lf 5903633724897170210836) (lf 119311441748119) (lf 119311441748119)) (lf 8121032761)) (node (node (lf 34636831121423) (lf 9371783753541599313964) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823350956063) (lf 1044959918052671508) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612375) (lf 7010501426313609642016) (lf 140202699612375) (lf 140202699612375)) (lf 3178765)) (node (node (lf 125356406571173) (lf 9371810779537410097204) (lf 125356406571173) (lf 125356406571173)) (node (lf 15369609413) (lf 1022424879364341808) (lf 15369609413) (lf 15369609413)) (node (lf 893003) (lf 7969876248729490063420) (lf 893003) (lf 893003)) (lf 3326265))) (node (node (node (lf 204817) (lf 3539315) (lf 204817) (lf 204817)) (node (lf 12148170899) (lf 1144026463994544204) (lf 12148170899) (lf 12148170899)) (node (lf 131405532684431) (lf 6936651389728249266190) (lf 131405532684431) (lf 131405532684431)) (lf 2023651)) (node (node (lf 84023517438318590189256710) (lf 688135) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124558541550665754) (lf 138001326563388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1549287205854937112) (lf 8560289130689348747284) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 1121530463204868280)) (node (node (lf 86441664369572064459407374) (lf 126455380754476) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 124805575901210) (lf 1581121) (lf 1581121)) (node (lf 827491) (lf 8191291205416773091360) (lf 827491) (lf 827491)) (lf 3227927)) (node (node (lf 7046832169) (lf 139650057355316) (lf 7046832169) (lf 7046832169)) (node (lf 1630405) (lf 891816086956720188) (lf 1630405) (lf 1630405)) (node (lf 1958091) (lf 8117504245614475083838) (lf 1958091) (lf 1958091)) (lf 3211591))) (node (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 119860592590926) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 7305631307199385174030) (lf 5839167571) (lf 5839167571)) (lf 8389566517)) (node (node (lf 50029859659795) (lf 9297933719155262193694) (lf 50029859659795) (lf 50029859659795)) (node (lf 68723570860077) (lf 972854491970469900) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610379350219) (lf 8191147084731138834454) (lf 122610379350219) (lf 122610379350219)) (lf 1139548161054703804)) (node (node (lf 35736342749201) (lf 12885426222) (lf 35736342749201) (lf 35736342749201)) (node (lf 4362543137) (lf 846764697520144416) (lf 4362543137) (lf 4362543137)) (node (lf 9003074085041039229124) (lf 8560289139485441769508) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359011)) (node (node (lf 33538393350181) (lf 927843783457488954) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521035) (lf 1130525565012131902) (lf 6107521035) (lf 6107521035)) (lf 1941709) (lf 3375445))) (node (node (node (lf 113260302033034) (lf 376839) (lf 113260302033034) (lf 113260302033034)) (node (lf 12819308695) (lf 1117018059967332436) (lf 12819308695) (lf 12819308695)) (node (lf 102762974726248130400632852) (lf 7010609502809062080526) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986798679)) (node (node (lf 12684796045) (lf 9371873817837565493278) (lf 12684796045) (lf 12684796045)) (node (lf 12953559221) (lf 972855591482097678) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 999887084514967578) (lf 16980353229) (lf 16980353229)) (lf 8389599297)) (node (node (lf 1351717) (lf 16912449582) (lf 1351717) (lf 1351717)) (node (lf 869298094524989600) (lf 1022425978070679588) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1908841) (lf 7231979461982978293816) (lf 1908841) (lf 1908841)) (lf 3408175)) (node (node (lf 130304812884109) (lf 8486529196882861523002) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132727140365) (lf 990910671921840216) (lf 51132727140365) (lf 51132727140365)) (lf 1958095) (lf 3490139)))) (node (node (node (node (lf 106501) (lf 3391851) (lf 106501) (lf 106501)) (node (lf 11215908654132681310224) (lf 126456722931776) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232238784527) (lf 8191210129628363997196) (lf 52232238784527) (lf 52232238784527)) (lf 974931)) (node (node (lf 14161207443) (lf 12885426181) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289616048152) (lf 138553901154406) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976631447) (lf 7969714097152671875092) (lf 122609976631447) (lf 122609976631447)) (lf 136905775456473)) (node (node (lf 34636696870935) (lf 112161729380396) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216607263) (lf 1022408384944848918) (lf 69823216607263) (lf 69823216607263)) (node (lf 140202699612319) (lf 8191147090228696973344) (lf 140202699612319) (lf 140202699612319)) (lf 3326221)) (node (node (lf 10847144904496058220550) (lf 113261777895476) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687948871) (lf 1022439173015715888) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 8191246184813662093372) (lf 909355) (lf 909355)) (lf 3473723))) (node (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 125358016593996) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125297806) (lf 8117243010447808053262) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2056403)) (node (node (lf 14429642899) (lf 16643981317) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559979) (lf 124803965206540) (lf 105016045559979) (lf 105016045559979)) (node (lf 16644776150) (lf 882787994900316182) (lf 16644776150) (lf 16644776150)) (lf 1007675)) (node (node (lf 105014166282383) (lf 9371972904725949218860) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592313) (lf 124807320944666) (lf 4362592313) (lf 4362592313)) (node (lf 1876195) (lf 8191345248612301635616) (lf 1876195) (lf 1876195)) (lf 3162395)) (node (node (lf 3020251171) (lf 9372062981116543303732) (lf 3020251171) (lf 3020251171)) (node (lf 1712325) (lf 972880880249536572) (lf 1712325) (lf 1712325)) (node (lf 2056363) (lf 8560262132181328658494) (lf 2056363) (lf 2056363)) (lf 3342663))) (node (node (node (lf 13758472331) (lf 3539327) (lf 13758472331) (lf 13758472331)) (node (lf 101716973625493) (lf 139651802185806) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698602707) (lf 8191075022739054264334) (lf 14698602707) (lf 14698602707)) (lf 16980582645)) (node (node (lf 50031738707987) (lf 6862999530218191224862) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723570810925) (lf 1044959917515800588) (lf 68723570810925) (lf 68723570810925)) (node (lf 1126021967399051466) (lf 7231979443291280621590) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 2089087)) (node (node (lf 1297071879269629968) (lf 13690830894) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115691389105) (lf 1022431475360464928) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074083391570215076) (lf 8191210143922015158310) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260709)) (node (node (lf 90671650296583557193433100) (lf 9371873833230728282170) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 972885278296047684) (lf 13758980235) (lf 13758980235)) (lf 15906676909) (lf 3359063))) (node (node (node (lf 5435957263) (lf 864790088797028359) (lf 5435957263) (lf 5435957263)) (node (lf 12819259543) (lf 136353804124246) (lf 12819259543) (lf 12819259543)) (node (lf 1761367) (lf 7969849201842958352398) (lf 1761367) (lf 1761367)) (lf 2040055)) (node (node (lf 103364831641740) (lf 119857371365406) (lf 103364831641740) (lf 103364831641740)) (node (lf 16980123837) (lf 1044959917650018318) (lf 16980123837) (lf 16980123837)) (node (lf 69825364451415) (lf 999900278654697498) (lf 69825364451415) (lf 69825364451415)) (lf 3260675)) (node (node (lf 55528894308389) (lf 1144039658134208558) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161584323) (lf 1044959919126413348) (lf 14161584323) (lf 14161584323)) (node (lf 1621361843598311464) (lf 8191237175415384080440) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3522863)) (node (node (lf 8707709976289488486540) (lf 9372080998813587701818) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 1022439175968505948) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040927441) (lf 3318163))))) (node (node (node (node (node (lf 155655) (lf 3457381) (lf 155655) (lf 155655)) (node (lf 34637904994319) (lf 8486430120989594075200) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793800333) (lf 8191029985643268849676) (lf 121509793800333) (lf 121509793800333)) (lf 15638077617)) (node (node (lf 5436088337) (lf 864793387331960839) (lf 5436088337) (lf 5436088337)) (node (lf 855785096216887446) (lf 125358956118106) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 65426915254295) (lf 8191237152325639897102) (lf 65426915254295) (lf 65426915254295)) (lf 2023655)) (node (node (lf 18144022454295) (lf 139648580960286) (lf 18144022454295) (lf 18144022454295)) (node (lf 9298023808194401697964) (lf 846758100450377748) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825364418639) (lf 990896377800671258) (lf 69825364418639) (lf 69825364418639)) (lf 3383707)) (node (node (lf 99517413499043) (lf 9371783757939645825076) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530505150531) (lf 1022431475763118118) (lf 55530505150531) (lf 55530505150531)) (node (lf 16712016101) (lf 8560289150480558047288) (lf 16712016101) (lf 16712016101)) (lf 3473717))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 3959857203) (lf 9298185939426093072448) (lf 3959857203) (lf 3959857203)) (node (lf 122609573945547) (lf 666610811921399822) (lf 122609573945547) (lf 122609573945547)) (lf 111830139851395718072385586)) (node (node (lf 10182836929063844724740) (lf 13690830853) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711688377) (lf 9150621013826612281444) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002144061571222) (lf 8191183112428646236180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905641107641)) (node (node (lf 34636696838159) (lf 9371873825534146887724) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114341567) (lf 1022431474689376278) (lf 17114341567) (lf 17114341567)) (node (lf 1144036915530088654) (lf 8191210140623480274976) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3293455)) (node (node (lf 3288670247) (lf 1026919677798547508) (lf 3288670247) (lf 3288670247)) (node (lf 14430101703) (lf 1022435875017654328) (lf 14430101703) (lf 14430101703)) (node (lf 1958125) (lf 8560262131081817030716) (lf 1958125) (lf 1958125)) (lf 3359043))) (node (node (node (lf 1812062219) (lf 3416479) (lf 1812062219) (lf 1812062219)) (node (lf 31339638464533) (lf 9298185946023162839116) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513254010252525584) (lf 882783596853805070) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 2007157)) (node (node (lf 5972893719) (lf 17046683655) (lf 5972893719) (lf 5972893719)) (node (lf 1126004372998078634) (lf 1022418279878557708) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232909840411) (lf 7010483406417541988374) (lf 52232909840411) (lf 52232909840411)) (lf 2072701)) (node (node (lf 122608365592719) (lf 1144013269854748718) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222010401) (lf 124809334456346) (lf 35738222010401) (lf 35738222010401)) (node (lf 59930430971941) (lf 8191201135623248773156) (lf 59930430971941) (lf 59930430971941)) (lf 3490079)) (node (node (lf 11611234443) (lf 105565599039546) (lf 11611234443) (lf 11611234443)) (node (lf 1908953) (lf 1044938474623098940) (lf 1908953) (lf 1908953)) (node (lf 7315693645) (lf 8191291225207982391364) (lf 7315693645) (lf 7315693645)) (lf 3490127))) (node (node (node (lf 81604190059559036492267526) (lf 837764092583575559) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424759956) (lf 14362001492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 981902380672499858) (lf 7969786151448175050766) (lf 981902380672499858) (lf 981902380672499858)) (lf 16443547829)) (node (node (lf 10404369013426501148682) (lf 102265185058846) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 103916399665325) (lf 1022413881966198798) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718605909) (lf 8191345243114743496726) (lf 68725718605909) (lf 68725718605909)) (lf 1148555360443678910)) (node (node (lf 2617548835) (lf 1144027563506122798) (lf 2617548835) (lf 2617548835)) (node (lf 106115557105825) (lf 1044959918857977888) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214782563847118798918) (lf 8191210149419573297200) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309863)) (node (node (lf 103915728511147) (lf 119859250413626) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504331) (lf 1022438074980466758) (lf 14698504331) (lf 14698504331)) (lf 7449927759) (lf 3227993)))) (node (node (node (node (lf 548899) (lf 3457383) (lf 548899) (lf 548899)) (node (lf 91277957943849737030778894) (lf 1144019866924777536) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898132620) (lf 8191075021639542636556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130857723101360)) (node (node (lf 1812111379) (lf 12482723847) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974287171734) (lf 139652607492186) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103367511432038939215151126) (lf 8191327224318187470862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 66528440295513)) (node (node (lf 18144022421519) (lf 98967589650476) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823350956091) (lf 1022431474555158548) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913148743045081579550) (lf 999920069864292378) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260681)) (node (node (lf 125355869642914) (lf 105565196386356) (lf 125355869642914) (lf 125355869642914)) (node (lf 11953940561512599404548) (lf 1022418282294476848) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 909421) (lf 8117423179721670639676) (lf 909421) (lf 909421)) (lf 3227961))) (node (node (node (lf 204807) (lf 3424627) (lf 204807) (lf 204807)) (node (lf 1482931) (lf 113263388508236) (lf 1482931) (lf 1482931)) (node (lf 122609439695047) (lf 8191020979543525720078) (lf 122609439695047) (lf 122609439695047)) (lf 2007251)) (node (node (lf 1237015) (lf 1144026463994478599) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 9372063008604333998182) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 8191246162823429537812) (lf 1777753) (lf 1777753)) (lf 1121531563521802424)) (node (node (lf 86441664369572614550798358) (lf 119858310889516) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 140200551866527) (lf 1130525562327777302) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144036915261587614) (lf 8191237162221244547104) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3326229)) (node (node (lf 3825541157) (lf 126455917625396) (lf 3825541157) (lf 3825541157)) (node (lf 127007486173379) (lf 1022421581634715708) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941675) (lf 8117450202418946539582) (lf 1941675) (lf 1941675)) (lf 3227973))) (node (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 9372081008709192351820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712335) (lf 6936696425724523053070) (lf 1712335) (lf 1712335)) (lf 8121131061)) (node (node (lf 3825475609) (lf 6862963501421172195358) (lf 3825475609) (lf 3825475609)) (node (lf 68723839311931) (lf 1022424876948422668) (lf 68723839311931) (lf 68723839311931)) (node (lf 104576584816600607743361050) (lf 8191075027137100775446) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 114852565098911132447113276)) (node (node (lf 999903581619609742) (lf 1144016568389681198) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4362575905) (lf 1022408385615937568) (lf 4362575905) (lf 4362575905)) (node (lf 107598678076771388835266596) (lf 8191237164420267802660) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244321)) (node (node (lf 1417261) (lf 112162668904506) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 972881979761164350) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 8191345275000580702288) (lf 7315497005) (lf 7315497005)) (lf 3260753))) (node (node (node (lf 113260302033034) (lf 105557411610631) (lf 113260302033034) (lf 113260302033034)) (node (lf 12819308723) (lf 16643981396) (lf 12819308723) (lf 12819308723)) (node (lf 51132995510293) (lf 7674674275065304383502) (lf 51132995510293) (lf 51132995510293)) (lf 8121147479)) (node (node (lf 12684894349) (lf 112160789856286) (lf 12684894349) (lf 12684894349)) (node (lf 139100906021037) (lf 1022424877082640398) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053766861) (lf 882793492458504218) (lf 139103053766861) (lf 139103053766861)) (lf 8523849849)) (node (node (lf 12013838499) (lf 15301640238) (lf 12013838499) (lf 12013838499)) (node (lf 869299194305118368) (lf 846766896543399972) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9076870068535266394310) (lf 8191291214212866113584) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440941)) (node (node (lf 103915728511117) (lf 136351925076026) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458688525) (lf 1022438075651555408) (lf 51132458688525) (lf 51132458688525)) (lf 7449731119) (lf 3391835)))) (node (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 35737416605737) (lf 119859653066816) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232238784583) (lf 8191201122429109239820) (lf 52232238784583) (lf 52232238784583)) (lf 958547)) (node (node (lf 12013707411) (lf 927847081589604359) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 138553766936676) (lf 66524816023605) (lf 66524816023605)) (node (lf 122610110881991) (lf 720657306387431444) (lf 122610110881991) (lf 122610110881991)) (lf 8120901689)) (node (node (lf 52229017165839) (lf 105564659515436) (lf 52229017165839) (lf 52229017165839)) (node (lf 34638576082975) (lf 124804636295190) (lf 34638576082975) (lf 34638576082975)) (node (lf 122610245099679) (lf 7231862355198526914592) (lf 122610245099679) (lf 122610245099679)) (lf 3195149)) (node (node (lf 1368103) (lf 112162266251316) (lf 1368103) (lf 1368103)) (node (lf 125358017388738) (lf 1022425978875985968) (lf 125358017388738) (lf 125358017388738)) (node (lf 892971) (lf 8117450201319434911804) (lf 892971) (lf 892971)) (lf 3359035))) (node (node (node (lf 335889) (lf 3252619) (lf 335889) (lf 335889)) (node (lf 1532083) (lf 117661435084876) (lf 1532083) (lf 1532083)) (node (lf 8781650092566125297862) (lf 7010438366023221690382) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023635)) (node (node (lf 10256777027746147745798) (lf 14362001413) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550600218) (lf 1022395190134030348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1549304248486510616) (lf 720658405899059222) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 1024123)) (node (node (lf 88521357582479) (lf 136350985551916) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356260897) (lf 124805710135322) (lf 35738356260897) (lf 35738356260897)) (node (lf 843875) (lf 8117540257918819696672) (lf 843875) (lf 843875)) (lf 3277079)) (node (node (lf 7046897705) (lf 9298185932829023305780) (lf 7046897705) (lf 7046897705)) (node (lf 1712327) (lf 1022425979681292348) (lf 1712327) (lf 1712327)) (node (lf 1958059) (lf 8191291221909447508030) (lf 1958059) (lf 1958059)) (lf 3227975))) (node (node (node (lf 9887652990688889487364) (lf 3441023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716973740181) (lf 125358150811726) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107603027) (lf 7674566188674247294990) (lf 6107603027) (lf 6107603027)) (lf 7852564565)) (node (node (lf 32437673615371) (lf 918821190502826014) (lf 32437673615371) (lf 32437673615371)) (node (lf 35738221977645) (lf 1022435872064864268) (lf 35738221977645) (lf 35738221977645)) (node (lf 122610245066955) (lf 6936804516513626652694) (lf 122610245066955) (lf 122610245066955)) (lf 1139548161054572732)) (node (node (lf 10625612834976808763408) (lf 1035933474257109038) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4362477601) (lf 1022420480244023328) (lf 4362477601) (lf 4362477601)) (node (lf 9003074085041039229092) (lf 8191147093527231856678) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424547)) (node (node (lf 26941055082509) (lf 113262180548666) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 1044959920871243838) (lf 13893214411) (lf 13893214411)) (lf 1941677) (lf 3424597))) (node (node (node (lf 1140973581) (lf 126450682675207) (lf 1140973581) (lf 1140973581)) (node (lf 16577454265) (lf 1144052852273938516) (lf 16577454265) (lf 16577454265)) (node (lf 102762974708232082422267924) (lf 7969840194643703595022) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17114800375)) (node (node (lf 14832279693) (lf 981871586225848350) (lf 14832279693) (lf 14832279693)) (node (lf 139101174472885) (lf 1022435872199081998) (lf 139101174472885) (lf 139101174472885)) (node (lf 138553297944780) (lf 999889283538255898) (lf 138553297944780) (lf 138553297944780)) (lf 3162371)) (node (node (lf 29140078338083) (lf 17046683694) (lf 29140078338083) (lf 29140078338083)) (node (lf 4765294659) (lf 1022431475628900388) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 7969849224932702535736) (lf 66527500755045) (lf 66527500755045)) (lf 3440943)) (node (node (lf 6936768500368374268044) (lf 9298185936127558189114) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132458639373) (lf 1022438076188426328) (lf 51132458639373) (lf 51132458639373)) (lf 17114718439) (lf 3539291)))) (node (node (node (node (lf 172037) (lf 3441003) (lf 172037) (lf 172037)) (node (lf 11215908654132547092496) (lf 136352327729216) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 52232104501263) (lf 8191237151226128269324) (lf 52232104501263) (lf 52232104501263)) (lf 974899)) (node (node (lf 945853788350218387) (lf 12885426183) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11511308769138242289688) (lf 139653412798566) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 118211661586583) (lf 8117288049742616723476) (lf 118211661586583) (lf 118211661586583)) (lf 136905775456441)) (node (node (lf 52228882915351) (lf 9371864818334892130348) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953575611) (lf 1022413882503069718) (lf 12953575611) (lf 12953575611)) (node (lf 140202699579599) (lf 6936804522011184791584) (lf 140202699579599) (lf 140202699579599)) (lf 3162383)) (node (node (lf 10847144907794660253702) (lf 8412643138097551884340) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12027664488512300269574) (lf 846777891659677752) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 811083) (lf 8117504244514963456060) (lf 811083) (lf 811083)) (lf 3506491))) (node (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 126457528238156) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125265038) (lf 8191029986742780477454) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1859795)) (node (node (lf 14429708439) (lf 16643981319) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150620029098) (lf 1022405085738827788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 972859988789903382) (lf 1794139) (lf 1794139)) (lf 2072827)) (node (node (lf 122606352326799) (lf 9371981911925203976236) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738356162593) (lf 124807723647002) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892579) (lf 8560289137286418513952) (lf 1892579) (lf 1892579)) (lf 3195163)) (node (node (lf 3959791659) (lf 9372080995515052818484) (lf 3959791659) (lf 3959791659)) (node (lf 1777861) (lf 1022435875286089788) (lf 1777861) (lf 1777861)) (node (lf 1663147) (lf 8191345265104976052286) (lf 1663147) (lf 1663147)) (lf 3375437))) (node (node (node (lf 13758734477) (lf 86864505847815) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025301) (lf 9298185947122674466894) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134467) (lf 7674584203072756809742) (lf 14430134467) (lf 14430134467)) (lf 16712114405)) (node (node (lf 50031738707979) (lf 98966650126366) (lf 50031738707979) (lf 50031738707979)) (node (lf 106115557187765) (lf 124804099424270) (lf 106115557187765) (lf 106115557187765)) (node (lf 1126020867820241098) (lf 8191210135125922136086) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 8523604031)) (node (node (lf 10625612834976808763408) (lf 1135019264605519918) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691389089) (lf 972865487086747680) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 8191237165519779430438) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 90673421238059478307651620) (lf 963872580610719802) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198019) (lf 1022435875822960708) (lf 13893198019) (lf 13893198019)) (lf 16980484301) (lf 3424599))) (node (node (node (lf 2214731789) (lf 12080021509) (lf 2214731789) (lf 2214731789)) (node (lf 12013854871) (lf 138552827412566) (lf 12013854871) (lf 12013854871)) (node (lf 52232775721031) (lf 8191210130727875624974) (lf 52232775721031) (lf 52232775721031)) (lf 17114783975)) (node (node (lf 120957017686156) (lf 125354929586206) (lf 120957017686156) (lf 120957017686156)) (node (lf 12685058221) (lf 1022405086275698708) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938719) (lf 990895278289027098) (lf 52232909938719) (lf 52232909938719)) (lf 3326211)) (node (node (lf 55528894341157) (lf 1144052852273938478) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 846767996055027750) (lf 13624729795) (lf 13624729795)) (node (lf 15638257893) (lf 7674737348549831868472) (lf 15638257893) (lf 15638257893)) (lf 3211569)) (node (node (lf 8707709974640019669132) (lf 7600977398250670227520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 1044959922884509788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040730801) (lf 3342687))))) (node (node (node (node (node (lf 548871) (lf 3506533) (lf 548871) (lf 548871)) (node (lf 34637770711055) (lf 9150512907644345892928) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 855760899175301132) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 130857723298000)) (node (node (lf 5436219409) (lf 963872580610506759) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287270054) (lf 126458467762266) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 65427317907527) (lf 7969885230639977381902) (lf 65427317907527) (lf 65427317907527)) (lf 2023639)) (node (node (lf 18144022454287) (lf 8486529181489698734110) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564735) (lf 1022420479438716948) (lf 1564735) (lf 1564735)) (node (lf 52232641437727) (lf 999903577189629978) (lf 52232641437727) (lf 52232641437727)) (lf 3178761)) (node (node (lf 125906229436579) (lf 7527136372163099492404) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042021443) (lf 1022439172344627238) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908965) (lf 7231979464182001549372) (lf 1908965) (lf 1908965)) (lf 3522869))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 3557187619) (lf 9371972915721065496640) (lf 3557187619) (lf 3557187619)) (node (lf 122609573945543) (lf 5903624714399380570126) (lf 122609573945543) (lf 122609573945543)) (lf 2023669)) (node (node (lf 10182981044251920580612) (lf 13690830855) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136902151184565) (lf 9371981942711529554020) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076770979996205891734) (lf 8191201126827155750932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136904835801273)) (node (node (lf 52228882882575) (lf 963864884029325356) (lf 52228882882575) (lf 52228882882575)) (node (lf 140200686117023) (lf 1022435872735952918) (lf 140200686117023) (lf 140200686117023)) (node (lf 1004422578034032798) (lf 8560145022098342395936) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3195157)) (node (node (lf 3825541159) (lf 117659824472116) (lf 3825541159) (lf 3825541159)) (node (lf 15503843527) (lf 1130525564609478712) (lf 15503843527) (lf 15503843527)) (node (lf 1941731) (lf 8191345264005464424508) (lf 1941731) (lf 1941731)) (lf 3490115))) (node (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 33538661720085) (lf 9371972922318135263308) (lf 33538661720085) (lf 33538661720085)) (node (lf 184723389923344) (lf 972855590743392270) (lf 184723389923344) (lf 184723389923344)) (lf 8389599349)) (node (node (lf 2214797333) (lf 1144040757645852679) (lf 2214797333) (lf 2214797333)) (node (lf 1548349) (lf 846753702403866636) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961290) (lf 7231844335302459260950) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8389501021)) (node (node (lf 855771900802154638) (lf 918836583665713198) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4362575929) (lf 124809468690458) (lf 4362575929) (lf 4362575929)) (node (lf 57731139018789) (lf 8560136017098110894116) (lf 57731139018789) (lf 57731139018789)) (lf 3522847)) (node (node (lf 12550758563) (lf 8412580091001303466042) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 1044959920737026108) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 8191345268403510935620) (lf 7315693613) (lf 7315693613)) (lf 3178833))) (node (node (node (lf 81605370651179753903570950) (lf 864785690750451719) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 9002839869819446395028) (lf 14630469716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133264076869) (lf 8191147080333092323342) (lf 51133264076869) (lf 51133264076869)) (lf 2023543)) (node (node (lf 10805747853) (lf 9297996769550045495326) (lf 10805747853) (lf 10805747853)) (node (lf 12685107381) (lf 846754801915494414) (lf 12685107381) (lf 12685107381)) (node (lf 68725718605901) (lf 8560289131788860375062) (lf 68725718605901) (lf 68725718605901)) (lf 1148555360443547838)) (node (node (lf 87650737709102135901454371) (lf 117653516222510) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115288670369) (lf 1022408385884373028) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214782563297027211302) (lf 8117450194722365145136) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326247)) (node (node (lf 97318390292621) (lf 9298140900131284402234) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1022439174492110918) (lf 1679437) (lf 1679437)) (lf 7449927727) (lf 3277145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 117660629778496) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 6936714439023520940044) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 130857454665904)) (node (node (lf 3422724115) (lf 1135009369000722439) (lf 3422724115) (lf 3422724115)) (node (lf 1107989973884518550) (lf 8486529214475047567450) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103367511432038939215052822) (lf 8191345238716696985614) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 66528440295481)) (node (node (lf 34636831121431) (lf 9371756731943835041836) (lf 34636831121431) (lf 34636831121431)) (node (lf 35738356146207) (lf 1022435872601735188) (lf 35738356146207) (lf 35738356146207)) (node (lf 12913288357382309134366) (lf 6789140497428692369440) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3293449)) (node (node (lf 125356406513826) (lf 8412580087702768582708) (lf 125356406513826) (lf 125356406513826)) (node (lf 11953940565910645915652) (lf 846773493613166640) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 893027) (lf 8191210156016643063868) (lf 893027) (lf 893027)) (lf 3277113))) (node (node (node (lf 335879) (lf 3473779) (lf 335879) (lf 335879)) (node (lf 12550840499) (lf 9371873843126332932172) (lf 12550840499) (lf 12550840499)) (node (lf 113813078204559) (lf 675618011176157198) (lf 113813078204559) (lf 113813078204559)) (lf 2007219)) (node (node (lf 47830836371475) (lf 1144027563506122757) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638576050203) (lf 9372081023002843512934) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882133) (lf 8191291198819703324692) (lf 66526426882133) (lf 66526426882133)) (lf 9187586568371679461560)) (node (node (lf 86441664369572614550798350) (lf 9371927868729675431980) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325151) (lf 1044959918186889238) (lf 17114325151) (lf 17114325151)) (node (lf 9371950412022486253726) (lf 7674737335355692335136) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162391)) (node (node (lf 7046766629) (lf 136351522422836) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 882808887701962812) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958115) (lf 8191237178713918963774) (lf 1958115) (lf 1958115)) (lf 3342661))) (node (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 93091568007182266614972436) (lf 13825114190) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1712333) (lf 7010483402019495477262) (lf 1712333) (lf 1712333)) (lf 8389566565)) (node (node (lf 5972959257) (lf 8043555122140730982430) (lf 5972959257) (lf 5972959257)) (node (lf 33539064504365) (lf 1022425976460066828) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825607806998102042) (lf 8191093041535610290198) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 139104664395965)) (node (node (lf 999903581552427150) (lf 927847081589604398) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35737953509409) (lf 1022413883174158368) (lf 35737953509409) (lf 35737953509409)) (node (lf 134705812644037) (lf 8191246171619522560036) (lf 134705812644037) (lf 134705812644037)) (lf 3277089)) (node (node (lf 33538124898341) (lf 9298077849736501100602) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302214723) (lf 1022435875420307518) (lf 5302214723) (lf 5302214723)) (node (lf 1941733) (lf 8560289168072744091736) (lf 1941733) (lf 1941733)) (lf 3293521))) (node (node (node (lf 13825597578) (lf 117653515911175) (lf 13825597578) (lf 13825597578)) (node (lf 12416606359) (lf 16912449620) (lf 12416606359) (lf 12416606359)) (node (lf 102762974726248130400632900) (lf 7969822180245194080270) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523800679)) (node (node (lf 14832377997) (lf 9371864810638310735902) (lf 14832377997) (lf 14832377997)) (node (lf 16980091067) (lf 1022425976594284558) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 972865486348091418) (lf 14832853197) (lf 14832853197)) (lf 8523849793)) (node (node (lf 11476983971) (lf 15435874350) (lf 11476983971) (lf 11476983971)) (node (lf 869299194305052832) (lf 1022420480512458788) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9076870068535266394278) (lf 7969840217733447778360) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457325)) (node (node (lf 130304812916909) (lf 138550948364346) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132727140421) (lf 1022439175163199568) (lf 51132727140421) (lf 51132727140421)) (lf 1958119) (lf 3440987)))) (node (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 35737416605713) (lf 9371927879724791709760) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523106831) (lf 7231979437793722482700) (lf 44535523106831) (lf 44535523106831)) (lf 958515)) (node (node (lf 14161191059) (lf 963875879145439239) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119897) (lf 139653278580836) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610110881943) (lf 999880487445151764) (lf 122610110881943) (lf 122610110881943)) (lf 66527500640313)) (node (node (lf 52231030448159) (lf 9298023798844391161900) (lf 52231030448159) (lf 52231030448159)) (node (lf 69823216705583) (lf 1022405086409916438) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612367) (lf 7969741125347505913888) (lf 140202699612367) (lf 140202699612367)) (lf 3244301)) (node (node (lf 10846892702916925472774) (lf 9298077846437966217268) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1630279) (lf 1022431476434206768) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 8191237177614407335996) (lf 909411) (lf 909411)) (lf 3391803))) (node (node (node (lf 335897) (lf 3408249) (lf 335897) (lf 335897)) (node (lf 1466531) (lf 119860458373196) (lf 1466531) (lf 1466531)) (node (lf 8191291231262545068174) (lf 7231799294908138962958) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023603)) (node (node (lf 10671546515) (lf 1144031961552699399) (lf 10671546515) (lf 10671546515)) (node (lf 94905178115550791936065562) (lf 1022398488668962828) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1549304248486494232) (lf 846759197344481302) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 1040507)) (node (node (lf 105014166282391) (lf 138550008840236) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356228145) (lf 124806381305882) (lf 35738356228145) (lf 35738356228145)) (node (lf 811075) (lf 8191327234213792120864) (lf 811075) (lf 811075)) (lf 3293463)) (node (node (lf 1400875) (lf 9371972909123995729972) (lf 1400875) (lf 1400875)) (node (lf 1777863) (lf 936852083230507068) (lf 1777863) (lf 1777863)) (node (lf 1859787) (lf 8560226103384309628990) (lf 1859787) (lf 1859787)) (lf 3260743))) (node (node (node (lf 9887797105876965343236) (lf 3473791) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916265447589) (lf 136353267253326) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 7969714093854136991758) (lf 6107619411) (lf 6107619411)) (lf 7852564533)) (node (node (lf 50029859659787) (lf 10603577374) (lf 50029859659787) (lf 50029859659787)) (node (lf 68723839311925) (lf 1022438071088152588) (lf 68723839311925) (lf 68723839311925)) (node (lf 9224371956933029675210) (lf 8117414151631694954518) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1139548160517701820)) (node (node (lf 1297054836638023696) (lf 1116998268757737518) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 106115691421873) (lf 1022421579755667488) (lf 106115691421873) (lf 106115691421873)) (node (lf 8707908163813707907236) (lf 8191183122324250886182) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178789)) (node (node (lf 33538393350157) (lf 8412643141396086767674) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 1022425980218163268) (lf 13758980291) (lf 13758980291)) (lf 16980484325) (lf 3473749))) (node (node (node (lf 2214731791) (lf 139646432821255) (lf 2214731791) (lf 2214731791)) (node (lf 12416508055) (lf 119861129461846) (lf 12416508055) (lf 12416508055)) (node (lf 102762974726246480931749908) (lf 8117414147233648443406) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712130791)) (node (node (lf 14832607381) (lf 10603888670) (lf 14832607381) (lf 14832607381)) (node (lf 12953559213) (lf 990869989991612430) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 999890383049900058) (lf 1826911) (lf 1826911)) (lf 3195139)) (node (node (lf 55528894275619) (lf 1035953265466703918) (lf 55528894275619) (lf 55528894275619)) (node (lf 97322144410151951708749891) (lf 1022438072698765348) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500738601) (lf 8191210153817619808312) (lf 66527500738601) (lf 66527500738601)) (lf 3457327)) (node (node (lf 8707709976289488486564) (lf 9371972912422530613306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 999917871176597592) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040911055) (lf 3342685)))) (node (node (node (node (lf 303109) (lf 3457387) (lf 303109) (lf 303109)) (node (lf 12953460909) (lf 138551351017536) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644900102929465358) (lf 8191291194421656813580) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 811091)) (node (node (lf 1220629) (lf 1026926274868150279) (lf 1220629) (lf 1220629)) (node (lf 94300641436780481642561560) (lf 138555109113976) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 122609976533143) (lf 8191075026037589147668) (lf 122609976533143) (lf 122609976533143)) (lf 136905775325369)) (node (node (lf 34636696870927) (lf 927836086876094508) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115691405471) (lf 846759199962005526) (lf 106115691405471) (lf 106115691405471)) (node (lf 122609976598687) (lf 8191183119025716002848) (lf 122609976598687) (lf 122609976598687)) (lf 3211535)) (node (node (lf 15503515811) (lf 9298086853637220974644) (lf 15503515811) (lf 15503515811)) (node (lf 12027736546106338197510) (lf 1022420481854636088) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 811051) (lf 8191291220809935880252) (lf 811051) (lf 811051)) (lf 3522875))) (node (node (node (lf 1812045835) (lf 3219847) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 136353133035596) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 720654007852548110) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1859763)) (node (node (lf 117658348609682) (lf 16912449541) (lf 117658348609682) (lf 117658348609682)) (node (lf 1126004373065261234) (lf 1022407284762116108) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 52233044189211) (lf 990874387567820822) (lf 52233044189211) (lf 52233044189211)) (lf 2089211)) (node (node (lf 122608365609119) (lf 9372062976718496792620) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592305) (lf 124807857881114) (lf 4362592305) (lf 4362592305)) (node (lf 1859779) (lf 7010609514903689986084) (lf 1859779) (lf 1859779)) (lf 3244315)) (node (node (lf 3959808043) (lf 864793388674187322) (lf 3959808043) (lf 3959808043)) (node (lf 1908933) (lf 990895278759051324) (lf 1908933) (lf 1908933)) (node (lf 9224444023323630321834) (lf 8560289153779092930622) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457357))) (node (node (node (lf 112161729912970) (lf 837756396002066439) (lf 112161729912970) (lf 112161729912970)) (node (lf 103915996881045) (lf 9371972923417646891086) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 7969732108252646506510) (lf 14430134419) (lf 14430134419)) (lf 16712114357)) (node (node (lf 10404224882845061103626) (lf 8412526032412612132894) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115557187757) (lf 1022405085873045518) (lf 106115557187757) (lf 106115557187757)) (node (lf 1126021967331868874) (lf 8191237156723686408214) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 69826438225983)) (node (node (lf 1297071879269580816) (lf 1144026463994478638) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 106115691323553) (lf 1022435873407041568) (lf 106115691323553) (lf 106115691323553)) (node (lf 65427989127239) (lf 8191246172719034187814) (lf 65427989127239) (lf 65427989127239)) (lf 3162407)) (node (node (lf 90673421238059478307651596) (lf 12482936890) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698537163) (lf 1022438074846249028) (lf 14698537163) (lf 14698537163)) (lf 16980484269) (lf 3473751))) (node (node (node (lf 3288473613) (lf 12080021511) (lf 3288473613) (lf 3288473613)) (node (lf 12819161239) (lf 139652339056726) (lf 12819161239) (lf 12819161239)) (node (lf 65427317923927) (lf 7305793436785970806798) (lf 65427317923927) (lf 65427317923927)) (lf 17114783959)) (node (node (lf 120958896832660) (lf 126454441230366) (lf 120958896832660) (lf 120958896832660)) (node (lf 139100905971885) (lf 1022407285298987028) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451407) (lf 999902477677985818) (lf 69825364451407) (lf 69825364451407)) (lf 3416479)) (node (node (lf 88253503491431971867082756) (lf 7084387492795500675124) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 1022420480646676518) (lf 14161600707) (lf 14161600707)) (node (lf 136904835916005) (lf 8191246182614638837816) (lf 136904835916005) (lf 136904835916005)) (lf 3309873)) (node (node (lf 8707709976289488437388) (lf 112163071557696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301381) (lf 1044959923018727518) (lf 121510062301381) (lf 121510062301381)) (lf 15906709713) (lf 3514795))))) (node (node (node (node (node (lf 155659) (lf 3539301) (lf 155659) (lf 155659)) (node (lf 91277957943850287122169894) (lf 9371873836529263165504) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117504253868195217548) (lf 999876089398640652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 130857723297968)) (node (node (lf 1204243) (lf 981886979388424199) (lf 1204243) (lf 1204243)) (node (lf 1107989974287270038) (lf 136354072559706) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232641372183) (lf 8191246159524894654478) (lf 52232641372183) (lf 52232641372183)) (lf 2039929)) (node (node (lf 34636831121435) (lf 11543101484) (lf 34636831121435) (lf 34636831121435)) (node (lf 35738356244527) (lf 1022421578950361108) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364418591) (lf 999907975236206618) (lf 69825364418591) (lf 69825364418591)) (lf 3211529)) (node (node (lf 125906229502117) (lf 864790090139303988) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 1130525563401519142) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712016101) (lf 7674701321951836094524) (lf 16712016101) (lf 16712016101)) (lf 3178809))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (node (lf 3959840803) (lf 9371981922920320254016) (lf 3959840803) (lf 3959840803)) (node (lf 114912858267791) (lf 7674512145478718750734) (lf 114912858267791) (lf 114912858267791)) (lf 2056437)) (node (node (lf 12147925139) (lf 1026932871938015239) (lf 12147925139) (lf 12147925139)) (node (lf 136352328261812) (lf 9372063007504822370404) (lf 136352328261812) (lf 136352328261812)) (node (lf 9076798002144061472918) (lf 8191210134026410508308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1121531563521933528)) (node (node (lf 52231030431767) (lf 11543412780) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325087) (lf 1022438071759241238) (lf 12819325087) (lf 12819325087)) (node (lf 1144036915530088606) (lf 7969876233336327274528) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3277077)) (node (node (lf 7046766631) (lf 119858847760436) (lf 7046766631) (lf 7046766631)) (node (lf 15503909063) (lf 1044959920468590648) (lf 15503909063) (lf 15503909063)) (node (lf 2056429) (lf 8560289152679581302844) (lf 2056429) (lf 2056429)) (lf 3178821))) (node (node (node (lf 11476770955) (lf 3473789) (lf 11476770955) (lf 11476770955)) (node (lf 93089501971846011145191444) (lf 9371981929517390020684) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 184723389906960) (lf 990869989521309710) (lf 184723389906960) (lf 184723389906960)) (lf 8121131109)) (node (node (lf 3825410069) (lf 1144052852273938439) (lf 3825410069) (lf 3825410069)) (node (lf 35738222026805) (lf 1022420478901846028) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825608357357961242) (lf 7969714098252183502870) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8389500989)) (node (node (lf 999887088878010510) (lf 12482723886) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 35738221944865) (lf 127558583386138) (lf 35738221944865) (lf 35738221944865)) (node (lf 107598678076773038304280644) (lf 7674701308757696561188) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178785)) (node (node (lf 12550758539) (lf 9298023806540972556346) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 1022424880303865918) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 8191327255104513048646) (lf 8389501005) (lf 8389501005)) (lf 3211601))) (node (node (node (lf 113810124955787) (lf 918828887084204039) (lf 113810124955787) (lf 113810124955787)) (node (lf 9002857884217955877012) (lf 15301640276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51133264076821) (lf 6936804512115580141582) (lf 51133264076821) (lf 51133264076821)) (lf 8523817079)) (node (node (lf 12684894357) (lf 105563719991326) (lf 12684894357) (lf 12684894357)) (node (lf 139100906021045) (lf 1022420479036063758) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718556749) (lf 846764694902669338) (lf 68725718556749) (lf 68725718556749)) (lf 1148555359906676926)) (node (node (lf 11208532131) (lf 688174) (lf 11208532131) (lf 11208532131)) (node (lf 7121298999747529801888) (lf 1022413883442593828) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108608413863) (lf 7674737344151785357360) (lf 128108608413863) (lf 128108608413863)) (lf 3375405)) (node (node (lf 103915728511141) (lf 125356808634426) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132458688581) (lf 1044959921408114758) (lf 51132458688581) (lf 51132458688581)) (lf 8523735119) (lf 3342681)))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 35737416622125) (lf 9298122889031309770816) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898083468) (lf 8191102043237306908684) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 129757943038128)) (node (node (lf 1812127763) (lf 1144016568389681159) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 126459138850916) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 675621309711040532) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8121032793)) (node (node (lf 52229017165847) (lf 102266124582956) (lf 52229017165847) (lf 52229017165847)) (node (lf 69823350956079) (lf 1022438071625023508) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245099727) (lf 6936714450018637217824) (lf 122610245099727) (lf 122610245099727)) (lf 3326217)) (node (node (lf 1026919682631049378) (lf 9298023803242437673012) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840311491) (lf 1022420481317765168) (lf 125907840311491) (lf 125907840311491)) (node (lf 1007725) (lf 8560145037491505184828) (lf 1007725) (lf 1007725)) (lf 3309881))) (node (node (node (lf 204805) (lf 3506547) (lf 204805) (lf 204805)) (node (lf 12148170915) (lf 13690896460) (lf 12148170915) (lf 12148170915)) (node (lf 122609439662223) (lf 5903633721598635327502) (lf 122609439662223) (lf 122609439662223)) (lf 2056439)) (node (node (lf 10256524826167014998022) (lf 1144027563506122759) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 94905178124558541550665770) (lf 9372081032898448162936) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865689) (lf 8191327227616722354196) (lf 66526426865689) (lf 66526426865689)) (lf 1121531562716496056)) (node (node (lf 86441664369572614550765582) (lf 125355869110316) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1144019871287689374) (lf 124805307432986) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1859683) (lf 8191246169420499304480) (lf 1859683) (lf 1859683)) (lf 3211543)) (node (node (lf 3825606697) (lf 138550545711156) (lf 3825606697) (lf 3825606697)) (node (lf 1035945575865442498) (lf 1022424880169648188) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2056431) (lf 8191246185913173721150) (lf 2056431) (lf 2056431)) (lf 3162439))) (node (node (node (lf 909820592747806859) (lf 3383707) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93091568025196665124454420) (lf 117661569302606) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728595) (lf 7231844330904412749838) (lf 1728595) (lf 1728595)) (lf 8389566549)) (node (node (lf 5973155865) (lf 94568603549726) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860085) (lf 1022431474018287628) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610379350227) (lf 8191102048734865047574) (lf 122610379350227) (lf 122610379350227)) (lf 1139548161054703836)) (node (node (lf 1318945) (lf 963875879145439278) (lf 1318945) (lf 1318945)) (node (lf 4362543153) (lf 1022418281220735008) (lf 4362543153) (lf 4362543153)) (node (lf 134705812644005) (lf 8191327236412815376420) (lf 134705812644005) (lf 134705812644005)) (lf 3326241)) (node (node (lf 24741897609229) (lf 9371864826031473524794) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107553867) (lf 1022439173955239998) (lf 6107553867) (lf 6107553867)) (lf 2072813) (lf 3342673))) (node (node (node (lf 13825720463) (lf 119852807602183) (lf 13825720463) (lf 13825720463)) (node (lf 12819308711) (lf 17046683732) (lf 12819308711) (lf 12819308711)) (node (lf 102762089264516544363790356) (lf 8191183109130111352846) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523800663)) (node (node (lf 14832607393) (lf 113260301500446) (lf 14832607393) (lf 14832607393)) (node (lf 106115557138605) (lf 1022431474152505358) (lf 106115557138605) (lf 106115557138605)) (node (lf 16980353243) (lf 990879885126008858) (lf 16980353243) (lf 16980353243)) (lf 8523817025)) (node (node (lf 8338730055520019054755) (lf 16643981358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 869299194036617376) (lf 1022424878559035428) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870067985174806694) (lf 8191201146618365050936) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522861)) (node (node (lf 130304007577741) (lf 139650460008506) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1044959922079203408) (lf 44535388872717) (lf 44535388872717)) (lf 2089199) (lf 3473755)))) (node (node (node (node (lf 106663500726410) (lf 3359083) (lf 106663500726410) (lf 106663500726410)) (node (lf 91880723694654925561987088) (lf 125357211287616) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 61029271347279) (lf 8117423153333391573004) (lf 61029271347279) (lf 61029271347279)) (lf 974947)) (node (node (lf 12013723795) (lf 981890277923356679) (lf 12013723795) (lf 12013723795)) (node (lf 11511056563710483300376) (lf 136354877866086) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 119311441649815) (lf 7231844334202947633172) (lf 119311441649815) (lf 119311441649815)) (lf 113643491687329514818043960)) (node (node (lf 17044242358287) (lf 9371810775139363586092) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705567) (lf 1022407285433204758) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245034143) (lf 8191102054232423186464) (lf 122610245034143) (lf 122610245034143)) (lf 3260685)) (node (node (lf 88859811084653856798556166) (lf 927840484922605620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834057990211) (lf 1022438073504071728) (lf 47834057990211) (lf 47834057990211)) (node (lf 909387) (lf 8117459208518689669180) (lf 909387) (lf 909387)) (lf 3440955))) (node (node (node (lf 9740061028098951397380) (lf 3424633) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 1466515) (lf 9371927886321861476428) (lf 1466515) (lf 1466515)) (node (lf 8781587041621250719886) (lf 7969669057857863204878) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2056419)) (node (node (lf 118208171532435) (lf 1144034160575987719) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124557991190806554) (lf 1022399588180606988) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885015) (lf 855766396733440022) (lf 16711885015) (lf 16711885015)) (lf 1007707)) (node (node (lf 122606352326807) (lf 139649520484396) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738356228129) (lf 103360737280026) (lf 35738356228129) (lf 35738356228129)) (node (lf 811043) (lf 8560262115688654241824) (lf 811043) (lf 811043)) (lf 3326231)) (node (node (lf 3154485291) (lf 9371981916323250487348) (lf 3154485291) (lf 3154485291)) (node (lf 1908935) (lf 1022431477239513148) (lf 1908935) (lf 1908935)) (node (lf 1859755) (lf 8191327250706466537534) (lf 1859755) (lf 1859755)) (lf 3293511))) (node (node (node (lf 11610988683) (lf 3506559) (lf 11610988683) (lf 11610988683)) (node (lf 103916265447573) (lf 138552290541646) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107586579) (lf 8117288046444081840142) (lf 6107586579) (lf 6107586579)) (lf 7852433461)) (node (node (lf 50031738740763) (lf 1134993975837835294) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723839311917) (lf 1022439170599796748) (lf 68723839311917) (lf 68723839311917)) (node (lf 1126021967399051474) (lf 8191201127926667378710) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 9335178535360133824700)) (node (node (lf 1297071879269629976) (lf 1135012667535654958) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 106115691421857) (lf 1022424878290599968) (lf 106115691421857) (lf 106115691421857)) (node (lf 9003056068993060733092) (lf 8191201136722760400934) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195173)) (node (node (lf 33538124849165) (lf 9298086856935755857978) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698520779) (lf 1022431477776384068) (lf 14698520779) (lf 14698520779)) (lf 15906676941) (lf 3490133))) (node (node (node (lf 3288473615) (lf 837768490630152199) (lf 3288473615) (lf 3288473615)) (node (lf 16577405079) (lf 125358687682646) (lf 16577405079) (lf 16577405079)) (node (lf 102762974726248130400518164) (lf 8191201123528620867598) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16712130775)) (node (node (lf 14832607373) (lf 117658348077086) (lf 14832607373) (lf 14832607373)) (node (lf 139101174472877) (lf 1022438071222370318) (lf 139101174472877) (lf 139101174472877)) (node (lf 52232909938767) (lf 999895880608120858) (lf 52232909938767) (lf 52232909938767)) (lf 3227907)) (node (node (lf 55528357437477) (lf 1135032458745249838) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624713411) (lf 1022439172210409508) (lf 13624713411) (lf 13624713411)) (node (lf 13282196222757368004648) (lf 8117450199120411656248) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506479)) (node (node (lf 8707655931444491223180) (lf 9372062984415078187066) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 1044959922616074328) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114718415) (lf 3162463)))) (node (node (node (node (lf 565253) (lf 3506539) (lf 565253) (lf 565253)) (node (lf 12886352044) (lf 139650862661696) (lf 12886352044) (lf 12886352044)) (node (lf 100949364644900102929432590) (lf 8191345237617185357836) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 811059)) (node (node (lf 46732801122323) (lf 1135012667535654919) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953526453) (lf 139654620758136) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061571270) (lf 7231862348601457147924) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905641238745)) (node (node (lf 52228882915343) (lf 113261241024556) (lf 52228882915343) (lf 52228882915343)) (node (lf 140200686117051) (lf 1022424877619511318) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202699579551) (lf 8191201133424225517600) (lf 140202699579551) (lf 140202699579551)) (lf 3244303)) (node (node (lf 15436406946) (lf 9371873829932193398836) (lf 15436406946) (lf 15436406946)) (node (lf 12027736550504384708614) (lf 1022424879901212728) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 614443) (lf 8117540273311982485564) (lf 614443) (lf 614443)) (lf 3350935))) (node (node (node (lf 2885787659) (lf 3375485) (lf 2885787659) (lf 2885787659)) (node (lf 33538930286629) (lf 138552156323916) (lf 33538930286629) (lf 33538930286629)) (node (lf 1712209) (lf 846754799297970190) (lf 1712209) (lf 1712209)) (lf 1728691)) (node (node (lf 1677910037) (lf 16912449543) (lf 1677910037) (lf 1677910037)) (node (lf 1126004373065261226) (lf 1022408384273760268) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 51133398278171) (lf 999881586956779542) (lf 51133398278171) (lf 51133398278171)) (lf 2056411)) (node (node (lf 105014031999119) (lf 9372080991117006307372) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592289) (lf 124808529051674) (lf 4362592289) (lf 4362592289)) (node (lf 1859747) (lf 7231970443788607258660) (lf 1859747) (lf 1859747)) (lf 3277083)) (node (node (lf 11611234467) (lf 7896071256936496496698) (lf 11611234467) (lf 11611234467)) (node (lf 1777873) (lf 999902478013808700) (lf 1777873) (lf 1777873)) (node (lf 1941613) (lf 7674737355146901635140) (lf 1941613) (lf 1941613)) (lf 3490125))) (node (node (node (lf 1171471) (lf 1144001175226662919) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 9372062995410194464846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569923) (lf 7305703364793423233038) (lf 14698569923) (lf 14698569923)) (lf 16980549861)) (node (node (lf 10404368998033136959498) (lf 9297969747952281223198) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953559227) (lf 1022407284896333838) (lf 12953559227) (lf 12953559227)) (node (lf 1810525) (lf 8191246163922941165590) (lf 1810525) (lf 1810525)) (lf 115457101795695841518534718)) (node (node (lf 12953329823) (lf 1026933971449659438) (lf 12953329823) (lf 12953329823)) (node (lf 106115557171377) (lf 1022438072430329888) (lf 106115557171377) (lf 106115557171377)) (node (lf 65427989127207) (lf 8191291208715307974694) (lf 65427989127207) (lf 65427989127207)) (lf 3211559)) (node (node (lf 90673421238057828838834188) (lf 1116994970223018042) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893197963) (lf 1022439174357893188) (lf 13893197963) (lf 13893197963)) (lf 15906480301) (lf 3178841))) (node (node (node (lf 5435957261) (lf 1135006070465789959) (lf 5435957261) (lf 5435957261)) (node (lf 16577454231) (lf 9298185951520720978006) (lf 16577454231) (lf 16577454231)) (node (lf 52232775720983) (lf 7674728318260832927758) (lf 52232775720983) (lf 52232775720983)) (lf 2089207)) (node (node (lf 120958896734348) (lf 136350046027806) (lf 120958896734348) (lf 120958896734348)) (node (lf 16980091061) (lf 1022413882368851988) (lf 16980091061) (lf 16980091061)) (node (lf 52232909873183) (lf 882809985133166618) (lf 52232909873183) (lf 52232909873183)) (lf 3514795)) (node (node (lf 88255274378863047984037892) (lf 102266661453876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 1022424878693253158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16712016103) (lf 8191291218610912624696) (lf 16712016103) (lf 16712016103)) (lf 3375413)) (node (node (lf 34637904994343) (lf 9371864829330008408128) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 7674485122781442850828) (lf 114912724033677) (lf 114912724033677)) (lf 15906709681) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p25952 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c462e28f0f82f6076a253c233064e129a746ca890a0224026f7c6770be214ec2bf8e8c99d7179433686de950319b43378a80998b295c2818a7a8aa3196c6f785508d63295c27e8a888d5f1abc31286b0995b17c41e98438985732b461584151955313e6278cc5022e33aa786ccef1992045c62b4f0b8be211243054f098be2162422586049c5708740fe4793818e38aa381c7030f253c1e31584910d553c1629887ff0efe15241248571051e1aa2781c64d0b8214c435987ff0efe20fc2a5824f08d61b2a77cc53b1df13c063398ee09dff09240ed8efd8f061db6412876c9bb70f3c6ed4efb8be2181a6f2c1bd1bc93be62bf86751db93bde0f185bc840f363c0c9820d040d363e2bf85ed0c0d36166c28d8e8f8320943e04d858a8a3612778c17b1de13bd611182489de70924401c803104a1e0a778c6550a62171410781b705a61524777c1db1ddb200441c876a9db3083c76c4eeb8b66182a774c7750f3137e66fc86229dcf05ec5b64b8983422e2275cceb9006d3b9621884270c093b8e22486049dc317bc3714edf85460c841b74edd8bda15b276dc51f1cd13b660db82069daf0a8c33c86a89dab14e432d85830aa13b4e41288029da31f2c411874c8e1320cc38480369d9f1f3c0aa879f0e9d1f2622287c9006d3a8e01b8ea302f93b36400883910893b2e18a89509d931bb4481472d90761cb2414c8431052188a763c1551c7f38fc3984ec5803e11a425a80a51d871f84392c83d0e493b061678dfe9d7f1bb45044ebd859e243a75dc90d059e244275cc62f0e0d1e2e3a5815c82b7032c0ad874b10661e2c14d4eb794ca139c51a4eb589ca138c5174eb3811202c2758ceb114b213dc53e4eb189f213f45274eaf951629442818a749d5b284c2718a088e272a2451f84e114d9038e071871292af3ab418a830b12ad3ab64bd830714513aae32a882b907220ac31147e390661f8a38dc83b0e353aa60aa87e31c7f20cc3a545638ce2122471f85628c5f20f438945af8c5e16bc31385890c0a3a9e1df86a69d4b0c141b74ea38eae1c1a750cea115291c2e01b870b0fc91f2638488330f913a863768a169d3f1af4360832e825702ac0954e9d83760b441594e9b85663a542664e999d0a136c2de846108be070c0df80169bbf0ba46ef4e97847608e41ea4e958f3a1e843f94e6b9cd61b8a3edc8390fb53a4e3fe87c29d231e843ce480b904a202a71cc5a11c721e62747c20f04110fee29887ff0f76152c0eb83fa9d1b0eb42b54e8b9ba220fa744c5a70b460cb46e74e058d720c2406b8e870562167c7024e8786123762720c5331c813a162da863b09b53a0e1cc85629d03173c3684e7f8d8208cc18d82c29cfb0f4c2024dd58d82374c1608dd5047239ee11d8e4e9cf31d1c39cc83b0e7139de3a68e758e1600da6e9c6c10b7607140e38dd29ce71d2c738c8330f1539be16f8e5a8f1f1fe43c747038e061d9a736c5d10c0939ae31a82ba903b20742d04e698bde1b82733c5d31ccb0f7472b43d98d8218fc11c823b07b21372420c6c109ae18fc16146fd8dfa2102731c2330ef139862ef805b03f11fa642787e89cbf0bb436085db09e21b52373c5ef0dcd39762f88e0e9cb71b04119832705793966360832b0dd1129e34280bb0519128625386330941395e2f885bc87b70f7c1ed80168acb14cc2b24e558cfa1b8271ac53b0a7e067a1fbc3f71c6a1eec30e88178e06205c2d047f18b4220fc42788168dff1bfc3f84e5380b607ea728c8430fd5393e1f183d987c2005a1eac3d907aa005a726c53d0a7e005a725c4590a2613723dec8250f79392622984e10989391e29c865f0baa154a3bcc68501760a1a380c7010ef139160de8206903320642d04e4385ee3802720c3990ac938fe40588250fb938f636f8e2f040d38ee2d087ef1c73209440e4e3788b21a1428980bb095138d626283f70fd2213c3dd4e338fd2213c41f4775904a1dd2718c6b5037a0c5410586df1c5f1dd441288549c5b02440544e2b853600dc3c6870b90461c2a134c1670319097e12f862d04d138a6062808b0146055c713c72501c720f43a440e188b2135a003c0e3000e0382712c07b02a5024e04a80930c81388e000800301b9388611682ba9c3f1a1405e4e1d84560a1a70dc53b0ad216f270cc1670316062470bc66304c538560b3818a9c2705b40e4442b885638461d883b3080910ae215837a9c1f1b040e085bc9c1b06bc1a082969c170f5c2de4757907a1d5a3d7c83b0f5d38263598e0709920ac43f486150e0620fc3654e078d661e4c3cd87030dfe20fc3f884c70992184c2c886ca825b0c4c030812c9c0b18842654e0383820b02700c6bb0baa197c3684dff8c9e1ad433784511bfb37f4365883f0e061e4c41382af0b3a188a6fec58d0b2637ee31182af1bf320ac41c87969ba3213c3c94d879ba21372608cd8518220fbc6c34df78bba0bdc0fc4de18a6219542e28de09beb14e42a84df3841a07726f8c6bf07ae136a6f7c3bb0d4d37b606b82b69bd71afc22c850f07ba13526f4c6bf08b2143c1ee84dc9bcf21443cac8430f29379611182ae9bc714c46f0c17b0a95377e0e082be9bbb16844288819908620626edc6b708a6138c2624dd98d6e035c159484d909e21326ebc6ff10ad375626d863f0581374e26d8dd188be118400b437b86f60eba6e7c67f0dd1) (q (ReplayFast.packedGroup 6 0xa8c16f836a9c2f0a7c1158e169f4f186c36f4fa5859e2092797c22b1e5d3d5616e8f549f4719843684fa18ce60c143714f67863e0b847b2cf651ece1b42334c66910550bce33082f30da13e7e11a819e9f3b0c4c0de882e9f370a843554f99862606f43f98e91105d3e5e2c986ca9f2b08ac15082609f27198c3204f9181ae0ad27c7c17b04913dfe19482330cfe3dfc3714f8d88a6131a7c5c3870a953e260c382669edf0b947b74421879e17ac2104f8787b616f27c2c061078e082c380c7010b413e0e22e82c09f031a043204f4d8bea3d327b8c6510b923dc27bfc5b305853df633986e49ef7016c0c381fc9ef3171c3654f77895a122a7bac5c71c653dce0c385529ee30b643654f6f845a0af26f6c5eb1bd93db603085eb041139de73b81529ed70f3c03085eb08393da670382b09ecf168c2d588329ecb189431686e30b660aea7b1c59f09993d861d580169ebf08b4131484385d2210a7aec1870bb215627adc3d71e913d6616481bb05653d5e228846c9eab070415d4f5387ae13b426d4f5180a20fe27a7c04b00e138860e08e209e9b0eb42194f4b8cf617cc3704f498bbe016c2054f478cae20aa7a2c3870b861fbc76985469e8715c43534f4182d6062279fc38708da0fd43de87d49e7b191c22a84ad1c913cee1c487ad006d3ce62ea865f0d9d161e78d84368aa3161c2a843918bae0e446fa4f378d6a0c5c11186df10522142724c3871c913cd617282c09a6f069c3844d159c6613223cec3170f3a3c7a3becd150ac234da10cc7070efa086271ec5c31c79360e349868f1b0537366e68d809c93138472487fc9e67214472887fc9c6738cc3654f318b921b2a797c65d04c502ce059872d0df53cb62ed86ce9e570be436a4f298ce61b82793c5471e4b11b478ec7d710093c1e17c8e0089d7176c27586ce9e0b176c3684edb8bee39526e6c6911b993ace27885db0da93a762ed8e9b89e21b3a74cc45509ca0f2c2624e838cb21aa2735c4531ca70f3c2624e4988da1f4c3f6421b8e0e1df410d4e3d870e151a718c5c10d9538ae0de82b69c0719cc6fec5f70dc137b60db8814886b16c421a47fd87961ff26f2c6551e090fde35b83f69b0f1afc74c4ceb8d723a6a1fdc5c507f5213e35a8e3c90871b04701483d8d6637f241dc1bb1e39158e299856290731afc6c345518a72154241bc6711d0520ce35e8e6a906317a4718482f8d7237b2416c6b519d5209e3198f06904b1ae46f2482380463aca410c6bd1db5207e2e98e2a903b1ae474e48118bbe394a3fec6b71c910ace35c82b28a8f14c42a340a38036028a0bfc01d02fd060600e818082fb00740be438b803e0e2a1c4c01f07110e3600f838c80a70064029405580320152059c023016502c601180b0815f008c05740638042018a032c02100c9065e0128196833300940cc4195804a06520cdc0250335029600d80a4873b009c1ce439f804e0e7a1cdc02707350e8601383a08ed3210c3b447a3909e1e8a387c84f0e1d1c36427870c8fb3213c3ec46f990461be23acc8230eb11c5e41187168f97208c408472190461c823dac8230f951ece41187b48def20cc37b47ab90661eaa3b0c8330ec11cc641987308f4320cc3d947858f421e123b7c7a10edd1d163d0874486eb1ff41ba47d78ffa1f5a3dfc7fd0f7d1d0e3fe8742902b209440e416590720592400c839106d1e0641c87808fa720e43e947fb907220023cfc79f0ff51fd63cf87f48f5b1e7c3d648138f3e20523f3c79f0fcd1f3e3cf87ce8f731e7c3dc47f98ff2204a3bec7f90ef91d8e3fc87628eb71fe43ad46f5907a1bd23d4c83d0f511cee41e873a8de720ec37947f790761fda3aec83b0eb9188e4188622903720bc31147a5905a188a3d1c8270c45168641085a08ea7207c2d04751903616821bac7a506e91c3e3d1837482cb1d4c0b2470d8ea2059201bc70f006d1c1e38680368e0b1c1c01b46fb8e0a00da006c6fb00191be637c800c8def1bdc00646f58dea0032791c3870b86194c1fc805103f605c42a5479d8f3a1e84790c8590dbd3c7e280831701ae0ac431086b50566167c30d85990dbe1fae42888430fd61332157c6b9055d0ade35c82b685631ae415842b58d720ad2365c6b30d951b7e35a86de89931adc26444cd8d6e1332262c6b70989131e35b84c689971adc26545498a6215222a5c5310a953c0635e8f009dc31af47704edd8a763b72656c44919593c2e2e88f0a9bbf1b046ef46e78d7a1b9a740c6bb1d0139a635e8e689cab1af472a4e4b8d7e392a070c6bf01c138863608e208dcb1af437246e38d7a1b8a370c6bd0dc11ba635e86e89b9f1af46e744d98d7e136226bc6bf09ad0b0e36082c289bb1afc26e44d58d7e135226dc6bf09b51b4e35d86d282df14fc0b7437f8a7a0dfa2b7c53b0add154e29c85528aaf14e42ab456d8a7615b22b5c53b0ad50aee36082ba857b1b0415e42bf8d820afa160c6c10581155629c85548ab314e42ac46d78d761b5a36ac6bb0da91b4635d86d08d9f1aec36749e58d66279276ac5cd1da93a1635f8e849e3b0b4406b8e071bb11bce379800c9e3701a40258f19809a16f278bc6410136375a22ec5b7038e0714320845b88b6117400b4dd78b6e375a762c0c91d89375e2da804f1c991f0e35a85e7083a1b7c6eb87c293cb1adc35c89e49e2b196c789c5830d4d) (ReplayFast.packedGroup 6 0x43161b984132189403605f900ca1cb39d43f284b2a1bf17342a94205840a437a871c3730735422e84580548e631cc405750b9808642e2049c69d0d46024a840c1412101438673a874d02a9437e2b0819a83fb04040aa41f383e616ac0fe5067a0ce055286ec3b50951436e0c485d90319389e0518e2702a53e4e1158f92a1b301fc1f78054a1af00f402a47198e321f3c22350d59206240437588fe9d8f03040818ec70161434e1e190d1877e1832867c5250a4e17dc866c67f0dc5019601d807300c9432e2c185cd0c0d432681580bc84f309e413f8640a18f0dcc862c4870735430e048813f017909ce139826b0c8143060138708a17f0fcc02a4809905220242b2425b804e0dcc79d425184a20632129c0a904a6096c32050bd8bea15b285dc0c52009018e1028062a17310540324fe5822e3f92800c01b200142de1b98561073942d62fb86e8a1670b1c18388249db7146c76d501185fa404275bc37907251c4e8598eb70e2542ce75a8712a16310b421885bca02b022c2359014a15f120405841e18116090c05141d983b2164c0f0454f8a9e09a2856c495017942ae01285610e0e1d8c0cc4ec38182023c0818ec7015d126604580c908ce029476184b08133126404c80bca1530ebc009806ca14f067c0088068a14b06840b18180a147055471380a4a143067c008806ca13f007c73a509d8086018a5c5c6610cbe06325b4c5dd0c520c043684b0196022e3c1a68b9c96030d0c1a38b8a95fb2bf45b48b9d048a2c02577c07515dd426e57d80c916b9022605f8089015d4256318863d027204cc1464b89a12a2e245bc4fdf848a3f7a586c0cd018a2c3284cc04500d1425e03d8b05807a014a57ed097160a08fc57e50978482090c5b65095835a069c5b25093803e00745b74ea382c63a8a567c07b01062b3a848c2592109423603d803d21193b160458ec4931b2c1c2348bc6930f12f45934985930e26341c38984a11f01ec01e8103211b014c845c0e302a942266e8877ea10f2e845cf83ef15852e9e06080b097472e9c347869117452e9e5d3869317ed421629c853f03193c9e2e183871e4d420e5ab846916b942062148ffaa0ff1fe4383507d8b12181283dc6310c520f0475350798a0623ba83bc509149d41d632a8545049141ce8398b4f069e2d32839c35106a62e2a838c6290d9d41be3f98e91056141b632f86d6a0d717dc2908dce9ee7198c7b9470b8e1612c2834c7b30fc917662ec8df4a0cf1d2439280a2913b21e4432817b113915660b38188871f175c1c785588c03177c0fd45fb8c0217ec2de506587b2418c16143d98c7e0f62831c5bb038a071c41c503d870e40f2830c3d709a9417e00a818ca0bb087c6c74fc18cb23f0282dc5ed0afe1812390c7210e7d0b9e1738fa29eeb19e4143460f9d3213947ba460d8c1e168c30650598a6620da82bc6591d01415631f84cf1ba60b0a1ecc4dd07c60f62829c3ad0d02127a3c5c7090f15414633c8fb4a09f0e042a34fb58d823ed2826c3d71c95412e331818705de09823bdc19f0509085e03e821700a618bc3bd4ef585263bd2824c3f5087e18126f1c3871bc5411e2bd85ed0c0941162f78e54a0871a3c2365041902a1e92789c6771e2540fe76987eea07b151c1fa903b8f7e201281cc0d71f8940de35e867f206b08ac320503383760aba818c67905423872817c4591ea53dce2ec8f728d3f1a7c05e849104f21a62816c9271256138c49a469f812e026434cc69f0d3219020cac205032940ae04c80970c8140a609980689d9f125c05e440f8b4616c42044407881e16a4203444381063b3c221502784720714160502581460a5c3c78728a02b0dcc05290150711065e2b08196a0471cb40579021820201a2800d0010e0917f62d585bb081517e62fe85f90b79407e1a5815ca03b0964054501b8cc6156221dc7b90e6d10d621a843a99bf009c0118cdea03317cc37450178b4616c420550158f5a1caa7fac22b1fe9404e2d485bb03e940462ee828b8cc21b5a141c28b0c6a0a0a807c04500d9403604480a4a01705ac0c65009807a1bca803c27704da1902802c08b014902de05b8016a007012c03650018e4a02927ffc1990eba1d5238ec03b0e393ff63758a1c8e3b01947fe871c8e7b023c06f80b10e621cf27fec62f00a91ce601e805301be1ce43884ffb808a01aa7fcc63d0c620a227fbc3dd0a2e13727fac67905093fce09e81608f93020c3e44ff1808a01727f7c90f05ae27b27f6cdf910493fae139826f1db93fa604780ae9fcf095c1534fe58086019264fc01b003e007464f47cd8ff21f3274fce9f1e351e7e3cf87369fc7026c00b4fe1837a08227efc16302f93f760f4818a9fb72c441228b78844b07047e0862d058105ce1128173049d3f662fa819d0add3f5e18c8fd58bd21b7a7e9c11718993f4633082e7045a1b442d582c09f9f0b847e54fcd8c9e3de27e5c23306360af2798c64f1e613f26119832905793f1e2e18f8a9f8b088c16382b09f870f2c1fc4fc18bba0bac3684f9b8cf23e6a7b4c0d71ed13efe1868fbd836e3db2797c2a11e5d3da616583091ed13eee33f83290dc53ee60de8dd89f6f17743684fb5846619027a1c4ab1e853e6e32e8f9a9f67177417b86d0909f17a44274fb184660c6c15d4faf8bea1a041d6856a9f5b05ec32a85489f57167c15b4fa98636))) (q (ReplayFast.packedGroup 6 0x44860df9120a2b316a42dd81faa2af016403444bf88a6035c27083cb097e37628aad01b077a154a8a9c5af077a3dca7bbc66b1eed25261e9840a91af2524472830711ad2526184830d12913e263318f889c171744705515189c244f28a5c531229538ee71d9140a29f3db48a3914d9ca21dc28a5c5c5222145262e588149c4334e42338d3485c70b8c710514788a613fc1e784cca0c7418c1ec82c0a28b18cc26e513d8ca60e1c89e914188a645028a1ced30f7a3c8a8a0c3cb099544fe3d187fea27b40fc2a543938b4616c4202437786ee0e4a0c2c185002d44ee2d884dca27316cc2db85bb0b0d44de22984ca908321042dd84d88acb202c2b2513584660c9c1615133843a44c62e9860aa25f024405e51118bd6083c0db9110a25705c42a44e4f841a18322a4c5c10c9a1522118c63f0462393c26e5129a252135c26c846107c6005a894c45f07c21352892c3d700b6177c2065121830605ba88bc22d108544561f083e3002e029c07e5111879e442e3808f6ca20b0b1c0bd903321120c7a85cc2d3041e06dc7884207840e3be272ec5d307ba397268ac3cb09ca3452857c6b50bd206f418a88150f321fbc15b86210995428e16690a2a067088c1669032a15719543cc87971da61e042a486910491428e11181bb055e1e643cb876d0f0219540bd8f110492083414783689f0b17ac7c2508f8466445a404c53310113e0e3608f8287ef0f2c1fb506d834e42aa82cc0c52145409606390248f9303343e4445d8d8211721c7c2fb071d411e06791149eaf01cc8884ec78c9e3d5a724c08f1d8d08160d382048f3b14043ce4dcd8ca639226c1cd831b9938a600d8e288983173c26041e1818e078280cc07921713e4e29c8f929ffb030c8574fdf83423f7a7fac0c1211d1c76039871c832f069c0cb4fd986b63fca7e0c6ef1ff91c3e29a870e82cb14dc0b2470d8a6e1c321bac53506e93e8e21491129ed70bfc8824f6985423fd27aec5e320b10bae2e69046844b0bac1124ef58d063f62411c0bf1045208633e88209d2f0cb4835467b8cf640622d7c6631eb9169e2d385ae9c870ca415f48118462442a25fc79b0dfe132a18fc64b1de90b7616e831f097e277417485bf14ce170c2e08a2f224a29b216ec31f097e277417481c10d8216fc29c82dd14de17bc2de8e0114da171c5178e9710850b764088a6b05ba1bbc5044811863e12fc4ee82dd141216fc7e08a6d0b82204453344bf863e0b7450485bf097e0c0453685c114ce390c408c8112231390e18f84bf060229b416e858d9c86282225fc31f0b7e12fc2c68a6f098229b42e08a6705ba282472188118ce6154225fd1211342088c25f84f505ba282426f881114da171c51784ed14ca3da447a86f10dda29ac537832d1e0120462789129145d12fe18f85bf097e3e8c4d044bf9ed612fc53284ed09de28bc2e38a6c897f3dac26f82dd1412204425f8fc50f361bfc2c884cb08aa298c8228a6f0dda29b4278912a9ed70b74504831f0b7e163453784c1226229b22c7c4ff1ed5163616e8a09063e16fc2c644bf863e0b7450485bf225e12fc537858d8dda29b4260c3010da912fe895912f09822684111906d14ca44cc89684be89830c7c17d9011071e29b42e08a66897f035c47a82dd141220442c982c7097e1e5c15744bf8b1e1634535864b105612fc260832d1b7544ce3328e68a2631bc4734867314d544be89582dd141213c453686f10dda29ac537912d8ce639a2408c30712cd0e462c28390871f198c0c38811071e070c0df80170462029c133512b945e171c536831f060244a62e18e0114cd41b618f9127145e171c2e18a6d14ce0c04277906ca24f0f5c27684d8a2430c7c2df8fa3a24229b417e8fa2a2430b74504831f0b82299c7b985831c853dee3788a089c871bc45354837876215aa419c4fd09910c7e49385c514ce172453685cb145e13c479c42dda24e299c16e89270b92448216ed12b14de17bc41b89dd03820b7418f8832906f20dc3cc912714ce390c536821d225629bc2f785bf0b8e28bc2c98f7b22520abc18290cc906f390c536912714ce16fc10e912b14de17bc303857b14d2171c5178f0b149a15c4305843f0b1a162c3e0880b106e298c33e90450a22208427a8a6511ea3dac4b3512b9c8629b48938a670dd6446c53551298446412c4d04f7b858a0b3c7bd89a09c87449c7218a66a24f16fc2e285c30b82249c5178a6d05ee449627886d4a2473a5415a51219e0e29b288fc2f91d0144760b3819ea09708ac14f904aa237160c32d8ed68adf1a0c2b751198dda29ba88bc843043d41a623d911720d212c288bc47b08260e6a88ac6950535444e0a0806e9e33196c2a947ab80da400c78c43898ba61822002c01f0f561c240028388a2230fcc38e510f86a6057284ec105213944362d185b303e9442e1178016a21317c41e985d10b79441e33e8ee0a20b13c414551038ba23c6c6564f5789ce3d5a880c3c707e943fe31d86310766127a87ec3271edd43ee36986590cc226b287cc8ef0a3e293a836c5d520d943de26c84db08b214aa87ac57f0d5d3d56119831b1ea9026604c80bd08c2135204cc09909b543ce22c851109a943c614f8e1ca1df18b41434c7980c20c6463c50ed8ba2180c1de84049b93070c0274dc79916372420a8dc6a1d717b42b550e98a321b92873c13d09b1) (q (ReplayFast.packedGroup 6 0x46e68dc88eb0f361bfc3fe514ba38e3a542634e3b9d0212fa6c5c5311bf112fe6c591d1058a12fa6c5d1d11b1612fc8ea91d7039646ec4f644bf815a1bc48e18a3f151227b44b888d7097e24026c5cd8b1fde174c2f7867f015a454c38986491cd213d43788a3f151227b45498f3d1c753fbe8a58fee9b1719fc77180ad09e61c4c6c5832d0de228fc54489ed120225c425fc1bd097d477e27e8e6aa3bb17c42248608a3b70bb472d50798af6154a414c6b90f2a20a283bc5e912e10cf619e850720f10cf683b88f6815b02b472f91da815b476c2ed80ad23ba1bbc4f789b109e23ce436a8a95060224dc88285c502f60cf48bb51dd872e476e05691d0a3b30c3c4a351d3a3a64764284850114a1476654584ff14b1475e16582c7135d47568ea89af05a624d28eac2d505ae242a8e9c90311f213f447746b18d622a828e8c3311f821bc455051cfa242059c8ac44a1876e12828dac30b060e25ca8a5c2cb059224d27c4c947061a238a7b5c5191f113d6633e85110dc9382e28a8dfc8e8b19fc19690e889d7147c37243978bb63daa056c0ad0bde1d1437886bd106a13b44f68dd31d0a382a056c7450de213b48d780ad072e24042758f39098218948e58ee3860a3b821cbc0ad0e8a13b42f78e550de21924184839708a212b42f78e5509da0c241cb867f236a13a441ac4eb0feb18ac7a9440b889a102a274c66b06121ae44d7897114ae0a4c11191bd037a42cc2f580610ee220d43cb820b0d2e45940c985711dba2a621cbca7b1e7213048e640ad8e8a1a1c2f78e5509721bc42e88f6b14f61144256866b0bde39542e88f6b14f646bc27683d70d7a19fc8da8e6909ea02b41648d87126902b62e88f6b12e2240452b80610bd606f418488bf117a13b425d83e518e60bec49a8e8f0ee61dc43ed87950912122c7ac82af072e02b40698227001a3a143fa8e0b09d23d3c6444c739776471463947458e8a3eec37887450ba2452c77184f11e721b3c26086251dc20c148e191caa39b269453b91051251472e46d88fb220a233a8a5c6f10e8a17447b58ee3a3862402743c6290da11d163a2914b02021bc42e885ef23963a1c27886d51e721b3c26082ed13ce1894487897f128e3bc473485711dc614928e5c6f10ba23dac743cf7f13d91d16184914b0de2174419886492396114c3a28e8709e21b5479c84c1058a473c52991bfa37e3c2a743c0d706121ae44d78a7b12e2088c1638fc50cd613ec0de879722d233aa3a2c6f10612472c06b914b0ba217bc19886491ed629ec256866b09f625c40de874508923c2c3028571237e137c7c687ed0fe620047488697068a3a1a3a2c3090e89472e2e88a891ed647328a5d1cb220e0c1476d86f10ba247447bf86b713da274c4a384f11e7213044f3914b121d474654489e309e20bb436a51cf81ae114c8c491a90fe606ec7488fc51215473654484f11e7213048e451cba20e0c1476d86f10ba21d147b584f10daa3ce426082c52392035c8e3879b0dfe4624529c999123e441452951c9934e24ac8828a828e8b2a2452b897108a6035c0de8744a38f460c7e28940a38b3d3c7054e558a2239527ddc5ef1f7619fc8e088e2a38719fc8e0c32d1dc146fe7a4821ea37b1e5435c82c704460c24414c59d105140e61849038a3770b1416a897f1c86242a8dcc8d52166236a8dbc307061223528dad1af09da252428a9157195946ce0308505191546c61948f6e9f7b251c7de89d2a35f146489349498ba211244a450f9a1f223bc28d88f6a1f3040429090f8a2df114c1c3916f1f8546b6224914787a610223a2d14709fe46a48a787f3068e1d1409651a9879e035c18484ff19d53d2622483d31e913e261968dce9c7728fc53d8a93079646a448080d722ba1fbc76987bd1e4606d44b885c30a621adc8ae8e3b0fde17942f58ed315323e2452b51ab8b8e28e28d4c32d0a3e373a8d3c0d722b9406e1c3901a9c8707047214f89a32a3eba3a8c3cb09c2114c29885c3070e3e243a851a583760b2418484bea2cf114c8b3515589ea13120c2c18522a937362298dcca347272c27089e2a2e30f5c205501b908a3e263e9846c8cd314cc3344187830e406c8b88f8888bb1a1422e4a3789ce138c51b51a18b6a1902118c6770cba08b422e8f34845f08bc118519f8bea15aa818c65d04560a84818912f04c9467632786b3233711448b2459d8b3a187c15747118de61c428ccc4f71bb5465e2718f8ca26f138c89b4f35845a3cd28cac5711c7926364c68bcca32719d42b55185870e46128c8c3c71029463e2f58814a31b0f1426c4e059ba21fa416584e31c093ef61078fbca3170c347b6508b807a01ec84550678116031483347c58a1a1fdc3e24f838cc63e0a8c4c0d7228d45962999164a30f3c742a5518588ea3f0c04e805101f13e5632e8f94a3070c1c0de82b2a303198c1c84d3388d234ca81dd03b1f8545fe2e582c70c9205ec1c3831f1006152a8bec5330bc620528bdce1904bd45e622c86409f8713847e14237846e005a8bbc1bb058e076c77e831ea2eb132c8b9c59f056545c61c0809d08e945be23a805122db027407f5123a24645728b5cff101f545a62cd882aa2cf457c8ae51658ce220aa8b1c7fb0ea144861179120a2c306d440a515f8d721fb43f9882b1d22167415b515d89c245028adc0d719d538ee27083cb1c75) (ReplayFast.packedGroup 6 0x13ac54589b109c6478c49b8f71107e1fa40a484f50a3a376c52c51e385ea08741b64d038d0a1bac8f28d030626478a8f2cee11205340e375868523c602b48eb86491a063e94167879b1d221bfc4258ee11516138c06b91078d96164489b4d038d0a441c54589b109c6035c115829f05e24784142836b043a45ec0748d02a3c73b844b951e1853e0bc41b451d7943e22fe33f8ee0843706f44808aa1117e22f422c821aa36f08cc8db421b9bd23d4c52b8a53147e01847b683c710621f0c0d184410435473629884591ea637a451f8a570b860f1c40c51cb853e08ac34282850326082c0308de914ad41862769060a393152c0b8881ea38f1afc22c86851f262a542988847238e13741e283dd102a17ac52c51c7908e11642878a590bd620541e391bd9ea629028ddc5cd1be946e64e5831512b138ee1f184dc9c6f38dc1da8e3aa36f0b7c15e51b185e20a7c1b551a389f223da8c5c2df1f95437686e84a2a2ff192422884ad0cd62ee4415517789da449285acddb232e274c06b88ee9f7f035c70384e89f77022c8124fb99ba23e4246bc67f0f3f0c8c77044e986263ee2056c8d7015a0b9e1198842815b02b437882e713d902b6343879f097202b446b86490dde13a48e88a7d13621144256866b12e6088c16386b921661e5c415830117710b9e46b8d9105cd13a63cf88d705ce19fc3a28e0b1b221bc4056864914f6240422884ad09d138ee34284590176144c251479f85ce235c3cf8d918bba0c047df4237846a08da056c8d705fa474446b80ad05fb19842ee82fd0da102b671d82e7015a235c33f915305f646c43a28e0b1b223eec85a86f106922a4c4f6890114ae14c42e186b9037a0f1c2f587012315364634384b911ae02b43788a3f152629ec2f785d31fd60e1c2568d90a16b272c1658a3e9c770b9c46b8e3b0f3d3ef61de83b90c113eee4a382cb12e138ee27790108f3f452c8e8450b8f3e142a542c3dd1c75235e7dd82e7015a235c54282ed09de0bfc3778f3913de24dc52089b122fe2a5271dc51709b12f6628980e0950b235c8e84a53954224042848a5691af3dfc7dd82e7066219248bb88d7060613bc529890f1252242c35c84510cd6088c48390b30f2e20ac2988f39125d294e17383311f76235c18184ef0d0e45dc25c867f0e8a382c79c8e3b216a1144256866b14a6173c36786290bde2a12529ce3b0ee61e5c5ec903314a6083c4a04bd99c763ef44714a538f2e1dcc8e581bb14a640cc8c58940950b02b41988fbb0606173c7f58e3b234619243fd88011bc62f64106834f150a181a6f1c5cb13ce378c4bf4bd985ce1afc32491cb0376294c5ec8387135225ac8de87711ed92f6635c8bd910563c6c1118c8100c225028d1c9cb1326441451c50b5a39a278246bcfbb05fe42d47dd82ff0cfe0b1417380ad0de21d147058a3f13da25c452b88d71202172c35c81bb041e0f1c2f58f6d0ee21e542ce8818a2ef0b9c8a5c5112089442e27786d30c5618b488550f38eea462a83cd0f30b6239527ddcfbb05ce08cc8a59078a2c321343b3514b89de442c31586d2a21713bc16085bb09b542d63788934a0f33eec7e491d09f771bbc0568fbb148227bc8e889371c02173c54a86d122fe19844d84fbb9f760b9c7f7c5cf1f7f13bc36a4fbb8de20b9c05686871fde28fc4f689350bde1ae42e581bb1caa12e453d84ad17721d1433f88d7120225c4705820f14ae0f1c2f5910a9f13145485a4f239ba240ca71dd1b71f110c7e14783870c921fec3e98f8b1c7a05c434a825f013a11da173c6ef063e192471d8f2323a2173c1738225126d0b9e17685cb05ce26c47008a9502f63e2c403876f217225ca791cf7f063d3a561078fbe845317b41144e3b863e02b471d86f105da28fa71dc0ad14823f2418fc6ef063d20de3de8ed30a62170c8b08f228d1315ec7d74553870e26a2114c57b106e37d2113c229044e1bcc3aa817c897f141c53a431f815a192425f831f14822a2c4f786b708a6154c17f89b1060224dc2e5917f152a197c2ea8973044642cc107879722ee19a40b890791535154e54584530d6e02b452086491c022a541c385c30b9e1b4433089b10446124c8598972892714c43cc87971da620ac3448546863f12fc249831f015a173c17f897f0526272c4f191a3058a192433f91c31f7639a482489471f1213d44f387fd0cbe1fbc3f6876d0eea2004180890f0b963ef40db820f1db6076c4f08171095a19ac2a98a858ae21a5a18fc493097e02b417f82c50cfe470c7348ee109ea0c1418f84532372035c74a914b238e264c4ac84df0f323ce43b68a39060242e448c431f8cfe3b8418291c30b9e0bfc35c82c50c9225a447c89a7037a088c85983010f321e5c8e4892b0eea1e0432f820f063e3db40b88a510aa63b6c2bd8a7523362a12249c4bf015a19247008e3b0c4a124c8d189e31396279c824c5c3070e0f2c2f785cf1cd213d43fe87ef1da61ef48248e3c8927198431284929fd70ef41dc860489271ae470080ad0c9217bc7348ee1237628d44d38a8312d20a4c16382230a6242cc3cc8e911da638f42b886890d1e15cc3118a8508a215ac7f58a75092635b274ac30901ae457474a91c6a377114c70085ef0b9e39a477091c30daa13d418284df2372035c263914b0fde0b1c76987bd132626a471e83cb070e170c824c5712091)))) (q (q (ReplayFast.packedGroup 6 0xe542e9904b0c0e4654549439585e20a7c11589350b960e5404e917b04c61894144439585e211c423983f3070e0f9c54988191c2e0394568439194f624044b887d914ad08261ca897115420c844808fd710aa1dd418d89ed037a17a4182820d06ba0e4442782090be20f740c9805f021615bc21b8a990c061df2358caa112e217a448086bf0d6a1a1422c8f93152637a45298fd7239a2142334c20d1bd20e464808aa114ae294c7b68e2f1fad0c7e0a280ad143a0c7c8c589ec863f04ac0a2825d1542199c35a80ad143a1924343831f02be38dc8f184b914f624d422884ad037625c418a91b1135e088c1668d88863f051412e8aa10cce19243438901062e0c7c4d78391097229ec22884ad0a0e2f2c83b8f36872304ac6f48145015a0974550866702560c7c4d78971037a17a448083170d6a295c5298fd710aa21443ba87951eda40cc10691cd04362a4c257806f0b0a434463c431f828a09745508901062e04ac35f8667015a2874343829f23c225c40de831f097229ec25685071ae636dc5e686910a5636e42f883dd08960edc2ff8586863f2a842f48901239637a43ba8a5310aa3f5a095c14504ba2a8433380ad143a2a24229812b06360c844f6897112023a347eb80d710a239448c487fd099a131c52b8a3f078a137c2f885d1089210141de8604825705140568a1d025646dc4f6412b828a2a24229825d1542199c35a80ad143a1924343812b135e088c18f815f23c624d40dd82cd072212e453d84ad1b120c544b84391828a02b450e825d1542199c09589af0c922a24229831f02be478c49a82cd04461ad44b883150bd240cc414879710a219a441586df153214c43588faf0af62a4a18fc22315122404746831701ae457c26685970b363cda095ca89053e0bc48f0836b041a053c0af897112023a3418a81bd01ae3f5c427885703261d0c095828284bb02b40a288d71439051636381450dd609740568a1f064225cc18d89ef0d0e0c143598649072212e453e84510cd60c7c4d882cf04463e9441e879709ce45fc8b2882b14820d5454d85310ba217b454a857b0c0d0c7e3758973072229f42568687097202b450f864905e21c045208af10be20c7c16889370ba608748258607152a15c41c38e3d1e3a3b1a18fc5c709ce02b450f829f14fa12b42288687097219246b686cb108a1f4c18f8471152a027470b4af194fa240c4b98a590fb314ac03791b28e031bac1eb84ed0e020b4449b8f490a561362380c2f1053e1a1c25c8d6d0d22368c38090ed1e151c0653e890314b214ac2828da087231bac3248d0308b21a140de86eb015a287c35f86b30c920bc47c98a950a6217048e383910d960b4449b821d0e0229041c38de914b20f1c3b987ff0f763d448e447738bd60f1c40b47018ba613b473091250b663ef21c8c45909ce46f212ec305015a1924343867f0e8a382c19187f30bde39a472a84f50972283422884ad0cd60e4412e898a8723239c4a88a0100c21afc35982cf04463e9441e879709ce20ac4fe852f238a2bc212eca0d08a2239c4a88a0100c206f4359825d072227f42e383c70e021dcc48985d322a6285c7de806f070e32023b9c6b305a23cc441e88470c3e37b2380c0610bd608340378f6d15e21c021c8c6bf09da2fcc8e28c8884bb283422888e712a2280403086bf09ce1b244fe8c730ba20bec48983910c16181c0378c6304ba30a42358c8107620ffc6428c010732074c50c8c5d0af638542b7425d84ba03c462e81d318010e4603081bd041a05840378f6d18aa1dcc3b887db0f2a122c08182b2828b1bac05691d723ce1bac36380ad23ae22fc3438c710202230446186b30c92057c71b91e3097229f449b8451095a19ac16891b11362088c0a28f31108a1f4c8bf882b08e214d429b8bf116822d6c050809f01ee055c56890090e8d05164d8815f23c624dc22884df09ce2a145208f53224e18ac23084f5015203ec807814501560e442458a950fb205ec7814d89979637ea638cc7114fa19ac25684510d0e12e448186b30c9225cc1898bcb1b1226c41118df91f49362617891e11b120874168893698e319246f4890312e60c4c6388d0393620b3c7d28e91109640bc52084e71ef131c6481897314b2018418982f123c20874037893705a231c2363c6eb015a340c36387f3143e0c6c4f747f386460ca44e146c7860a1bac056864905521fcc50f8a8b064225cc48181bd01ae20bc16782d10d8e26c449b85d3043a412c54a8531216a17c47858607148215c47a2915ca16b2a2c35991d314b242d48c787ee905f035c2718dd90f363a4437f884b220d1fce18286b3015a192433f8323065a254450988e7037a114c27180d71cd213d48cb883b0fde1fb43f989130fa63a442e982b3105e3e9416286c70c3e08844c58187142e463c500851b141a12b479e846d13fa0e0402d91aca31f0f3c8c74d039a0602b437591d723cf47a433f91e6a3d33b848f3d1b713dd466611982bc9a0702b437591d70d6619243438d030972479c0af88bf151629f48f1845309c612b4335893723620b4479889b1108a20fc11187d30fd245fc415846d233214c45f8838114b22a5427980f70b9a46b28f3c6871a0612e437591e71516240c53e8527095a13ec6db831312e5479e33f91e58dc61b942fb85249a0702b437591d70d0a340c0af80bb21e2) (q (ReplayFast.packedGroup 6 0x1afc1178700909f06f43c247018a761c02400cdd110491fce2f891028fb308b47c147c3843a39843bcc5b30ef11e962e986068f0b0abc74586ca8efb14541ee91451c151de62e9821d0307181c1e09132816f11642898e4b1bd238ec2dd83e1202607e40c1900f016e051a3a8c23b05791c0622c8f808dbb13bc23846cd843a1222363d0331231056626f8bd882af055c01881588d63112473645658aca1f7234bc1bd0ee516562ca86de8c93057c8f1462385da3d922bac6b9037615561e39148895f44fc71e4425843a3c2a1c8ce1505110ab67768f1084331a0c8cf4145844606ec0bd82b52112093a095c571087e393a056c219028a199c0958649055a02b421284f1095e08f42aa8fcf0722170c1e585410a621ad44a385e90aea238c0af832123c6243c0db91631bc515d62808f331fad15567e789ca895f447c3308fcf12fd1096095847101590e4617c8e011f9e279a056c2ad028a199c056812b0432270c8ed88e712a214047eb88511ca21ff472f89fc855b086409580ad055a0be47f7812b043202b41568fcf13c50ab650989c304bb0bb4885424d86421de210cc649025605143338219049a0e4425784f10aaa10942ba853109be114c17c86b50c46088c41587a30f2e1ffc3e882ad2066097448c821d12b23e74475866982be0c841b642ad8d6a114c298882b0fda0aa48dc83cb0b8645043fe82ad0dba4102311c12b0432093432481450cce0e4425784f10aaa10942ba89931282170c1e585310d6a19242f481bd0ea2205c34787ff1c7915d617c89a9147215d42c7c31512d515d61e582230d6a459c06b88fb02be0c848f1892f12d606ec16685cb206617a45d48e388aab04ac10c824d0a1f0be43308e80884b0864212824c895f086409584710499124e2ee86d488e717142394219825613bc10c847185f211c210cc12b09de051405686491132226c2e78493142e0a2c4c586d5058a0c0448982190b8a11cc2288317141a38dc473428b85fe0a2a249c4ef1e711096783812a872304ac12682f9028a199c35a86bb0c92173c74084710412380431484df09e2269c5418a35044614c41c385c307220c14190896911f217a40de842508a229d4239892b043a12243ff884d1ba2205c3b986df056e0f1452884f50236047c2f88feb1e3616f421e8c35037e070c1d480b9002d12262e18f8b1c7a05c42b8910d0c0d11ce11182cd206605ec85544258b860e1c29882230cce1ad432487a50f46124c76987d1104a3e2c122847487230be47008a830b9e08244d384711d020e44851892b043a478c076881f1bee06fc5c54391862a25a212ec387208638f2126c0ad1426114c44d8899028a199c09586490b9e097427889fd07960934162830105fe1b34489898b0376172c10c8223142e0a5450c868304510a5635a8294849b02b4509812b04ba13c44fe81450722109450684f904991096056898b044604ac12e84f113fa0f2c26f8453028a199c35a8649084a285c29885c3070e1e944158ed30f7a1fb47e38e3d07f20fd43fe91df02e205ec2b98051087e13d45008913143245647a644259c0204aa1c8c12b05d7173c10442958a661784820425d825602b42e78453113622640a2864904ba0b1418082ff1226262c1c88219844606ec33386b50a6217140bd87a50c463b4c3b687851d223eb478881df04920abc2ba807d052a0c5410c425d8daa04aa0a2c12b0c92051412e82eb0642476c0af89ef05f2173c23891e31c020bcc1b584f1126e2a544d8828f148217140bd82cd04463bcc7c542eb84ba04ac0a282f912060bac18d89ef12e610947f78a8a88e3173c36a442581ae0be42e786d505e613c44d88a4104463e648ae42eb84ba04ac0a282eb1f9e27ba175c25d120604ac1758144872b37443ff42eb85f2173c1798e010daa26c454a84df09de13c45458a4101ae170c89e817102f624dc10e91e301da07ca12ec8d7028b02b450f867f238204ac056864911ce22fc18287f312a2051450684510cd609741758a1287233ce450b431f89de198417f86d285d713bc35c85cf1b22082479c89131316285c81982231b1509763358451015a192427d821b0446262c1cb82ff13fa093679e8e01142d086e06b86b91f3a457c3cb91690999082633082ff0da1051605688bf12a21fcc33f812b028a284c2888e68828b0c1405688e701ae06f42f785cf1db628048c4914f0fde08343e0860b087e163a095c14504ba2a840568a1d063e25c42f4832112020c6c4f686670c921a1c10489af025612e453d8451095a141c79b85310a662fd45498a990a561a0c2f6857b05d610942b5412b828a02b450e831f063627b410489af12e20c8448083050256097455086670c921a1422c8391049a0a3c13890dd09ea143c7eb8a5710aa214c42880610eea20043ca90331ea6086c51f84af078e1a5c3e18571087e1832126cde9044625c40de8aa10bd2240433386b5015a192452b8a5300c23f5c42a885310a21dd43c088010f2a40cc49a85d3239a086c54984af052a0284037824d0d2e31b40b88571077615521c8c31b13da25c40de8321060a19a2104c145015a287418f831b13da25c40de825d154217a419089010256199c35a86490d0e0a7c17886b1097229ec22884ad0a0e3f5c42a885310a23b4c3e987db1eee1224055820906e20e442f88f0b147e) (ReplayFast.packedGroup 6 0x179c16d89eb05a2376c54381bb0c560c5436f861b0f0a137c6f842db8cba20ec16d8a1a891319740e7862b09ea13f48308a8684bf19740e7883b14360bbc10e85d104be1de40fc425f80b6073e32e81cf0c5a210c4f5883b143628f453586631e8a170435985310c8612243ff896f037a1dcc52a85f1089644ca0e7cf450cba29ac51e84e71076286c33185c10c8624cc0e786cd0d95073e32e86630a623d1435985c1108e29ac51e84e7070e24cc7698d8b039e29546b687bd0fea05dc3e683cb150e05c442287d3103220ec50d8e59013a0a7c12f4e598cba29ac321847508a2214e6f48a789033197441d82f114351f363de881507ea0fe42f0807f0af21f3422245558a023a6a0e7c7bd078e073c2aa44898ba6087417784888feb167c0e743fb836e20620e6c65d14d6214437e86631e8a1704321862b039a1b2c7c384e71e0e2a1a0e6c65d1076286c17886631e8a170433086430d9207341fd8c2912661b3616882db13d50fee5438a6b10a61f4c42a87bd09e645bc51e41cd9e8a1b2432e883b14360bc453588551da6213433186430fea28f41c38d8b1ada15c40e689330ba61b320e6c6b30a620b440e683fb13d6155421f8a551e6a17c42d586048d031a041d68f4d1dea02e41ed483b8f3e19743308e388f3f198c7a285c10cba190c315883b1f021e7c1658a6b150e25bc72c883f0d96139c7834e599f0219743318f4510762a1c2e086b30a6218ac0de8f53147a1dcc72c4f079ea628f272ccf0714a920ee32e8a6b1e7a1e7c41d865d1e8a17bc33185c10c8618944f58e591bb60b5c88b89329cb313d427f8e5911fd3cf63cf883b0cba3d147c386630b821acc298864305961b2c4238ee312dd1e7e32e8a1b0c4a1e7a771c1bd231d20ee41d865d11fe3b8c31285209dc7197452a483b9076197476d8a549077189479e8f8b10763b8a7c5c4530cba3e0c7a28f870cc6170432180d7098e1bfc42486cb0596235c50d4ee38cba24cc32e911713d520ee771865d1f063d147c3883b1f013e1e2718a6a9f0713ec53c4f818cba3dfc4f54ddb9bb6138c7194f7988920f4c2f885d10c52189c1d885869eef11241e985f1195a10cc8ab83b11b1104ae2e185e90d6a14c403083c70ee614243a988190ffe3a4c3b88d6d083a04ac7b64d8588a60e1c27084749a7b361469e4f6b89da10127b2c6b50bce0f1c40a879910aa3e9c1574e9b8796138422985c3070e1ad42988e8b0ffa37343f787ed1da61ef440a87d31ada0fe41fa85e108ea06b403f80c91d353d861c3903b1b1515962b2848e85b70b6c7e54ef386423bca7adc5f71eb30c8c3714f519c162a1a7a2c6610cba2a7279ec65d14d53a6627d8e988a4314846fe4e27818a389a79bc45323093cce2fa819d087210cc0338f609e3b0c9487446638cba198c78e8a909e0f14547834f1d815a198c5334f139ed6146489d4f0787ba137228ecfaf07861472779c15f236139161068e449d730f0430541cf839e0fe2751c6731ca53a6e83f85789d171ff481f8d8a9cdb13b46f54e618cee1ab272fc2f5043a3982729c5cd0aa138ee00780bc9c5f196474d46e7865a1b9a6dbc659223d34de1da83bf08692f3e0d08ea2896b3a2c153433f86a60cfc1a583510662358c6ba8d8d1c5e394c5e78db7029e36cc08080831cbe329c25a823d20ce341225ac01b019a05543a587e3054e1a1c71d84b519b611a413a8dad1ab20ef40128d371b792f3e5e88bcf1cda329c12b8fe71d17024c0544e6d9b66020c080801b018a05543a583c3076a36f46d790c1035a069c6a48d5904aa079c2ac4e538c0636f41df8db70d1e053c1dc8dad1ca6329c72fc2571c5a0522729cec51a09393e78d85f100dd38be19f834b1b1a0d446ba833106a6358c71782ff05421b9c71cd1d1153a1bb454f4e2f9c5e0a9c71c8c191c8f07ac10f4e3f8b9e38f632c86ce9c7703140aa8e3f011138e603d8679194e2f445e78d051d86336c13682751ab238e435186412056124405e4e398d0e031400d8bd1179e36dc7628dad1c7202f400a902b0cb61a841d8818d1b7a36bc6a4816320d938e671c862b0762127a71cc3bd0d4d38be12b8d0501e2306403d8ec31c5a336a70bcd6d070e40ea6f9c3d3089210125f8c45509ee394a4a4c5c507a611244a485f117e201446f94dfb9d72425a6fcc3cb102915b672385590ad937de16782cb1321378e3298f8a9b7306cc82349598cde2562380c6bf0e01368e2768f5a9b17194c7e34d898ba246b26b9c5b7226935b63298e3c84a317147d6416b82d60942681c65b1e2532262e28fad02f63bca642c5d10c0d0e9e2bd83a699030bd449f4c79889210ca639c2f91d6531c6166893e98db285427184e114520e5c4ff4c638bde44ca62ec3251eb130a617887c2816f392c2d482f102be087405b44eb8cfa0c942754a75837a0aba340c68114e92f662778bd8871315c421f838897971e547288bca97eb17c421b45558bce15525f8c609080a15c48274bcd8be23e1a5e5cfab09992e2e2e3919096b71ae42f481bd1029147628e905296833ccc36f4af19d2221643cd86ff08aa13e436f85970999165674888590f2e115427c859510552b463758a6c94eb0eb425446b18be21ac2529c5e709fa1b7a4acc5e70a061b7a2b5c581074f1a042f683a70ad5226e0e0821e830b198c0c248998a26))) (q (q (ReplayFast.packedGroup 6 0x1e64703877509ea3f8402f8cac88f7172416881bb0996132430986210db61e121fcc96f153e172411289eb05a206ec35c85e9062a0c941fc86150ca2193453a89ad15221e648c08815079628f21fcc2d1062a0c942f485c903761ae43658785108e20fc30d8815109a130c36f43258c3a184430b861f107908461fc8325147a0f2c2e384e504222a7c32480d30dfe08944f584cb0c3a42bc4b743f9897630a423d8a3c864b08944f582cb05a20b3c50d8933185226b2108c22513d6084416583251435084627283cb01a61bfc11289eb042223fc06b83f8842313942e3822513d60844365883f1ba215d4310845514f2147c33e86e512de0c1453a457589ca0f2c06986ff098a13d42ba8a790cfa0cb4372457581a61bfc5f88e9714a911ee1f286c309e60f52192c47b11fe139406986ff064a29545f884eb14f10c96192906a88f7034c37f822513d6469c53543f99d32132453c84f509fe19f46fe8a54871f30a41c78a870aea25ba1c7d177070213b40da82fb1e0a2a741c78a910c9a08944f58a1b059611ec1fc4575836a0bec7828a9d071e2a44326822513d60c4c0de8c2914360b2c4178a6a88f7404454e8f87150e45dc1dc8da287f30e3c54885c100b60bec3658d93108e3b4c2a581710c020ee42fe43d585f629ac32780d30fae171c27386cb177a20fc1138d930762365c1ea805108f615d452a8deb150e114c1fc4575844a27ac289c69712dd11ee1ea80510c9e139c06987d714f211441fcd16d08e90f5627385c701a61f5c3df8fc307f22a1c1e283c714aa37ac53c8ec708f612046d28cd50a2e02621e6c96f05df0bd417785c70f8628f2177c2f511ae2a7c11289eb1f4a3a4442c884b0ca20b3c365821d05de19a447f42ef89be0bbc52a8f4918ba28f21b4c66f1da10bbe2f4822513d606f417a85091e0e185c3e18f65147908be1c085af15220e1c51e85df00b610348e783d4844f0e041c385af15210566739815c816f056428984590d8608944f59127147a29ac7fb8e4b0b8e193c52a85b50d96211c41f8dd1044e26b40da8899045e2a5c79e85330bc619f42ba8e39126602dc50d42278a26449c11289eb179e3e944b742118c9e29aa0c1c8471da60942069c0d3153a060c50d8f8b0f3608944f582fd135a42cc4b740d38306286c11289eb0f360b2c17786c31f16174c0e58777100a1ae445d88b91c7217bc72c867f238625bc2ce82b3055e23fc8598f7901ae034c4d6820d0422454c7a88607152229542b885c10a9217ac11383cd0ea50bbe11289eb037a25ba126c5c30c9a088627286ca830725bc42b879b044a27ac46b8a9f0bd20c540c18a87044238ac78986491265088611289eb0442186c11186df135a13e4280829f14f2093447f4183844a27ac46b8a9f062a17a40de88570f36212435c8183126640cc78989ad0c2a187c30d850f0dbe2a7427a85c905a21d4c36583c509be13620c1c22513d6235c54f83150bd2215c10e81830c36088c36f89ad053e0bbc1b483210b0323fc284850710a629520c1c21d0ba608944f588d7153e0c5442b8581152e14cc336882d09ea206c26e85b10305206e11289eb0d7218ac2278fb3103629ac3278a9c8b0308742e985ed0b02181a324c22513d6035c47f83210c913e2e499896f0f3608944f582c90eee06ec8598307041e460c4d68f7905d638e27bcc22513d619fc8e188ff01ae3db47a88a549eab0c148354cd3844a27ac18485559d2e23fa112c2251f960b7c1124239847207141614225844a15541768a9c8aab3dfc7bc8a9e844b396c47f8a1b044a24cc4b781b7117622e47bf8a9f1c720bb412e8fd11d6638044d68a87147a29ac54886550aa9319e633810b19a518663f4884d0992131c2cb86190dbd39062f18e4090670f3c4194e4388a629aa112c2e91c863d5450d82251c713e0627a90451f053de63768a1a9ed717a418786de9e8b137c7c68a6a9e7b1afc8bc4f13837640cc15789ad058a0b440da8e811539124e17b84929e0f0c5c28486de9da313d47eb896e9cb331e48e188fe979f19441678223147a171c5e786cb18bb139c5354bcf98ba2f3c54f4c5d908a1ae4182896f060e286c62e831311fd317628c8c5d1e2619ec53c844f22ca2a5a722cbcf153e46bc47f8c79862625ba5e7c31512dd25262ed82c50cae0bb418089eb126640cc11181bb0b8a05ec3cc87970f363b4c3b687810dfe25242a5824f14aa11ac7354595a066088c2ca4899836a226241dc3e30309206619190f08f9b0f4c63c41cf804a2f3a0dac1b5015a073a330c30d2221073e0e78661036a1bc446b8a088e83115406b84cc8cc31984536412d81ae0f3c09687411ca21e5426686211c551e7e1eb85d11ed51a5e35c86968ef3101407b8408839f073c0da8773815a29ba366c5d30c09198e0c98e448cbb17c4219448983be01f40ed42db9da211120e7c1b5015a073a12fc0cb02ba39cc14b41cf8cc229b437581b58f3e19740da8a9e839b13fc6ed41b5839e18a4313865d1076073412f82db14aa44240da83d3089224cc50d85d10cc63d142e0864312de17a4244830506420c6c7bb89eb09ea0b4436f8f790c36101426f8784891317443148627221211241e985f109120edc35844898c4a43c431384370866050489c42db8cba25bc32e81cd039e097c3218f450cc6170453584891266) (ReplayFast.packedGroup 6 0x4bc53c85050efa2952097c4f501c2411454f40e184222a1c05b8580813319b436f4071816e23fc2058211150e034c3a1822513d608bc1eb83dd147a295407089ad036a02644b783e107c6204417d85c707ba1ae40de806100e20c7c7c28193224244a488a801709ea134c0a780a7013602ac097431f95ea1b2457240e184222a1c11783d70ca20384499831f14d5038611289eb059e19441118211150e08bc1eb8a3d0b8e0f7452a83e30b620f142d480b711fe102c35c80d31d260f3472a8a790a0a19fc370896f00e2134c0de8061104a17ac0708785083a1e645c5843f07da14c457486050a9a2a42117c3691266084454384db14d6193c230863f089e18ac05b88ff01a61f5c11289eb08e226b41c782fb147a08bc27383d508ea0b2c04e8a1b053e098a238c3691266084454384db14d6193c22c8a79089e02dc47f840b044a27ac35c8223059e0f344b788250f2e459454b85f30ba6361a1e6c2ef079a286a1b4c211150e136c535864f08b218cc227862b09b202dc47f840b039602641b489ac8817089463c89ea86d329e411289eb044623fc1088a870d7240cc3cc87971d221dd48b28859152e102c3be8369153d102e11289eb037623fc1088a8714aa43dc2f986e312de0c8c03085eb1d1e286a18fc22513d6088c2e482d1037608445438a3d179e139c3c240e19d0a1afc26b84db07ba0f841f1852b046e19fc32040999266172411289eb05a206ec05b88ff04222a1c0708a79063e18fc3198a6b0972102c23884d9013213d411289eb12660b4405b88ff230228f42738f31107e11ec50d82f1053e206467d8d9f19aa0a2454f8483022e064c418896e881702dc499822513d60b4447f81bb0b92038418f86330c7e084454384c307ae02642058a1b05e20a7c1c882608817084454383d70b9208944f582d103760bbc184877d14aa25bc03085eb041e3a3c3b885d10ed20774028840a89872a44535822513d60b4405b88ff147a3adc1c384e71b263cc4178883f08f6286a070c211150e08944f584591bd603847a984db14aa13d42888a3d07c20f8c54f8811062e1c047b28533152d11ee2e4822513d60b441088a8705de0c243be83250a262952238c45f08c216a441d431f84222a1c74284d709b60f7481b852a816f084454380b7135a11c418f8a9c88e311c405b89ad05de3bcc50d447184221d1454342f3a29629e205bc211150e02dc50d847b04222a1c11289eb0db20c2c1778a9d09de2f642608a8514f224cc2758a54816f29ac1088a870dba2a7411289eb059e02dc53c84c3150a0bcc2388a550c660bd44998f1d153e13ac7228bce89d740cc6f3895889870844543822513d60b3c05b8a790446137c2768bcf1bfe11ee3a28a9e88e3084454386dd153a057c11e80fd05e6118405442f384222a1c11289eb059e02dc53c82231ea6135c51e8bcf0a32139c6ff8a9e8423034c3eb87bf04222a741798a6b0a1e26b432b847b11fe11c417c8c7302be380451e8a910953170c79b447185e6084454e84df08e111ee1798211153a29ac06986ff044a27ac8d385748747114c7a342f394d60bcc54f84c309fa295411289eb14360c2c23d8a7904222a7435c845309d60e8c18082ff126626b481982230cae1e5c41585310a662a443448a968747130c1798a9f09fa295428088ff09ea11ec53c8685017614741d184a88a3b084454e862b1d0113ae1798a9f09fa295428088ff09ea11ec53c866d152e0eb477a85f50a3a116c1ef80670879130e11289eb05e62a7c50d830b14d6084454e80d30dfe1ff451e85db072e13c44d686d51e722524548447b85e62a7c1088a9d01a61bfc27c847b12660c0453587fd1d6628f223dc2f3153e13e406986ff08f6130c50d447b844a27ac1798a9f0616084454e85cf0cde1ae423d82090b2a26b2261c4c3147a1ff453544c3842231cc54e42f384222a742e782f285fb06f47b68ee91bb10bce1088a9d05e624cc261822513d61ae406986ff05fa26b4111851f0b360f3c52a84eb14d625bc50d845321661e5c41586650a4237f447f84f501ae3d14260451f85e624cc06986ff044a27ac28f8a550aaa29e441086008aab084454e80d30dfe2fc426f84c08a3f3b6c2aa8a7908aa034c37f822513d6035c7c184cc89d7084454e8fb30c4a3d6a179c4c304222a7411289eb0376147c50d82f3135a088c16685af0b3a13ac52a85df0f2e3e441578f5511fd13ae11289eb0a3e286c06986ff0bfa29e4275860191fe462453545fd84222a7406986ff17e2137c79545df844a27ac35c85f71db629e422a882b0cca3d622d7c211153a0f2c2bacc731479147e11289eb0376084454e82c90a3e16441e78a5519a63a5c47f896f1bb215d41078799036a197c3b689ad1e1e2a422cec211153a034c37f85310a6618745488a971e723d2c26f91548aeb08944f580d704222a7406986ff1db61b3c7c18f448a3f034c37f822513d6470c47f80d71f02390c26644c384222a7423dc209135a195c53543f980b21032108c3f911fe084450d91c305dd0fe611289eb0422286c06b82ef01a61bfc7c0919714d50bbe3618e38842308944f583f9042226b423d88ff12de0c4c177447b87f208444d6815f079a0c148f143f99266235c7c38a9f044a27ac16880d30dfe0fe44198a5508f6165c1e58a3d1e1608344b78315103a)) (q (ReplayFast.packedGroup 6 0x2b1c5d783ef176d097e198822f094d093615380b8845f16242ef41f78c7a16dc16040b986e215d483985fd04be0dc42ba83410c7a18a405c826505f603d4078891714163a14636865e8173097c4c88539144a17f41b88575068202e40fb8303122e35cc0bd88e916922c5c0818b3083ef18ec2db863d0b4a14fc29e81f701e2015c7f140b984be264451486b30a722894326853b144e17f41b8857506820b142db85a50a7e14f42ce81f700b60ba407b805713fe272474280170446285405c824d142208bc422459d84be264429c8a250bfa0dc42ba83410b5a169418189171ae605ec4748b49166204140848adf16ee3e8c30543418c7a14e43148261068228943008a288aeb0dc412f85fd0b6e18f429c85a50c5215d42ce82610b5e2894514899115fa0244726861b16da05ec48b805703f5186e4c8863d1bee0b644e48843122d16be2d78b4f068a2d4a2d7c34b0c3516762ce82e90b5d0a4e14990868b5f167412f85ae8b3b097c10f43718a7614fc0cf857504be18c431e851d0509097e12f83710c2914be2ce89f886e318c431e8e3506ba0a1212fc5fd08e2097c1b886490d1217243598669058a16b429785390b4a14ec16f836f060a0c84305857504fa1b544fa89e9129605ec12881b70bca2d9c5b287ff100e1fec40b82010ede211456f81df1ee201bc1f5844913951b5629c90330f323b4c1288a948d13192412f866906e211c429c8aa904a21ffc6e882df13f23a9481946698c6218f41aa8e3505091926324825e8cbf2e5c5ba81d315a9192617889b086e3097c1b882f505e224321b8c25f05be3204318863d0a7614fc1b883050ef50dc612f82f506e1187e2d685a50c150dc632886b304be0b1423885b50a5e14e42d2853b127224ec48885c1121217947d281bd0f3204ac769881509be151c742838107ce24b448d83cf080a1124491425f8bfa18f4314826106e215d410e825f0c3e243212fc63d06e215d42db8fb10c5217f4130833104be187e7168afc84bf18a42fe863d04c211c44dd898305a22f145b68b53173a180c0d58bb70106097a2fec6310c7a14e429f86150aea062c10e8e35050a17f405d8843065d186e1a88b9c8c2b16b42d28eb90c2918462c486a888f7162476b44718c6218a42b8847b0d5211c2300c5b70b4a07d41a089910c22245a2fec53f0aea18f429c8629210a147c7ee82630122430c6eb44718a7211c4553847b0ae217f2238c47b0ae214ec2388aab0bfb18745d1447188f6186c2fe857308e2129a2d7c6310c7a07ac71a85af050911c6318863d0a7214ec29f8629043a062c71a8601050a0c6c1aa89f704c20b4477384708c3b16b42d283bf0c09186e2b886158b5a1694303447b8ae216b42d2847b0c0d184616c8ee68c0324f42b9893a88f70a3c2fe85390a7608343008611053e0874238847b152a186c2b989e90c2a24ea30dc93d13ee185616c85128c23129c300c5710bbf16b42d285de8bfb15c42d685390b4a14ec5548aad0ae62abc2efd07b0c0916be318863d1c6a0a2419780b5027e375a2cec599127e0b345b6459b8b4a3a1a2cccaa90b2b05ec49f4585848640922c0c01d03561e2a1fcc5b50b4a0fe22bace351ff115be11182cf0491155611187a28a9b169431480eb01da1b5a290c0ed08090d065808b53169e0d045a6451f8a7214fc0f3818a8a3b04d40b04513844619540dd817b1e223bf4124450f96ea15145ee44eb96ae2b2c59d807b018a37ea26bcba300e1134e2fa83ad0add130e3b98070894f38e450f44839f8201c223dc5a50b6e16b47d8835f1d72181a238c9b9136a15cc4db44618b5616cc30343d59cde0f521f1c0ad15a10f561f183d4884702b4504441d87960f3c4fd440b815a01c21fdc6ed14d90f8e1938ddf064e398c1518233094e0b0c1f185ab20b90f8e11c819e87ab0c9c73190fd054d0f3632c8f2c874f17c42d484230c090e3e1da83bf08650da62bf9192864b17241fd431f836e3a3a179c6f100e10bbe1f884190e390ade8598703217108be22a9164844f45cc7044225861213fc09683cf037a035c8d484cd068e43cc3f742118cde2bc20c3c10518f504be27c845515e22f2c15b88510b321b7a095c2230ca21e12070c66f0a0e1b7a069c6711c8102de35f91a109b901c61088a87044a27ac05b88ff081601c454e84ef09823ce44998a910b8a034c51e80e1206605ec3cc8ed31bc629aa070c211150e01c454e84ef135a0bfc87d40d380e22a741088835150d01c61088a8701a629e46f480d314f203841088a8700e229ac27680b711fe29540978a9f147a171c4b785e7147a0f1c205822513d61ae40de812b15220e9c54b85331bba20b2097c211150e0bcc069c211150e01c42768a3d14d6137c05b88ff081608944f5812f14aa061c11382cf01a626b2113c5c70c9e08944f586cb064a144c41f40d38b8e034c3df822513d60b4416589331436089c880843f18c5061e52a83c708a2171c327822513d61ae406987d7153e25642f3885510a21bf436582c5059e0b444d689330456174c41b8187152104be0388a6b08a2137c05b88ff081608944f5812f153e08bc4d682231d8108be1778a1b05e206d41088a8700e229ac32784ed147a137c06987d704560a7c131809d08ea0e041c38a910b0a46ea097c2110efa2a1a070c211150e02dc47f80e1153e) (ReplayFast.packedGroup 6 0x2cec0848073161203d40798baf1596027684680858396075c1268b6e80fb12c405684b280e701f40398b9f013a06bc0d58b910daa2dba03ec07d0e4e01cc5cf80c7010a2dbc59d808b014608f4842408580fa1c9c0398b9f03c22cea03ec07d0eb205540428e3516fd05560398b9f018e006c31886291cea009c5ea83b5076e2f6c5f086ad0d2a01c203ec073013a18f4314807d04ca1b545c88b9f069e2cec0458073173e01f411e8155204901f603e8b5700e62e7c1a880731676022c5cf80c70352028c394878f02aa197a03ec073173e14ec29f807d0e02067c5bf407da10a2dbc59d808b00e62e7c06381a901461c9c38b8b91035a2b2c0e9807c835b2e4459d808b00e62e7c06381a901461ca43c78073173e031c0758e0d175d01f601e807d00a506a60398b9f0a7214fc121818d16dd05560d981af05c502e606381ab04860a5a044c081221d01ce04480730c5e2cec0aa8acb01722e440d48603035a2f820d4c1a916ae01cc3178b3b02aa2b2c05c8b9106ca022c39280a300622c140e5821e817301f405c8b04835b06a45ab823d210a2dbc1228baf06c215c42ef82a683532cec0aa8acb00e618bc0629097040a072c05c8baf17220d7c10f41559676022c38e808900e61c941018b57018a028c11e908516de05540d481ad05c72e443018be08407080c3448205811601cc39280a3047a09148428b6e8407022406483bf17b5055659d808b00e61c945ab80c5014608f48428b6f048a2ebc0aa82e3172105565ab80c51676006c04087090e3e0554575909d0402080c5bf826f178d055600d8b57018a020459d8089013a18ec31e853f0a7a011400b809b21022f7c08483531ced0226044861e817314e429f81cb03a6062c5b7408980e61d5c71a8b7f010a18bc0448aeb040a2b2c01d815516ae014c0e5824d01722dba0aac08915d60814565803b00e61d5c71a8b7f010a0094317801b018a19245b781a10e121d2c0aa81051675081610282e386be391a102c53f0a723f745b78e3516fe01cc3ab8725175e09147ef81cb1676022c05180c516ae06561b2821e811301cc3ab8e3516fe0214392820516de02245ab80c5032a0114726808704aa2ebc146c245014509562da85a503d603dc2028ff0832b006c71a8b7f00e61d5c042820516de06840128089159606545d7835f043e072c275420580e618bc29c853f03163f740e58acb160a2cea044c0730eae38d45bf8b6f01122b2c05cc0b9175e06560eb8fde81732b2c03987571c6a2dfc042862f01de2cec5ee80b921ad0226075852101122eba042cbd70a7214fc042807900fe020c5c88aeb15962d5c0758fdd0a422ebc5b7808983963f7a039ce3500e501de099816080e72dfc31885ad011209c45e3861b04e22f1c3af8073018a03245ab8bdb076a04dc8568bd5001e01dc1e18be080ef08140348aea80e709c45e3875f003614e429f828d0dca2f843a9819502c62dbc842818b04aa0b8c5d783af15d601dc0398702875f14ec29e8b3b055627a42b08bd5085e12741d74195832a06645758561028201bc2178bd48dcb09c45e380250ebe1df45b78163032a2bac0a08069008a2b2c37287048efb14e429f83c117ae1c1403f80850e072b2c7ee8b90851b00cc0d081a3034e2dbc5c88be10a3e180c38140898e5e18c431e8b1f051a0224080877d16ae1f0e0818b3a8efb0d6c0b0477788fe121c5ed83b517a91d4e01281a70e091c76012802316fe09d458f4703975e1f1c3a4901f16ae2f5c1db8bd51c6a1114208841515d642540374701851e064c318863d050a0a241ae851c8dcb01fc1e08bd68cbf197c14e46d58c7a18a428f82632109197e32f83c30d262f6a344c0eb175d14862da85a50a423fc232fc69117c1192612681cb00a5186e5ef86e90c031b6c05345fd80ea020457145af9636024457f459d83761e122cccdd11bc914be2ba89f918e226ea289cb19165a158459044719d0a1c4a1cad08315f50d261a4834b1699097e09c8160814f097c0538629223d0dc63b781de84bf097c50f429f84a20e54819425f814e130c31485a50da20a7c17f80a716d218c431486a90ae214e412f429f89860a7c1b882a1051e083431480a70b4a1b44162853905da27bc54a851313610dc60538b69126d0a7e26185a50b5a1624303425f926e2a544d88ef112e5095e2d285ad0c09093629c853f031507d65b98abd07de2dba05ccacb07e22f5a053c25f143e02e405386310b5a16dc31e85a5053e0f041de9085076e0f0c849824d0b3a3ec40fa857516da2edc5dd8bb3004e182c71a836506b22df41468b5303421f24208841508262b9c8898bc0849b16b42d2835f0c1507d605c829f137642142db85390b3a3ec429740a784be02e423880a703ea28a414f859906e22f120fac0b908e216dc0fa824d053e16645e28fb10ae907d605c824d0b6e169414f821d0b3242140fa424d8172093415084a6814f02e405382570b3316b42d2835f0c0d095e05c80a704ae09362ef824c814f097c23885b70c7a14e45e280a7210a2de416085990b3a28a46fb89c88b3315d42cc89ba8aeb15d475d459d8b6e169410e81f48aeb0b641688982814f11c45e2825f017216dc2d2829f04b228a45bc80a715b207ec0eb8916814f16dc31e853f0a7a0b044e482d1122e029c02b801686e342147ed89ba8683))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2003c349010601cc1c085390a7e3f74003835304aa2dcc0228bb7167e00cc0d4839b16162f241228333020e38a2019c083000e2c8c1a480730a7e14e47ee8b73006615145f78353070209545db8b3f020602743968747015e13545e440af808a0edc10b409d800e0d4c0228e4d010e00c40574033810614fc1a485391fba001c5b983531c6a2e0c0228e4d010e01cc1c08255176e00c42db863d013a0aec01987550eb21c9c0ab8b2303520a3458541578062408a019c163006614e431490a502fe072c16c82cd00ba3c144f9409d86920274041853f0a723f740038b7306a638d45c18163008a3934043803100660e6c1ac821f00d2085c59181cb0202050c0bf8bed076a1d545f4872d08fe02c204ec00701060d241a98e35170601cc1c08255176e14fc29c8fdd16e600c40198ba1094a08fc85287570f120a5a003c53f0a76067c03a8007077e2bcc1d98aed00e60d243018af90a7e14e47ee8adf0a8a18c429d862915c2158404e86a715450276301868f15f1001e022806d000e011472680870692180c29f85391fba18c42d684110852109c04e8157165a0e6c374860117a5055e29f83490a723f740228007082210a421381571c6a01cc31885ad0b6e18f429d8b3316622c4c59e90b702c60e6c2b087b70dd20b0c59c89e90ec6029c18a819682af14fc1a485391fba180c0228e4d010e001c2088429084e027431e86290c6218ec05b8e3502fa0e6c0ab8068873704fc034417d80e618ec31e85390a76026c58b851301e615144c38a8c82af01147268429029e02d40a4409d8c7a18a4318863b016e38d40148073003e16dc29c853b170a2ddc5a28b2917ca2ff40b1902106e615142b090b7120a2a343d8813f0dea0b0c06d89f0800f001c0808103021e3fec2148b44800f0d240228e4d0c7618f4055809b01e214fc29c8fdd010e03cc04e8e35006201cc03684110852109c0038b8517020dcc24383f90161001e0438031015e0d2401987350e5e1ccc396875b0e761ecc3a384eb07362f945b88bb3097a058c0ab800705920b1c0be439b80e60dcc1cd90b7090e180c5fe44eb80e62d148638b3c89ab0ccc0ab409d9686040c03680ab006201cc2088429084e02745f180b106e60fe639987b307350d2604080830c7618f42fe83f9172a01147268349015613545cb80f30135135604085fd07f2020c5ca834909aa0114726808700622cd427584110852109c5cc8b93097a121c28580b089d70fe480785fc89ab04040878ffb08522e621a4c0451c9a18c431d863d0c5216bc58d9081166a02dc5cc810909aa42ec392874902ae0d245cb84bd016a23ca1a4c14f01ee0d245c744d5963618f431486310c76420405b80451c9a16bc039846b172e10047f88b6909e512965d08343176d11d604590008867041480c442f869a1e2a1fcc08100f62b021d7c0cd01822c921b0c027004a2e021a9c08315dd0d1e534857314cd0a2e05689a0842f16b42da900f00d208160a18432840704cc897407380e60ee41de82568403068c0ea8201042d07863b18722835b114423a409d97f22f8c2438b26810b0c54053407380e62c240d68479013a2f6c0f080f501d203cc59d8baf16ae2b2c0668085212e1c543f1807c83c301cc58481e101222f74742828a83c306b404e86310b6a18ec2d28629163e12940f0820517ba080c36b8e110e250b8e2da85a50c520d1a145c5a51c9a02a41fc828b0e2502762d281ad013a125458f81e10c52080c36b820517ba16d438983bf0809080e0398b0901ce03c45ab8203167506b61a98073161206b48978b1f03c23a14171435380e62c240d6912f163e07847428073161206b48978b1f03c22f742da85a50c520efc20286cf0e250b8e0398b09035a44bc58f81e117ba16d42d2862905c62d5c1a3c0e501ce0d1a171c073161206b48978b1f03c22f6c5ee809d0b4a14ec3e188f511f223dc270848111d610ac5ea41e180e60784584420580e62c2474281e181d22cec5ab87c303c106b604e8073161216d431d85b70b4a18a40d6809102823934027805901e603c45ee84db05c506b658f8b3b035a01cc58485b50b4a18a410280e901ca039c5ee8347881a0b8e36b8712840b02740398b090b6e18f45ab820501e22ebc1608ec30a76020c03a8bd715d60ecc0a1842917aa0f045e390a117c20aac5bf856113d108165ab8203959601ec76141e18182023c0398b0901ea03cc5d78acb010a425c3988714835b04040398b0909762cec742808f01ea03a40798baf16ae2b2c03d80850e7106a60488e4c81471694838409d97be02745ee8b3b097a16d431d84d50a72169429f80a316d20a2c0d440a38b6a169404e80a3081a2f7431d84d50e2506a60c78b6f1506269c0bd892a81472f7c04e8bdd167612f42da863b09aa01cc58485a50c5203c45d786d70d922a2204ecbdf00e62c240518bdb01ea03a40798b3b175e2d5c5658109019a0272051c3bf17be2f5c0d48b5701062cec0518b1f0eee3922051c1a916ae18f431486310c7602dc051833100e62c242da85a5012239340d68045081213cc07a8b69175e0d1c10f8b90835b01cc584809101e6375a0d4c07301d22c22051c0731612028c0748b5681472f5c5ef80731612020c59d81090146032c5cf909116de03d40798157175e2b2c3a481d702ab18bc58240a397be) (q (ReplayFast.packedGroup 6 0x90c67947399b6a351c2a28da88e6b33fc68083ef18090a7e14f890314fa13ec54547339e5213d424a450b84460b342854731934e13e44d244bf8ca6195c4da429f853e12fc47c429f8a02468a14ec2cd053d05660d980cb02b20a72394cd95194a11a46d0472789aa200c6f044a183ae151449743338cee1284353429f84460a7c81985710f321e5c3578ed30f020a3c19947239d623aba38ecd250a8a3482383ccbf02163122381cdad1b7a15146a44437886e1fca380c1b505421aa2217c1af085d1bbe11182c7055d1a0628b90648c730ca4780417d844605f22b0cca50486350a170c2e120ae15822bcc3871e4a362a2b0cf670985002e2b08579101a1ebc3ae839d00160662310d117126d0aee11182ba8bf313e454445f589b6025405445858116161206fc08f022e037a263c501098d134e29c865b0c8112562538f431b9910f6115826087bf125409b912e875b0c547ea42b18cb215fc753905a81331884158404b8bc20262022c5f509a60eb47d7819d008a18e422d83df1e9a10f402585f8808b0eb434180450d01158e35b8df88a07160c7b943498bc20e642818562848f19441a441d98446006400e801b06a61e643cb876d0f0207641a782468dd3093c77e81de8dcb145470146d78c6a1aaa367c64d1c6112f632984bc87471adc1d1409d9c6a02721b8c6b306e11486111852082570b3c09543258d660c92097c66f025d0bf618982fc825b0c4c09641cf803a073a0e6c64f03991b262c987f48d5b1adc77146898c9e376a2b7c6510add19a61af86688cc3179c783465f8ca63612324c5c31c2d189e2e18f60828b0b340a2461f8b86454230dc1b51ebd184e0da903684c306d41304267836a099a131c1b504c50136011804c84a7189c314862b0c4a094a10dc31304350a5633682948c03193c41745fd8b5644e22efc6b70cc115a618d908e8a9f1acc5c541458caa051212dc6b7231d08a62e682288013007c12d400587de001438a8055000200242b4448f836a153a210c455091e10843e087dc88471bbc21145db820a30e22ebc5d1080916be6988c59082a34ba253c7fd207e35b221bc6b108920f4c2f88073076e0e0421b90991b1109960da826489070d940b044779d5201f223ac1b51c590a1e00c807f0e0d0a0e1418f9f050d11be16681bb044605ec32a85c5108e211441f876d0f0237440ed84890ade093c15a81af018e11d20bec655059a06ec0be8c89066a0a7a0fcc483094d02c606180b083e711dc309846e831b17740f9816983f205a40c6459d8b9a160c78c45999b62305c1f78daa8ae7193c2718e33226d15a600f83ef1e7514f62d185b303f5148632882cf109d144e20d8d668a1740cc0bd859889d73be42bf86791e0209bc35444d58caa3e3a019c03318fe320c2098c7c897b138482443eb8cb21b421f3c2f5103d0dc616c85c70a6205ec1f58de106e23dc4423876d097a20521b8c3e707e60dc42d043eb85b2171c3ff88070ff6205c3b7884503be0fac7b844bd87d2077a1b4c5ed06d1129632784fd1bb5127e18a8fa4890f138c32785c71c661ff223fc38709ce10a2221c7990eda3c42214cf711d9a37821fcc5db1c5d0e6e3298e9a86a70c2c819434989f2183a059c02301650cce83a8de0857714c475542ad8b8e3452146c11f022e332a12acc59023630ba10bcd0d048a346a0f8cce91fa6330a0ead06f098d07466948d331935065e2e4859c82ff194c793417d84a20b3415641578d0a06d41158f3c82a30e1c6f0414f9c0a20bc41f8f96815f417c054404d809a174466f80af02ae33840128ccf02a201342e68e15199a053c60183ef10ce229c0e9854519a217fc67241578766337a0a8c5d30099053e02685d302a2335c66f80211876403c2138ce121320404208804d0b563fc41f28157199604e40af8cdb197e0afc10f82ab19a2053c43141578056110a0a8ccdf004230ec807842719c242640808411009a00ac0f88ff101d60f942218cca829f01340108c3b004a333c0e581d103aa33346018e150bae3fc2057c3b119b901360128ccf19be2cac0108c3b009a02bc2b38ee4815f337c0128ccf1656008461d804d165242c40b6819e809b01b4008804b009a386c0cf409da16242842b487aa810b170c81e40338066370c20a8dc08067106c20c8dbe801b1f9c03e400780e601ec1a48007159e180c71a8ad9157e0ecc56683730ac2003455b8ab9011e040c019839f08762e9a019c3b3159a12041df8ad2801b001c03d834900ea2acc71a8abf159e180c56c83b3159a1584318863b0b6e18f429d8ab9001a00cc56382c113d20aac56490c31f4601161df849e8067001c03d834900ea2acc71a8abf159e180c56c83b3159a158403985390a76147c55e8545006604fc1aa890502a22882019cab90c6216b42db863d0a7214ec56482c3020e27a448281410dd202144ba400d80f6001c55c834900ea2acc71a8abf159e180c56c83b3159a158403985390a7600cc28f8abd0a8a00341cd8e4d1592041c05a8904801b001c03d834900ea2acc71a8abf157a058c0398acf0c062b642a28ab501160ecc566856106e600a400f85390a7600e40228ac9020e003437c89050f721cfc0a090b7073e037c27b8ad6808b01cc3018ad9157a151455a863d0a7218a409f8fa304e22b5c56182650212090c46e4033829e) (ReplayFast.packedGroup 6 0x8c0108c3085170a2c0384a9786563c02548c17b0b8a077a49dcdd322690eae193906484331a0c10c90bd075624ea0edc20f036e076a4acc5c91bd920a6337830b12b220a44284a8d84560992543c6b90446195c7f647cb8f9615da46fc53111bd29e62058a088d630cac7704099813245d2128c5c502f61ac47858571041a3bbc1284a538ca20ab24fbd161217120a62288828825f088c09746a193ee1a82414c657105127de52991b523b1232e18a88cb10490eb61d68de713ed15862b08d6e828f052c138814694eb1704535c3070a41295660683ef1a7d294e4e18ecb143d16a62d485b10c0927ee31586330d511a864b98a1f060e27ba1d3c3a717e908064fd86a11a45049e08d8ce9024e32ca01dc03b040128f610e87a48017069c00547c780e60e043e34a27a0aa136a512c63d049a099a41dcb2f023a2b7240cc819107528860138021190d27ee35089fa91ff174447f4a1b8cf227c250ac6790d5618b41444a118456098a472cc8b020a34220c3c8e5020e061a472cd0502223122350c8e5021a32fc08a8cb68d371a8434d86408237046c0908cc291cb041c0818cda8e4304140818c3081bf037c3908fe4837f1afc1ee81bf12a5206640c82cd05b22392505c5890d5d0cf619e8a7d1206141452c4a058b8246aa501ca0514060b6475e4a05935e25fc168890a940724d416689ec87c701c420583e293f733c408c8cca93ef0c547154169843a174c0b4881e81c738940719096850719e41414041808200fc40a49f1836a40d24d1c64f0c9a19444d149eb85461aba43dc5c910f5253e4a787129373285c504838713f926de32c90509053088c163882885771ae415d439184560a847ca8679072124264848902936b1bac03849ad8d7e399a4d2c05b043d1fae1e787eb14a524fe169893e930f19e478a497592ea25bc4e182cf131525d64f689af058e28724b7c2cb05aa25fa4aacca71aea090c6a449538ba6395a2c3c5f10892161a4a7c0730702016c20643e387c629ba203c3bb080d25363768a091297244c4c589fd08fe285a4a4c9b11482251623f8a94927b1444896493b833a005a49cc57f0e0124ce64681051a1524b62f0866d168124463768a1292131bb44804905862e271a0a7c64f09c60c240a748ffa02e1822479c5d123b923a61838a7491bf1b3c2e086ad108d2376356897291b3170434448d18b123212465cde707591e160cb887b0f092226111866d062a0eb46f38a7490f71704497450b8b8a142a434c5cb0796114c14a46178bce172c0dd90331eca3a4430b8f2083b32304444886903b221ea3e1c41908263142383c11f18990dce3bc84f284ab01c40568a2e824b0dcc1cf410f84aa0494383810f0f85214e06b8852919311646f8400580fe0012158c5cf0561076616981d8825b13fc09647cd8be21f3212fc35b04bd22ee48088f909c623d245cc1090226311a211c0710846130a453cead1439226644c896681bf010c06f489992d2138c4b841af869a06bc0ad43f387e6372c60f83ef1b89219e187830b1289218e40d8d611aea0cec68e43f387e6306c1f68c1c87e70fc41f98dc28f27006c3c9485790ae20be4178109021e32f242bccef1992046c69c485388a60752427cee91fc1101e1df8406907b23d448084e711d520ee46f88c905a2236241bc6290c7a18ec78b483581fa03ec02d8302906719647db483192260b644c546d38cb21b4a10dc455043520761a8878a90233fec07d4753989e204408281031869176e40e87530bb63c32417cd0b0206338a207c0ed081d144e2898c60880b16942da8404881b16942da840c837f06fc41c482d93fa28742738a08903b1d4c65e41ed83da3bda2dec5a50b6e07ea0f7c1e503de16f240dc81b066a0d34691481b9ac60cdc68c48018a6214cc55245478caa151c40087fe9033232c16788d08837106c7ab41eb81f607ac07e480d9a62314c20d8d2c8b2f436c805880c8247165c09148119886042c65c47c3822630b2146c41b1af507c60418075184e1f0c635412383e20a3461e812319650436081810d021e3412406c53f0c811c7638e8d10842f085c12082431a1d1fce3f9880d020a040c610480d9922045c6124597851a165c088810d1859200e03d808300ea2ffa380c6790e011fd60af835b23c91fce6118c930216323a3d9c4550f651f8e2e88df28fbb196c6fa47318e6226c23e4c6bd0d7e149a3e3c5a50b6a10222c0c0cb0b011f0e11e824318b607a40c4445d846611723d9c3cb22b51eae6258ce7022e33022cbccb719d2042c620428d851a04740838119185d0a360f88105020630ca12ac125051a040c0848c3a824b04941468254824b30f4659812519e1164671f80ef20ad162e1d28ef4883f035c3f48dd11ec637621c4c3991eba0e2420f42b18cea0ac220ec50109c6193c3d5841d0fde1bfc3ba884910ae1b2c02585930b7e162c50c86c30db207e41038950883b14043d5845309c61bac3278e6b098a167c2c885970d96211c41f8775109a012c07087c3083a281450185d1040e1eca3e1c6c3141a286436c8def03f11ece4aa894d129e37bc4a947ab863225420f1c1e303da42c23bec00f016a01a20e9cc0903a6344a3bbc495125d0a36082828c8393005400781c88eb705ec7888eed1b151d6627c87fc8ea702ac78681030216311a39dccf9192a))) (q (q (ReplayFast.packedGroup 6 0x1486441e3800a078a1acc005200d055e00281568697001425a4347800a393a1a2c0051cb90d060029108866700148584273800a09ca049c00501250b8e00285fa854f00147da4293800a184a145c0050d3d098e002869884af001474f424d800a3c6a117c0051c1d07e6002864083ef17242e3891a83eb1bb420e41f18ba2416a0e7c59f0ae5061e3e28444825316ac2d98604824f1734304411b86222412086c2010236049c0868cb6822b0454093411d839e04740908115025230f208ec1cf030e33c408e8c58839f073c0f8870719d107c608481131881073e0c38d22835f18b436b41a989ea1f0a0c5c3a7086905de51388408237042408d4123896e0cca088c5e3071103de32984a8819b12dc68140b783e2200a053c0cd08ed029627b8420814719c42b24073810206ba004c6530af1001e0d58584800b029400280a3000e029c00480051d0a08bc2da85390b4a14ec38983e51c220d1c0398bf716222d1c5f380c92029001e0028e850012001c039838105c5029e00280a300120014742807307021c4c1e0840480130024052c3c30c390026003800500e60e040048405081a03941e080f680130014742822f0a7214ec0048005000e01cc05280e516862b5401e83c1014e2faa052c005014a2b541178073000a02dc12a40a5878200145878bf3019201cc23480071686022c052872b0fce03ac2a6822f0c6216b42d2860b00fa0f8c1458aa508f21fd207bc00517e601cc587846917f60e04206822f0b5a14e429f8c851fba1a3c2878a70816f0fbc1e08bea814f0fbc03f871921b1001e00280730702001c55f80a7045e14e429d8346814f029c00383c3016e0efc5f740b7845e01cc1f68254814f0014003822f0a7214ec1e18009868e2fea003c22f0a7614e41a380b7000a01cc00f85390b4a14ec5fd8b6317ee001c23280cd14ce22c47428a65014e29b4389894f09ca40b407b90e10e16002427d847917ce10ac5fe40f78a7214fc0bb818b16f102de0028073070202dc2268404816f0f0400280b7014e11c205bc22f000a09545f580a7076e0014039822f00e202b45af8bf3019a2f8c1f78ad5000e02dc25887df0f5e1c6c23b8b4321c610cc08084111ff62bda05bc22f00e202b40028a6d00e614e4533838316be2fcc0668be320d2001c323853b14d20e642228e850f9e29943a7901f0c1d029e05180058b4a18a405380f50da218f4314863b000a18c405380b701ea03cc30a80f7077e180c11786310b5a1b8426b86032122112c2de8ab5094103de05380f30c7a18a431d80050c621f1c05b84f2814f169431480f70da203dc002861503ee08bc31885ad0c7a1b8405381110daa098c57e80710dd626ba088c5ad0c621b8411781f906b208741a58a25140503de00286310b5a03dc17c86e1045e108a07bc6150cd2001411785ad0c621b840fc40058c2a03dc00283bf045e1854002860309ae1854002860307660d841178073003e18c42d683bf039e0cc41af83590b361b8c088909101e62ab40038e3508962e240d483af156e048a0d4c5b50b6e06a2088c615039e0d64002835f03ee0efc1d9836101f216b41988603045e14e429f8fdd080228f471a8ff1171204445ae8b2f16a62d8c1ca8b550d1e0aac4ef41cf8c2a07d40e7909101e616f410f41cf83ea03e430a8005077e2abc0fa8401039e087a0fac3410c29001630a800501ef03a407780ed0c6e120c14540058b4a18a400286d10c2a00140fb829301ee095c19885ad0c7a0f0c8998e35076e0a2c126836101e6098450181f4851708bc31e86d504c62bf414542938c2a18c407b83591dc20a4a0facb53000e07d2149c22f07c503de117840b154900161178073070216d42d280f70ef2001417c82ff054e08bc03983810a7201c455e8255052626e2002c615068a03d428f80f704ae08bc1e1840b000a2a921a2c61506be0d061a082fb043d0d0611782a6835306a47d1804e82232abc039801f0702001c73b870502221c945838b39131a42ea088c83b020e044456d41f580e60e041a08aab088d00161988aaf00e60edc71a836103ea2d6455d8395156600120fac0730702001c22381f50b02421a0e7c63d0a7214fc7ee8267045e01cc29d81cb054e2bf44c28345033e073a1cdc1bb07350d2e2d686310dc2029c5e086db17550d161a2834b169d073e5a98007039d111e3c58ab302ba1d343da8447154d1e2e039801f006e1e2c3e7844716b1065e168819689432f04039853917fa2b5c2508b768c6f18c431b813b026e20da55fc3bf08092af603985391342154e2a9899295730efc83e4ab7820239da1b0ce3506c12ab62de80730a722ab255ad0ff0e452ace5a481a116952aae5a980cd1775073e5b681cf16f90ebe1d78aaa955f2c3484d439580e60e041ca4aad96922d4c55d84a116c52aae5ae80c316292a9e5c181a116e50d1e03880ad068d048e86a806f0245219e433895d060e273a3e4c7c9154d232629488c90a552a9e2938e650a55070e008800f03862f32552c0711ef629b2551c5c702552a7e6338d1a8ef732d40858c3e894717448b84097817a005404b877a8667128c199418d9c02063254ec6770cb212dc35546938d2612ca406c5ab1dd508ee2b3819e813708ec04d44a38c4a18ac25147c38f8620323eec4190826317a022c53b008915f62be87dc8043) (ReplayFast.packedGroup 6 0x106446d8fa50f321dd42e8820703e2112417c441983aa0a940da84ea83ab0fec47188d5120204441528903062a075446d82cf093e1e5c748884b10b20f34475841911fa127c3cc8775062a17a40de85d1040d10661fd88e304462404088864f0d7214cc336804b10560e8c27a844f20c223e20eac2a51212075447343fb854a18e448182a50262240420c82a502620fec7e544198dda239a1fdc90105be239c7bf8ec887ef36dc15243eb88ea03e213bd12f012238b470f8491070509b60608fe884a70244897827704da094c24881f887c71abc6c18070851b0a346378d7f082a35f2146c28d18d2104c635428d88320a321ebc1c122690f362738fcc875b1ff43f687d31d16091432f43978b8e0d4e4d186ca806700cc61584691b8d0cae25b8e6085fb0fc484542dd85ba22ea17cc5eb11dd0bde2d884d11e510b7626f9078854b01c4056811084bb1acc4ac425ba386033210dc307109e23a2096c111015a1282066c111025a02b403886591b6e19cc47188e704360bfc18088db119e0974285825b11f613d479c80cd1c0613bc47b88ef09ee23e212ec30711a9096e0dd80ad00e20fe44758db711ce1964377850b0f3623ec37f8f390ffa13bc47c421b815a01c41fc88eb0cb219cc36983eb1c0213bc2d188fb0e6623e2096c0ad00e21964339812d05da09741fc83eb1c0223e447585a30e6623ea096c32b0c4504460968a6f02222774194812d14de04444ee8623041704b4537811113ba18e410d8aa4825b04444ee812d11ea082c53686ed1cde2822105c11113ba04b48ed88f4825b086c50483fb0222277409682e7124d04b609688550eda04444ee825d14ca086c50489670bd20b740db820b14ce14c42b190b9145e0e5c4d0412d8222277412e8a650a0204b2105c1110416277210dc111231627720c6c4490ba20f5c1d383b10f3d04b64b383191fae012c3338a69056201c2088c12d031a1b0c08889a108e22a920c6c18d11ae29ba0c6c12d1d7e04444d0818d03ab06d423d418d8db204b436183e2825b29b408882eb13410446088812d14de063447a815f03aa29b417c89671c020c8418a8a6723c6428c49341d5825a1b0c1f182cf031a23d4088815f025a29bc190911b1dbe259c8f18a67041a0c540de8fa50886249a0c6c12d14de086c53185070cde063453682cf096106360968a6f0436298c283831703aa29a4341818d04b6249a0eac11103aa1b74532418d8222124c26f82f7043a04b4537823d05ba17b48988967031a1b74639843f0bd206f40288a6507ee28ba12dc1111b6e01c411e81cb086a11cc533421b843615ac534421b825a29bc0808111047a075453289670436293428484b4843704b4537831702220b746f586dd09be148453641d5825a29bc336822301ae14041d68966825b235c088ca090d720b74088812d0b9e29bc0ea892706a606ec748821b1c7a0ac453485330bc20fe427785a1145e0f2c532421b822204b421141d5822204b417e411194120b1c11182dd14da1bb45528a6f225a3a8c78085ef09ea299c182853103aa470c4b3876711ea0a9447481bd217229343cc892704b601842f587750f82202c2e98a651fc2081c288820d14d2044453141d584460b1c6e888e912cd04b650491c3025a01c447a830903aa293410d8a6509fe035c1e78fc50f361bfc26484df1e72299c88284c1124d086e50491c3025a23d41e687990eea01c40ea8a4d12ce3a5410d43cd861240cc10dcd91124d075632582231db6298c3358edb14c619fc7058dfd12ce299427a821a825b23d418482c7044619cc32c812d0f361bfc26b8a4d1c063b6c70584f514c6299422a80d7099a07541e584df079a28ba26bc8f50cb204b43cc86b905ba0fe451783c7056229a48be81bd12cd04b61849033025a249a25aca4d134223d436c83170dba29b41f182cf095228bc30b89270ba608746c78a690cda12c646589668953449c27688c8854b282488c8a0911ea0c24165858d0ce63a8c76d8e0b14ce298c532864d054a20fc254426581ea0992254c2dd0d96137c8df8eb4894344b40384483864211de151815f05ea0daa22bc3150c2d09562bd8edd0ab2437a0d1c2551b6e068c4fe420b85da38020d1c1a305da415c12a41a393960bac4c981a306621b64519820b05fb177418083eb0845082e10587970d8d082e11186d90d6a108c51784510cae173c82e91651475068e185830f0622272c1768e5b11a504c61769056825b0c047db40b389fe0f3c2f5806109d206f418980d705fa04b43cc879b19d602043ba874308ae082c09881a3018202ca238cf9b07861c02223c5ed1dba198c30344358bda15ec2b6441f862e140449642a588aa107a089c1b50cee0a943084109822610d4223810918ae119c62a4447991a119c6454435988e119c6224113886a04140898d0908ce342a21ace21023e33bc2338cec88670f0c2d4838e885717c421c4421a23a3da2142c679036a08061af8390822b18b4142410d84020454086422f8ba608ba156c60f055a035c4ed441d9bee272416a8982881b0b9430d41c381ae193c11182cf0d9615cc41f859f1f71001600281c2880b00143e441bf800a06fa200c0050d3509e60028278875f001450d43a7800a161a0f7c00503dd0e5600289ac871300144a94383800a27c21b0c005136d07b600281ec86bf)) (q (ReplayFast.packedGroup 6 0x14a48e98a6f003a150468584f100a60b9c01d80d901b70fec17c40538976474c2948d0b09e23e343f787750a82014c06c82c50a5e409c0c78cf301b60514470899f121a264474a8942828b05ec06ec2d5122d036e2ca89ba81b312ec8e98f8d0dfe212403e40538976474c7c686ff1092014c03ec6cf1541014e1628fcb0a5d00ee198805b180e397c17a821d103e3d3c67e8cf704d2312401d8cf480a305f415b81bb058e088c22985310d6e084c10a80510e4e13541c287830efe05943b68dd10f46028454882b50372053406c87150ec2051437b4051842a084c0be829102c900fe27181c2803b29bc2618051003a00fc4d8845309c2210c31a862d0caa0e1c03e80531e8611b2029c2e9038213841e587d50ba6450a00ec01d13dd00fe00e805105ce273a00ec05100fa26c432a84bb02aa150c06d883f003a28c41808a4b146e0b3c365401d81b620fc3e887bb00fa05542a289b102f2150c00e822300a2072c32a85410796077c53784e11f86197c25883f500fe091406e87050c5e2c14029803f2245037618088c681b729bc4d8807d00a2055452083cb0fd215140ba8543003a088c0e586550a8214c435b845309c21ff48ae87a301b2036c0c180dd090a11f438781f108da1f543e987bd108a3f0c0ef807f160a231c38840dd830626c403e805102aa29043f4915d01b6036411186550a621adc22987a30ffa13841e5854502ea150c00e81cb0a8203740f8846d0faa1f4c3de88451f86077c03f8b05118e1c543d086f70e1e104c2ae83a081bb26c403e822302aa150c2a28a410fd21ff432a85310d6e114c3d18183234e13841e585410d1603741fa87bd108e066a06ec9b102aa05e400e86550a82037425887d3108a066e0ef8aa081bb12cc3ef87f70a1a110406e4183860201420aac183037a25740cd81830b3e164c4d8822300a2072c03e865514de14c435b8453070e138430f8d8b0c4e3a2c3d18473100a11f434587bf0fae0fd4258807f02aa12ca0c1c18308a604420c1c9b10446195429886b70336060c3d1419b80a226c43ff819b1b1629ba0efc4e5059e0e5a0cdca31030e0c04525418784460b3c78141839362088c028807d1ba2061c1808a4b059e060c15741878fd214c435b83cb0b86205c537838709c2362c3138e8b234e0024402847d0f7e0fd403f8417030d060e18282230552195425d8a310602292c2e08a3703860b3c36588ed108a1e04124868d1492219c23b89fe828b066c386405180fa26c432a85310d6e01445378453030622ac454891b139e17140bd8223059a06ec1708f110912077c0d88165029a01540508715049e05143b087830efe03647698dd10f46152c81983850dee1c340ff819a85c30b34111817b0b8a114c2b886550ed61db43fd87810576211c2a5824f04921994235828f0d1a3dc45248e83149505960dd82cd044605ec2e284530caa1c2437d87150eba06e404f82e103be1dac3b387fb0f020aec6e88249056a1a3406d8793056e066c2a58165070a1bca0cdc55f03350b860a68054837306ec166822302f6171432a81450dd2036c02a414d859a00f41e8814c8307014453789b1126e06e43b9807113de36dc16684a1143d01464d885410976290402882e105be124c279893702f606e453982d9030506e623f8aa081ef13840a888050f7e1f5c07b41839a82409c0c740518222287c49b84e1070e170c1e589b10a8211fc0bd815105a6189c402880700a21efc3b783f5217225ec1769027031e29542618eb706c105fe27d874081bb230c872407d94de01f4520408583063dc203ec4531362195429886b707960e1c27085c30c92129c6b6817f010a1ffc40287e90fae457432f84b1007a027c46181b90fca1cfc03e84fb08fa155406e41b980fe00643da8717088a014c20b8413102e0dd40dc86f88963114c27083870cbe032423644a18376088c1c381510eb61c9c3ff83351e45053622981bb0446051415a87990f363b4c37f8de108d6132a036c06d0299124e270811088f7173c12644758c4a43ba239c653230e11b20d1c1a314811176137843c82ab05543f04301860220cc15243638d0a0e0a18dc5b30b56093215ec2bd0782117215ecfa9063608cc16182bd06c6203222ec3bf13d5110e16688ca887f38fc15241f18b8607c2217c4e7022109961328d68883b116435f867709a5099663284151ad509861328260837f195c8cd40e18bd20382002c5d30d7e00140df44198a2e449a1fdc41d13f20b1c51442f9883a26ea16ec48f03f10a16229822483fb1aec27887e3068211241d885fc83e3114c1e58f3e830b07f4897407580f601d4609909918ed02060658081085d02560da8f3508ba445c17290fd0d820a1415082e51e5e1b041d780951f2a19e40da82331e6a1f642d581c706be061414483790afa44720eac6790b9e15420c6c5a70a4e063429540cd87f6238c0ea82a520ae38fc15882ff060213c427788fd11b6233c08880cd11d623e41118657037621a448141d587f6238c46a81d503e223f417c841911ce0b7446d843588e20a9216ec90105960a9408882231f4a1e5c8ce88f7225a3a8c49e90f905ba23ec46f88f88833075419188bf03a90be615281d5060a3c020f8c1d5054a17cc7d088d512020fec47181f111d620f42e385210832236a0f8c2a507f6238c46a81bd1202) (ReplayFast.packedGroup 6 0x14dc299803516f606642988765102600ec5d6803117720ef45e1868f0aed00ee01d803516f60154581809100f6068480e8b6a80ab00c45dc802f08d200dc3d6872b013500ee01a8b7b00622ee429b8533173606940cc875f0f5200ec5818055006e2eb202acb9b006a2dec0d285370a6606640188bb90eca204c02a807d877a2f0a01dc03117722e6c29b8533006a2dec0d281990eca204c02a8bc3007601ee29b8533006a2dec0cc875f0f521d740128031177200bc29a8531003e1bec1c68465177a03a40798b5100f62b1202ac5330a621a540d98576806b09f45d48275173609ec0188bb9005e14cc298803517861a540d98577101e204c3fc87a90f220a6c14c8335047a2e347168b0304862dac70c81e9158a00dc5d683b107722ec45da8027050d00de29a853108d20e3201ac05501760f045da803509362ec401b807900fe030201ac05508f200d413a8b9b050209ec55885370a6a14cc298836303f238b42478b0316d6090c0c087550f5e0e7c03e4055806a09f45d4827517360a0413d8ab10a6e14c402a81f90706123c7168b6b1606090c0c087570f120ce405c40558c56015401b807d876e2ec202ac28115620f045da808300f22d44572813306bd00de01a8275173600dc01dc3bd175900de0188bb9004e00bc29a85330a62007c84f80370f1a1ee43d6839f071a12b42348299160608f47164035854a09d45cd80a10c560a043558031806200d45bd827500f900d601881a700a900c601d85370a6600d45bd81990eba00940188b511606006c01783bf176a020c37d403b8a6e14cc01a8b7b03321d7c01280311606006c29a8b3701161bd401c804320522b9201ac031160609d413d827d173628445d4803506720eec59b803b0c56001c5b581670786436a01dc02f156214cc29884b90d0e098c14d8bc30f961e3201ac03b16a209d45cd80311606006c01785370a6a14cc23c80bb092e2ec401383bb175a0e7c3d887b70f521e3c01a846b177a058419880ed052e2cdc562809f007a1bd201dc275173609f45d4833700622c0c00d80c30076009c1da8bb08187041c59b403b807600bc73b40c1958a426457240a1956206940d981ab16f62f0c5b5827b05020b7204dd005166d00d629a8531071900c6716809b00622e6c0178ab10a6e14cc11e803516f606643ae878705321a1c13b80bb097100d6018843d013600d45a883df177e02440748bbd15622cdc13e828102ce2ea41c19129024203942488463158a080c1be837915ca2ec420d8bac813700c403ecb9b036601561e18bc2806b38b40188b9b005e2ac429b8533047a00d43ae819916f609f45d48337052e09dc73881010e96054c01dc08300a500d601881b5047a2e6c0178ab10f0e1d1c14b833717520efc13c8bb50922020c0c240319562094c1388275017638b47b484b8805f14dc2998035005e2d4406280cb01822c0c5cd8b1d04ea38b45bd8fff0a6e14c402a402f806200d429b8533005e2ee406480c3019e2c0c58e8b9b04ea2cdc5bd81990ebe18bc01d4055847a096403e403b81d203945de8ac5007a015485f83f1175a0ee45da402f80762c7405f8b03005e00ac29b853501ca0eec1df8b37158a2eb45da808f007a1c4486c4087807a02160728ac480fb06045b54063811e2cda01dc031006a14dc299803b020204d40998b3717522b94021807d16f606640f0806280fb00ec0998ae5026e2efc08082751736031c58180e901ca2ef456282ef00a70efc5da403b805e00ac01a85370a6a14cc01d8ae500a6021c0488b371606010c06386f517361d7c13a819916f5014e01a8ab10a6e14d429980bd1d9e387c23c849117620e0c1cf87b70ec60664029403b806a2ac429a85330efa02f47678e1f08f212445d88383073e1edc3b1803b00a72dec13a8b9b1c5a031c581403b8a6e14cc0cc401d803a00ec02981fd0976007401d805300fa29bc06689b1154227bc2e0803e80fb0f4c2e886c11eee149c1d386c10682071c0e2845b089217441d883a9093a39f46c4801701e6026a029c01d00761124537807d0ba2036402982e7010a451c1c089b1154210a449b4085803a00ec02982e707a61124042840307621f345fa813b0286028416f805a814303f43a880a8810b014c00e803b08920f4c2e887791cb5016e10f8f0a80a7007401d80d900b626c455089ef084a15d4029893680b70074537807d01b226c455089ef143e1704535897280a706ec128403b803a036400e8a6f00fa00ec0298541097e2a842e086cb058a021449b82e700b605a406d40859ee226c2029caa108a620fc4d88dd1108a1e044238ed30a621704029808512460b9c02d89d9057602840b8896321660f9c50340a185ce27642a4856f0d1a297c4b190b30906281a042c847126e0b9c46e89ee80a7211c2988a59079e09744b9403b94de01f42298541097e00741f284bb23a600ec06e8053133e22bc47888ad14c2035c06a80d10b822764173892305b23dc40bd80850852211c422883f070a1db43c087e9098a167c5488f11091201540d887150e121bdc050817280a70374537807d0976474c00e8e6b0dfe21240298aa10b821a2426181451cbe08740a6c58908c105168c5857481bb007406cc4f11c7e130a03ec4df09c6130c71f8aa080a726c403e80db05ce014c49f8a2880a73dc406e403b8976)))) (q (q (ReplayFast.packedGroup 6 0x2e401a82a502221a1c17580c3018e032c09890571d3a032416281a301a2014c4958a830942278a029c47902220a9434382eb0186031c06580c10262032401a8e9d0346034415886b509f21d6405387ed13ce014c54740d1860202e443e890b134e26a4398839b12fd033e01a8e9c819702e4545801d1529032618081d8818f075415240c3854a02a4152825b019200d474e867302220c0406580c30eee2462061c0cb054a096c0648479017219cc08091e5060a00d474e82eb0222030406382c9234a030c4c940cb854a096c0648479017219cc08091e5060a0bac01a83011256269c541850b018d032605c84f509f614147018a50818f11e405c82a50ce6096c08091e5006a3a74088832913c6272c05389e6818702e40dd850b15061ecc51c40c1854a02dc17f9056816f0fdc05b40b989de10fa05bc0ab1315005e11c8017058502c66ea884309a20f62055c2a501560fdc12d8111016202a450b40b187ee10fc2778a13054a196474e89fd0602244c2c8817b01ee187c17680d7138502ae05b80b1015502de15280a907ee285a058c2a501620aa432c83f70cf21a8428540b1854a0fdc09889c281570c041fb891281533b541dd8986814f196433c849481430c2c285409f8616476204dc67906bd012610f80488107020c0e88d2708ce325a04bc2650fba144a049c6c104660b042d585b30b76093421c408f836e021a045c31701ae04ba043c6b3078e1fc41e640858cd611548b4817e81070744232846b193101f6360834680f701ec1524017838e005a03dc22d00f6004444d82c080f716242308f3480eb174420440638ba607ea005c4150015017630285d303290166751807080a7088c0df4049877a0ee430640478a62194411186b908a21e8c0c340438022162486989ea807b117c1bf401180220c8c78040378b720c6a010c03b02c1006622684a2802b043406640118546004425b8a0a8023014c01b8355054619e403185891dae18b41448011002a0ed487540118076087415e82a30cf200dc1aa8321007a018c02985891dae18b41448047223606446db8687066203f407c9099002201740c684ed021e0a7c40c8042802300ec07c9099043a169c6db8011009201641dd82e30322327c066820b14062a7c3f987530042154c10b80b7048600646a240478392384c054804701f1018e01d82a3006e0c8402986af142a43d42ff819f214e05b42028055821e0332029c2a3141600dc19086790b4e0d7c10e8355007a0a8c716911b03220af46db868700760cc414580bd07d603f4007805d031a13b414f8a030087347c6d385611ade01d40ac403da23619e42d381b50226080201bc2a300760dac17885891b6e0af4151867922363b5c35789fb0c8611d401b84b7077e0ed42d483690776025c01e84df09b6175c389403d877e16a40c980ab076a12ac10e803b06d60b1401e84f502822fd42918f53008614c4029887b0d96211c4228ed30f7a202c3e9805500c6179c03e8a3300f6153a03ec0d30cde26ac4f48931088625b203dc07b124a06dc4b2407b9b160e1c364892880c7293c42287db0cde1234245802708a2265c48e846f13a101565378055124628b40a8899e80ab015451980d3148d01561c38ec714f9014e55082c51502015402989d712422584221899c80ab26544e688cb12b5014e29882c50b8627b44b881bd062a3d92021c92f0086014c4f98a43136625dc22b8aa880a721ec365883f00a620044fa8a450d2e25e2029c6cb107e2134029858f13cd014e0258a8e808724bc4af89d51336296c52e81b704460c543c2403d8cba42840a5403b86ba0d94152803b007a19e47ba85890d5e12dc0af8096807b43d41da8368807706bc316863507861aa201bc625022900d632c82a48063024c80e402fa25e0d8c7164015833e447400a845d0151007e27389348033032c0d9881c801b007c5d683b9003e2eb400683bb177100360188b1d00c6010c5a8800d006e2cdc01a8b03003200c458e8119022e2ea4572802f09322ef2017c031163a008c01785370a6a097c5cd86930fbe00ec37940358032007c5d6802f007a1f7c01a84b28033006c00c8085160500360188b1d00c6010c5a8800d160600dc0298087166d014e0188b1d004614dc29a80b10e5e1bd400c8084801b007c5d68031001a2c7201ac68f00f9003601a8031163a208c39b802f0019010e0188b1d00862ed404180a7006f007c5d68031163a00d624083b11761007e29a8531003e014c5dc803707162c0c0458053177214c429a801f071a11945de8037160600c458e8533166e023c0748b5100aa01ec7fe843b006901ee1d98bb080a7014c03d8b03003e14d4298838d071611ac1f78bbd158a03b45a8808300622c747618b3680f714d4298801f071601ec029408b976a01ee1f783ed158a03cc5de401f80622c7400f8b5100aa1e9c396826d166d01560188b1d0087040c59b40358902049200fc7a7003e010c01a8bb908d200f45814035877e2ed43d387af003e00c458e85350a660ed45d890c5073a2efc2088415006a01bc57240438f5a1cac0188b1d0086403458140438f4e007c01ec031163a008c29b853501ca2b1459b803d011e1bca01ac031163a008c29b853502762cdc572808f006900ee01e80ed158900d602186f2806300d45bd803b175a00c40d3807c8063) (q (ReplayFast.packedGroup 6 0x37a403c83dd009a008c0128027018e09d4140827b1f124194036813300ce3fdc5428839089e162c0b6816704c238b407580cb01de22d446288750bca028a077c023004a009c077887310da178405140ef8046009401383150bd227a4051888481db220c4358315114103ae1988863072a087a036c04d018e0a0403640df832a0dba065c003005a329c6ba89552049031e03c9065004a009c6ae84311b9e06646ac4079809a04fc6f4827f00db0f7435f84dd0c560d7a02ec20517e900460af831d00220db2027c42303221ac2023c0c7022a05ec0924021994209046ab400b877e0f0c00580210c19002e00584b70016057c0c0400ba386002c01d84228017057c1e1860d0016168c02e400b87861a8c30683bb23760ed41b485a7008e1a748e1800b095641f4784821f1bbe039c027806d09be03bc076853d02e205ac0fc844f00f2029c60880af88e205e203ccea100120442036c3c30c1a470c073800b1bbe0eec1da85a9015e136c26c863f09ea04dc09d806d058a03ac17d80790d421662053c17d128e032c18780d880f3039c08884e701d2034407b80dd111203ca036c4bb01ce03fc0f4826702f201b408886a109ce34f4097406d9b36365c67d8cd518ea01e406f404f8e46148c06183f301d6015c09a806c808f174483e83bb009d002e1ad800b08460efc1e185ef0c1a18140108fd91d11002e023800a809f103c1c9404786b614747f9812280170efc1ad81ab0b4e06140b08ff30d4a1a743518687034e097c255860d025216a42b480a707760ed48dd90eb04de0a841358273089e002c391912721ce013c07384df02de05c4088804700123a840a1400b98ee36746d38d990016355a0d5c35b1fe644b20c2c0ef06b603ac25b81611fe61a9434e825f077e0eec2038d370b5239a48738184834f069c1ad81ab0542108a0d5c35b1fe61b9c0b041a786b605841628e5b02f104d603b81370b1204d409482bf01761c040bc8f7d0b1216a421587230d423632029c18f0662014c06e41a58f561c843bd41a381ba043414280d08343068c0d0419b8336063c08882a5121e3a8c18480d70c0221ec0e741a38336063c198819102220a947348ea309ea21ec24386891232016c48f41a18dda24da0cdc92b03363dfc17986e5120e0bcc48781bd019a063c198891f00c217ac2f78471121603248598223001a1e6410d854f041a234448c419b8e8a24aa0c7c1a10336063c16b86ed0c4106860cd82d5033f1bb44d8419b831e0b147e4418f8de225bc238807080b3063c32280588333230c43883151115065600882a481c7075c0714045808a429a035ce3b00d5047e0ca8cef18ae047c69c4195917224ca0acc1591062043a03dc2e500f5064633982a4831f19443268980831b07e42ec8f410aad061e0a180e8830b1c8c1f980e793fa290437680d481cb290421780e8815f039c05784710971037e20a80de815f00ec8698185043e0f0c07283bb030e018c2118ed5015d061e1df8128830b434c1e1803b0bde0efc366821e807700ec869418394b2034c3768a0083032084211417f85ca418a029c2cb00a500d601a88a6823700d408d417d806a255a0bcc03512e905de01a837282eb00d444c4173806a20d20b4c0351059059601a85f882b300d48ea4155806a1c4a0a5c0351d19051601a89e4828700d46624131806a21fa097c0351525049601a8a22824300d44634119806a2aa208ac0351229044e01a889e821f00d450e410d806a2a22081c035117903f601a888c81ef00d44d740f3806a2a62074c0351541037601a89ec81b700d453d40d9806a271a06ac035147d034e01a8a5681a300d44b840cf806a283a065c03513f1032601a8302818f00d44c740c3806a13ca060c035126902e601a8a5a816f00d44d940ad806a29fa055c03513e5011e01a8a9b13de2a8453e8a95136219c402340a99ba608e40bb8e7b0585029e225842a809f44a441c80ed009d02863418a11225e0cbc70e4053806a24d41648a1c80a300d45508049806a141c53d401f803e00d6067805100a60a942c8867d006a0c041fb86bb0bde3b847518821153a09c4497804908f62464088805100a619f401a8301017212f41c387531199014e0298035060224a2028c03500a60c0449482a5006a0c0405c892b00a200d4175811108a619dc32c86b50602242c32b8e3f02620ac405484f1121e12dc3538931125e246411185710a6619b42574051806a0c0449b40358222102c1fc840b006a02e409885cf20ae082416280a900a228d44f189a709422a0a028c0b907ee02ac4c44035814e030c0288053054a028401a80c1016d00d602980510186028401a80ad12fe031c4f38151100e1dbc85c8946815b030415240358796114c35b82eb054a19e401a81d5054a032c18581bb0b960ac425b86a70ae202b44d489ab0a6235b42f09162815b06ec32b829d04460a5454740a1854a19e4056803507ee283453e88b313c207541758a7701420342061c05100a60fdc12d80c3141a46944f040c3854a124c76d80c1016e46944e9894709fe39ac8a68e9481830c0435d83630542082417f88270baa0e42028c05105d6264a028c051014f04c42054051881601440548a3880a3228c452840b006a272c0dd82230cae02ac1698053146617140bd817d00a23bfc2b8828f0655014e06084790602) (ReplayFast.packedGroup 6 0x18411190b3056e086c3cb819b041a0d3c3c087a5049615c4235854680df44b427a8ea3002a03740c789e713c6044446c89d280571af40668331002a44b4238863909ea146c03780dd00b2008c4e5818f0056278a011c4491e160d0401183d300b607941d8807480df18e42388f01060a44b427a8ea3002a033419881790222006426f91bf02a9006600c806f0446214c4b48a75021901be4a080f71f7e269a00cc96b025e3efc5414015802a027c50582a4802b235c09685150a3201bc7bf809f054a3e6c2f7812d0a3243340b0811102f23a8c13880cd002a069407a85f501e203242ed801906ee072c3a98465013a331c61b810519750276052810b013902966008c551fea311200ac2a5013e02947cd8639002a05ca052c2a51d4604b428c80cd014a1d4c1bb8eb7002a136a052c12d0a3203343f9811108d6176c00ac2a505ee04b42678f010a32033428a809f0bde1af47cd863904d600540bc84010f4a07b40d240a1835216ba00ac0cd02f2032400a80f8813f0efc86985ef1caa12e446b821f0ba641f204ec11719d9024e0b080128123031405f8cc280db01b407b40898186055442b407982e2167454a4077808628642bf844712a101b60cf898a80d31afc27684a91ba60d02027c5c704410046034804f12a20b7c0084069809e2a5c06880678dda25ca027ce6f009d00b606b802c80bf13f43f5404d8be210ca011c3d300450116022905c807700ec0b04045832a363a01fc2e9016100f60ca821e806f0c64070402f87c200f2000c001144100b670382b30b26089a015c487055900a64a5810e804f06342cb4025832a0cba011c5d1074d00860c7814e802f0a8405040159ff60692009c1490029003e52889d3007e2662003c1a301a5000e2fb8dce8003000c037804d027e04cc0808001000600a40168027001e005c13a80bb002636bc5e88d752152159c003881b02b61a446de40138002013413a8017001e000c09f81330042004c19b8863174a001a010c0271a0e35f419b886b01260c5437388a0802f013409f800104ea04cc06f400f8006403c0268133000200a40138d2f19e2302c00783b704ea0ed469d8d1d1a6a36e41d883b30f1234ac698862f07de435a009c13f0046009c02f886b112602ec85488950cf603b445090650cde029444b400f809a04cc5b080271a5e000c09f80010662001c13a8862800f400c10f85d301390006001804d000204cc0374001804a013468b8007027e0cfc0004007800601ba000c029005604040a987490c5e0094001900f181e009c6ae80010762356c86c83b31abd000e0138025000635742188cf5002601b4026800f1ab2001c68b8133002e00dc18980d710dd001e01280030042355c0078d59004e35742188cf5002601b40268107005e001c01b8e9701da02ec17883a5008a03bc18a8068806f216c18a8dcf10bd001e00383071d2e216a017c10710ba024c74b800680430094001800f1ab2009c6ae843119ea004c02682ab01fa063c00b80931a2d005e4a3813310ba0c646e7888e801f009400180271aba109c6af8cf5170e004c208804d027e09c46aa800f065e0cc400b80212186126c0174021805a009465080211f75005e014802b004a0d5c1aa8d171aa60b6c044400f804a000c026813f004e35742138431064601dc00782568007013413e804d002e019c01b8e97000500de88e80b5006d000e0098079000610f45468091000e0bc40764091802e013409981010056009c6d78d051a46109c0488db280f309d40264003809a09d400b8067009a04cc080801300da00ac013800300f236bc6828bd11aea35246918431084e10b46d980911b1a0d0c071823f13163064098836703de21841688876812303c407a8c1905fa36ea03cc04d012202ec01b804501de01a418a888508aa221a034c86f08aa21b2022c145004a009c09088b7110222d44478875118a194411184550bca19c44044007813e223c18388748007005c02681330202004c0138045076e0ec41da8003005201a40038d050e76325467883371c4d001e0348029000e329c4aa90671a4501a600180291a3a328c6c08d7908d24162003c069000e353c6a58d510d2a3b12034c029005a32746578cb1066e1a540ad4007800e090c04f8880808b341c6d78d7d195634bc6a68337000d00de0ce821907b60f047994017809a01143be80bc802701e4026801304fa005c1ab8076802f004c03c82b90d8200940138d5d084e0ccc007c0251abe345c026813f2132303c0138d5d000200a40158069001e09c47678d55002e354c1a6815d0e9218bc86c83b11ab5005e2ff83e2802701e436082a9009a00940138013006e35646ae8cf51a2e024c198833b1aa6078c10f4013826601a4009800f0466005a01bc04d047209d403c8037018e08ec065886305be109c6988d19085a10c4117860911e617344328ff111220ec470a8c0b07de074a065c079047200dc063823b084e10c416282a900da01346ef8f6f05be156413a8863112e044c43c80cb01261cec52980f501e223fc4484093805200ac083809281973524093889c818f08ec21386c103c6087c0948e7e814708cc1614037804e36bc68382a9009a00a4015823304ea0b0c6be8037020204cc69783370127388c73c815280f301e42139199004e00946ae827d009901e672d809280db))) (q (q (ReplayFast.packedGroup 6 0x5400c801d0dda036c0b280d10cde232c23880f6803b0aa4057401980060aa4350810f141a284c4a8866f09f217a436f88510f2a127c00bc471131500460e58011021e270c2e4801700060054509810f00f602f4052805b1402129408840118022072c0298017a1fa0562008c011041e06dc0e58015002e006406d816501ba03dc3378f6b10aa1db4788812f0b3a44d40e2818880331bb400a4017802a1bb403d80dc802b000c5458679002711c400e8e531529001e03d89b0800301c4003801302c20002009c1110006033400980e9151602cc50f4013802611c4010401380060a7c066810d01b6037408d801f0116035c07980f70422005c1628f1e800f000c06680710222004c00c810d021e01bc00a801f01e637bc003401f81ba035c087831108a6178420f866d009602943ce805f10a2014c0698e511e92137c263401580060064037810d019a0b9c11880c1021e19dc07b801f01e637bc72980d3025e14c400a401f8182043c188804b10aa1db43ba80d11d2a42e406980bf025d0066066801900420b9c0ac801e804303340bc801f83ea244200cc0cd046224440fa84e30a021bb416280531386140c18b80d7142e18643ff80988027000c08880cd01d22a2c50f802113de0b9c0d08231000603a4088818f09c63cc4423876d0b92007454a859d02e2076c4b9400f8dda0372001c00f054a235c0018013021e208401540158b8a177c068400f802a0a948968f0111ae000c27a83051042033400782e708e200640bc8a13006a00b44e1400f854a235c0018821019a004c7808ea30222005443d8471065200640bc800f039a284a009d12d0a36000a004c009008612e2004c5f10012004c1ee8517071d004e01184b90012007c0aa80c3014a004c08080030d0e002c05380b1077604bc1c38d771aca36ac0398d29027204f469b40238972087c2f885d31571007e1da801f07a611242f8800b06d20174141401f87a611241da87cd02822fd2004c4b900060024052801f0a4e0ed43e6401f89da0eec3f14009897200241dd8ed480130f9425c8003019a014425583bb025e0e1c2e1802500460d1404a80270012039400f80db01ee027c068402782d2033c023845108e5002609784ab01b60304228800902f601ec07b4025897200ec00580dd021e0e1c00180cd0612009c1a88024804f03341848003065e35c2012c32f1a41008e06181550a4e3712005c4b907860efc3068195043e0f0c01983bf025216a42d383890c1a0eec02c80a50062065400181111daa1a8c26f84ab054205e40058273089e00f406d806d01ba043c074882901a5002e1e18033077e18340ca8129006216a41dd805901860a840bc85a70712174c76a800302220ed4017802509760294351869d09be002c255802303f2009c1ac8237007237241a3810100aa171c7508353007a0e1c42284510fa607cc350873519b2024439e4055814e1cd402b83870e3a1ce466c8c1500fe3b0a011c3c300660efc3068195025200c42d483bb00b2030c0bc85a707123b540018111076a00bc01280a509be12ac22784cf0046079c01e80a700aa015e05b80b9024a02ac0568829023101560c38702807b04442e38ea10c9e406c1a940258c1a04a401883b5032a000c2d386a30d3a002c02a803d00ae403c11b81f9099e051c04d8025012501660ca89a500e900ce01990d280ab16a409483891fe2062a019c4b9032a087c00585a7032a07ac150834a806315a40514023832a169c00580f90062018c10f400380063c0200dc3690766416a001c0150d7a0ca41968019054a44b423885250046029400d8a13021e05e4001401ba25a13d42388ea3002a03644e0897d137e271402c860f075a26f2000c09d011201f402a912f006600041fe83ff01f5000604e912d053e02240358033076200040c1807d00aa44bc06682e7014230ac00d811d04e20a3410f8081012d00ce088809d225a004c044806b030601f402a912f0ba20a7c0668083010a1134019811d225e44b414f811100260b9c13e82711df210341bd815902ee1ca2041c4df010604244728465195101f604e80890ba201f2042c0cd1a72047c042882e81130b9c0aa80c3019a022408f912f22d5027631c852680d71b0421b40138176004a026c5cb03b5004e009844b002602740264013817603340628f010a5a00ec009806b023903162b490d281770b9c05d40bf8b06173410f8efa817b287c0878a0d1316091c50940bba26a087c0a640b581ee1bbc06e404980920332059c02113dd0046008894681331c042b8912b1f29000e4c580cd01ae13943288a53009e13d441f87e91ba202641828002814b0354052833101ce0054052818f022228d4152912d1d4613d4502868914563a5c00c40a58166029452040b391ae27f2058c5f12195029606a86d901ce010c4da409f93ee00da04ed0cf0652149a042d12f1021014e0298913021e0b444e1406f829603a200cc019054900ae00c80710de201bc00a802b019a04340698293089e0894068406f802a033401586b905520064198807102f201bc08680f701a6040c81c82230c961e5c3cd86ff010a02cc068402b805601be00c82f280573dfc06e4019805600548968f01060a13d475180cd08e218e4037801901a6068c08840199346063c00a85ef0222006401081750d8a29444d38a830bd6) (ReplayFast.packedGroup 5 0xadc4d881b5065e0a9477c857f0d4e385425b9030802b000c37685ed031e003c034807b034202944d881b7041e00540098a950eb6044200ac6750549004e12a865b0549004600180670011002e001800900ce14cc004818f0d6600042f2800b08b200448268e4b1fee02941e285b10222171c1e68847102a06dc00180130dda003c49b4011801617942998009000203341868de9002a0b9c81781a1014a06dc10780111eda0f1c1928770802b0004004800b1bd240bc05281110027000c2e38533031e0f34376883f13de1a5c52c401180060042005c0030002002c00983050d420c3434080cc8027000c00584110bca14cc004818f0d66000400981010a2e10645428ff7000a044405284df089e193c2e383cd0dda211c42288c3118229f40d0876d0eea1f4c8b281b7041e01340ee831f1db220540b1804100ca0fa41e4871f035a023437b4013800600240c7800100260b9c03481a1014a0a9408883cd012a211c3768ed30eda26c40a880790099004e00185330ab600240c7832f0dda29f44f78671054a04442288a8713621084818400b80121bb4001800b019a0c34295833d0bca14cc2ad8009031e000453e8a5900c20e64009832f05ce01a40d081f7014a023c08840139b5e42a463d400b800600243598001001610d437689ef14fa26c411190b30f2e06fc08840118dda2962005c2e70222179429986ed0006063c52c81a1127606dc2e484ed010e0292004c00905ce000c00485d3084603a4068830f0bd2000406e81bd08e202d43cc8e910eea216410380f30cda012c00580cd009219846f480d2801713d471b80050285002606880010022037400180c108460024115823500da062415b859d025d002600180e90d7e002c088812f056e03dc1d781570e023e6c22780db001215c42bf84ab01a60d24079401180060344060820f036e108c0008111012a08cc0ac806d001604bc3ad80a500d213b449d400b8cf2160c32d8987083a002c354400f807e08ba000c0030846000c008867700020aa4350800f021e284c50f89510bd211c40bc898b0446209432887990f2e3a443ba884b009e02942e880770a6619b400a400f8006000415486a10022003c08680d10026000c07480f30cda14cc06882a90d42000c0de82a908e202d40368797044600561d181108027000c07485e9037a043415486770afe37bc0698e530e0204bc05a85310f321ab43ba85bf040d003e00186ed1516000c33b80128003000c00880150002003c4f7400180221a1c1ea8000802b1a1c00083d51385004634380010032004400a89c305ce244a00ac6870002005400c8011001e0b9c37680c08033)) (q (ReplayFast.packedGroup 4 0x140038a7900021afc1d5823307ae24ec193867920aa13b408884d30051002687e80058006001c0008a79021e287c4a88009143214cc33686a11386001402989130b92005c0de849f119604ac3cc84f509be46345ad40058006001c4a889c3037a287c0048a190cda14cc2f4810f00020014500800b02f2262c24f88cb0f3213d42a791270149002e003847114f100260038a790012174c00d40098006001c53c857f0cea287c08780451ca61744380894c800f00243768003000200240058011002a00742f68019001e068400980070bd629647fb8517083218ac319817f022208a44a44013800617b400781a1060a02a47b784ed13621a0c08880a500262512003c0030846000c00480010016004400e85ed0032003c0d085c9041e06dc0c78ef903263b643b8876903b605c42ce8a951e22001a00cc0030012002c00e8019003d001628b8004803f000c000800900220054005801d0d421bb44f781a10b92007c2f58a5908320a940728521127226c200fc00300120044005801d0d4206840c784231df201140c985d11db202943b881110dfa0f3200ec00300390056001800b0012005400ec6ed1535005600a80030033174c00d8422802b1a0c00a8013036a08a200ac003002a19d421140158006000400480110dda00544f781a1152a) (ReplayFast.packedGroup 3 0x2010c15240018006108c00380170006001c4a88a1f000a03340048a0d006e214437e87950632043c0008fa513860b9c034891302d23dc2004c00102ae000c0038a1f12a2001406683190bd2043c000898b0012270c0de849f0f323a443ba88590dd601c433b800b0ba600345008e6d1bd6029426f8aa2801b142402580768017000c003810f12a2287c4c580091386127c3cc822302f2001432880cd0632000448980c90b92065c0068b5b09be0f146f590f68013000c003898b0002116450f8951000a17a408782e700d2244c05281b70dd60dc40388a170cee196c15340058012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25952 : (runProg 6 (evenMask 217) (s25952,get4 s25952 0) p25952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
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
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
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
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h77 h78 h87 h91 h100 h106 h112 h120
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25952 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3778,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1135,(R (R Z5601 u48 48) u112 112),Z1135,Z1135⟩,⟨Z1965,Z6726,Z1965,Z1965⟩,(R u120 Z2901 120)⟩,⟨⟨(R u4 Z351 4),Z4311,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1387 91),Z5809,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2198,Z7011,Z2198,Z2198⟩,(R u121 Z3039 121)⟩,⟨⟨Z705,(R (R Z5040 u48 48) u112 112),Z705,Z705⟩,⟨(R u78 Z1546 78),Z6126,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2417,(R Z7364 u77 77),Z2417,Z2417⟩,Z3339⟩,⟨⟨Z888,Z5334,Z888,Z888⟩,⟨Z1712,Z6422,Z1712,Z1712⟩,⟨(R u120 (R u100 Z2698 100) 120),Z7724,(R u120 (R u100 Z2698 100) 120),(R u120 (R u100 Z2698 100) 120)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3809,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1235,Z5638,Z1235,Z1235⟩,⟨Z2003,Z6884,Z2003,Z2003⟩,(R u57 Z2928 57)⟩,⟨⟨Z456,Z4467,Z456,Z456⟩,⟨(R u91 Z1424 91),(R (R Z5852 u48 48) u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2237,Z7104,Z2237,Z2237⟩,Z3093⟩,⟨⟨Z721,Z5146,Z721,Z721⟩,⟨(R u91 Z1585 91),Z6206,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2447,Z7453,Z2447,Z2447⟩,Z3386⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5375 u48 48) u106 106) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1790 u36 36),Z6510,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u53 Z2736 53),Z7760,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3874,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1300,(R (R Z5692 u48 48) u112 112),Z1300,Z1300⟩,⟨Z2034,(R Z6923 u77 77),Z2034,Z2034⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z4669 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1498 u77 77),Z5982,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2308,Z7192,Z2308,Z2308⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z749,(R (R (R Z5201 u48 48) u87 87) u112 112),Z749,Z749⟩,⟨Z1617,(R Z6273 u77 77),Z1617,Z1617⟩,⟨Z2560,Z7527,Z2560,Z2560⟩,Z3462⟩,⟨⟨(R u117 Z1058 117),Z5513,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 (R u68 Z1863 68) 100),Z6558,(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R u53 Z2758 53),Z7800,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3684⟩⟩,⟨⟨⟨Z301,Z4127,Z301,Z301⟩,⟨Z1336,Z5752,Z1336,Z1336⟩,⟨(R u121 Z2128 121),Z6976,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z622 u14 14),Z4951,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1530,Z6050,Z1530,Z1530⟩,⟨Z2353,Z7280,Z2353,Z2353⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R Z5266 u87 87),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨Z1644,Z6340,Z1644,Z1644⟩,⟨Z2623,Z7640,Z2623,Z2623⟩,Z3501⟩,⟨⟨Z1102,(R (R Z5552 u48 48) u112 112),Z1102,Z1102⟩,⟨(R u117 Z1914 117),Z6622,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2817 53),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1153,(R (R (R Z5610 u48 48) u106 106) u112 112),Z1153,Z1153⟩,⟨Z1973,Z6785,Z1973,Z1973⟩,(R u120 Z2908 120)⟩,⟨⟨(R u1 Z389 1),(R (R Z4393 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1391 91),(R (R Z5821 u48 48) u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2210,Z7027,Z2210,Z2210⟩,(R u64 Z3057 64)⟩,⟨⟨Z709,(R Z5072 u87 87),Z709,Z709⟩,⟨Z1556,Z6138,Z1556,Z1556⟩,⟨Z2421,(R Z7389 u77 77),Z2421,Z2421⟩,Z3353⟩,⟨⟨(R (R Z911 u66 66) u84 84),Z5344,(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R Z1734 u36 36),Z6442,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u120 (R u100 Z2709 100) 120),Z7736,(R u120 (R u100 Z2709 100) 120),(R u120 (R u100 Z2709 100) 120)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3835,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u57 Z1254 57),Z5652,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2012,Z6896,Z2012,Z2012⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R (R Z490 u66 66) u76 76) u106 106),Z4509,(R (R (R Z490 u66 66) u76 76) u106 106),(R (R (R Z490 u66 66) u76 76) u106 106)⟩,⟨Z1447,Z5862,Z1447,Z1447⟩,⟨Z2241,Z7149,Z2241,Z2241⟩,(R Z3100 u128 128)⟩,⟨⟨Z725,(R (R Z5158 u48 48) u112 112),Z725,Z725⟩,⟨(R u91 Z1592 91),Z6222,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2451 u112 112),Z7464,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3418⟩,⟨⟨(R u4 Z982 4),(R (R Z5397 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1802,Z6533,Z1802,Z1802⟩,⟨(R u117 Z2740 117),Z7770,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3878,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1310,Z5706,Z1310,Z1310⟩,⟨(R u120 Z2059 120),(R Z6929 u77 77),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z561 4),Z4905,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1502,Z5994,Z1502,Z1502⟩,⟨Z2319,Z7198,Z2319,Z2319⟩,(R u64 Z3174 64)⟩,⟨⟨(R Z754 u77 77),(R Z5233 u87 87),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u64 Z1621 64),Z6294,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2582,Z7536,Z2582,Z2582⟩,Z3470⟩,⟨⟨(R Z1070 u87 87),Z5520,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u53 Z1877 53),Z6578,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2762 53),Z7834,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3691⟩⟩,⟨⟨⟨(R (R (R Z328 u67 67) u72 72) u87 87),(R (R Z4161 u48 48) u112 112),(R (R (R Z328 u67 67) u72 72) u87 87),(R (R (R Z328 u67 67) u72 72) u87 87)⟩,⟨Z1340,(R (R (R Z5769 u48 48) u106 106) u112 112),Z1340,Z1340⟩,⟨Z2151,Z6985,Z2151,Z2151⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z691 78),Z4990,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u78 Z1534 78),Z6069,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z7298 u77 77),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,Z3263⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5285 u48 48) u87 87) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1654 u128 128),Z6358,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2658,Z7670,Z2658,Z2658⟩,Z3528⟩,⟨⟨Z1114,(R (R Z5567 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1931,Z6654,Z1931,Z1931⟩,(R u53 Z2821 53),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3797,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1187,Z5624,Z1187,Z1187⟩,⟨Z1977,Z6839,Z1977,Z1977⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z415 65),Z4423,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1406,(R (R Z5840 u48 48) u112 112),Z1406,Z1406⟩,⟨Z2219,Z7038,Z2219,Z2219⟩,(R u64 Z3070 64)⟩,⟨⟨Z713,Z5114,Z713,Z713⟩,⟨Z1563,Z6162,Z1563,Z1563⟩,⟨Z2439,Z7402,Z2439,Z2439⟩,Z3372⟩,⟨⟨(R (R Z916 u66 66) u84 84),Z5351,(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R u100 Z1750 100),Z6462,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u53 Z2724 53),Z7743,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3587⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3841,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1271 121),(R Z5671 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2022,Z6907,Z2022,Z2022⟩,(R u121 Z2936 121)⟩,⟨⟨Z515,(R (R (R Z4563 u48 48) u106 106) u112 112),Z515,Z515⟩,⟨Z1470,Z5914,Z1470,Z1470⟩,⟨(R (R Z2264 u36 36) u48 48),Z7170,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,(R Z3104 u128 128)⟩,⟨⟨Z731,(R (R Z5173 u48 48) u112 112),Z731,Z731⟩,⟨Z1606,(R Z6238 u77 77),Z1606,Z1606⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7476,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3425⟩,⟨⟨(R u4 Z989 4),(R (R Z5402 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u100 (R u68 Z1848 68) 100),Z6541,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u117 Z2744 117),Z7783,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3644⟩⟩,⟨⟨⟨Z228,Z3882,Z228,Z228⟩,⟨Z1316,(R (R Z5725 u48 48) u112 112),Z1316,Z1316⟩,⟨(R u57 Z2086 57),Z6939,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2953 57)⟩,⟨⟨Z612,Z4919,Z612,Z612⟩,⟨Z1509,Z6009,Z1509,Z1509⟩,⟨Z2323,Z7235,Z2323,Z2323⟩,(R Z3206 u128 128)⟩,⟨⟨Z766,(R (R (R Z5240 u48 48) u87 87) u112 112),Z766,Z766⟩,⟨(R u64 Z1625 64),Z6309,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2607,Z7564,Z2607,Z2607⟩,Z3477⟩,⟨⟨Z1087,(R Z5532 u106 106),Z1087,Z1087⟩,⟨(R u53 Z1891 53),Z6592,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u120 (R u117 Z2782 117) 120),Z3707⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u87 87),(R (R (R Z4227 u48 48) u87 87) u112 112),(R (R Z333 u67 67) u87 87),(R (R Z333 u67 67) u87 87)⟩,⟨(R u91 Z1373 91),(R Z5776 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2159,Z6992,Z2159,Z2159⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z695 78),Z5011,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1538 78),Z6081,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u78 Z2394 78),(R Z7304 u77 77),(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R u64 Z3277 64)⟩,⟨⟨Z864,(R (R (R Z5296 u48 48) u87 87) u112 112),Z864,Z864⟩,⟨(R Z1658 u128 128),Z6374,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2666,Z7697,Z2666,Z2666⟩,Z3538⟩,⟨⟨Z1122,Z5572,Z1122,Z1122⟩,⟨Z1939,Z6673,Z1939,Z1939⟩,(R u120 (R u117 Z2835 117) 120),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3803,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1207 u56 56),(R (R Z5633 u48 48) u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z1986,Z6853,Z1986,Z1986⟩,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4441 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1418 u27 27),(R (R Z5845 u48 48) u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2228,Z7077,Z2228,Z2228⟩,Z3086⟩,⟨⟨Z717,(R (R Z5131 u48 48) u112 112),Z717,Z717⟩,⟨Z1573,Z6182,Z1573,Z1573⟩,⟨Z2443,Z7431,Z2443,Z2443⟩,Z3380⟩,⟨⟨(R Z941 u27 27),(R (R Z5366 u48 48) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1782,Z6482,Z1782,Z1782⟩,⟨(R u53 Z2729 53),Z7751,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3594⟩⟩,⟨⟨⟨Z175,Z3861,Z175,Z175⟩,⟨(R u121 Z1279 121),(R (R Z5687 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2027,Z6913,Z2027,Z2027⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z535 91),(R (R Z4661 u48 48) u112 112),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1475,(R Z5966 u77 77),Z1475,Z1475⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z7180 u77 77),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z739,Z5182,Z739,Z739⟩,⟨(R u64 Z1613 64),(R Z6258 u77 77),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7483,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3441⟩,⟨⟨(R u53 Z1030 53),Z5416,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u100 (R u68 Z1857 68) 100),Z6549,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R u117 Z2750 117),Z7789,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3886,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1328,(R (R Z5737 u48 48) u112 112),Z1328,Z1328⟩,⟨(R u121 Z2121 121),Z6943,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2973 121)⟩,⟨⟨Z618,Z4938,Z618,Z618⟩,⟨Z1518,Z6022,Z1518,Z1518⟩,⟨(R Z2345 u77 77),Z7257,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3211⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R (R Z5251 u48 48) u87 87) u112 112),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1637,Z6326,Z1637,Z1637⟩,⟨Z2611,Z7602,Z2611,Z2611⟩,Z3493⟩,⟨⟨Z1097,Z5541,Z1097,Z1097⟩,⟨(R u117 Z1907 117),Z6609,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2786 117),Z3716⟩⟩,⟨⟨⟨(R u4 Z341 4),Z4263,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1379 91),(R (R Z5799 u48 48) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2189,Z7004,Z2189,Z2189⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u78 (R Z699 u77 77) 78),(R (R Z5029 u48 48) u112 112),(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨(R u78 Z1542 78),Z6094,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2413,(R Z7350 u77 77),Z2413,Z2413⟩,Z3323⟩,⟨⟨Z879,(R Z5302 u87 87),Z879,Z879⟩,⟨(R u65 Z1694 65),Z6394,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2691 u36 36) u56 56),Z7709,(R (R Z2691 u36 36) u56 56),(R (R Z2691 u36 36) u56 56)⟩,Z3543⟩,⟨⟨Z1126,Z5586,Z1126,Z1126⟩,⟨Z1949,Z6690,Z1949,Z1949⟩,(R u120 Z2891 120),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3780,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1137,Z5603,Z1137,Z1137⟩,⟨Z1968,Z6761,Z1968,Z1968⟩,(R u120 Z2904 120)⟩,⟨⟨(R u4 Z352 4),Z4371,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1388 91),(R (R Z5817 u48 48) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2199,Z7013,Z2199,Z2199⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z706,(R (R Z5041 u48 48) u112 112),Z706,Z706⟩,⟨Z1548,Z6129,Z1548,Z1548⟩,⟨Z2418,(R Z7366 u77 77),Z2418,Z2418⟩,Z3341⟩,⟨⟨Z895,Z5339,Z895,Z895⟩,⟨Z1718,Z6426,Z1718,Z1718⟩,⟨(R u120 Z2703 120),Z7730,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3823,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1242 57),Z5641,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2005,(R Z6885 u77 77),Z2005,Z2005⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z461 u14 14),(R (R Z4485 u48 48) u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1427 91),Z5854,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2238,Z7125,Z2238,Z2238⟩,Z3094⟩,⟨⟨Z722,Z5147,Z722,Z722⟩,⟨(R u91 Z1586 91),Z6210,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2448 u112 112),Z7458,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3388⟩,⟨⟨(R u4 Z976 4),(R Z5376 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u100 Z1796 100),Z6514,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u117 Z2737 117),Z7761,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3621⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3875,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1302,Z5696,Z1302,Z1302⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z6924 u77 77),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,Z2946⟩,⟨⟨(R u4 Z555 4),(R (R Z4671 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1499 u77 77),Z5986,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2310,Z7193,Z2310,Z2310⟩,Z3158⟩,⟨⟨Z751,(R Z5207 u87 87),Z751,Z751⟩,⟨Z1618,(R Z6278 u77 77),Z1618,Z1618⟩,⟨Z2573,Z7528,Z2573,Z2573⟩,Z3465⟩,⟨⟨(R u117 Z1059 117),(R (R Z5514 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z6561,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R u53 Z2759 53),Z7805,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3686⟩⟩,⟨⟨⟨Z302,Z4135,Z302,Z302⟩,⟨Z1337,(R (R (R Z5754 u48 48) u106 106) u112 112),Z1337,Z1337⟩,⟨(R Z2131 u106 106),Z6977,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z623 u14 14),(R (R Z4972 u48 48) u112 112),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1531,Z6054,Z1531,Z1531⟩,⟨Z2354,Z7287,Z2354,Z2354⟩,(R Z3259 u128 128)⟩,⟨⟨(R u1 Z814 1),(R Z5267 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1646,Z6342,Z1646,Z1646⟩,⟨Z2634,Z7657,Z2634,Z2634⟩,Z3505⟩,⟨⟨Z1104,(R (R Z5559 u48 48) u112 112),Z1104,Z1104⟩,⟨(R u117 Z1917 117),Z6638,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2818 53),Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1155,(R Z5616 u106 106),Z1155,Z1155⟩,⟨Z1974,Z6790,Z1974,Z1974⟩,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z4395 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1392 91),(R (R Z5822 u48 48) u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2212,Z7028,Z2212,Z2212⟩,Z3060⟩,⟨⟨Z710,(R (R Z5081 u48 48) u112 112),Z710,Z710⟩,⟨Z1557,Z6146,Z1557,Z1557⟩,⟨(R Z2423 u48 48),(R Z7392 u77 77),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3355⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z5345 u48 48) u112 112),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R Z1735 u36 36),Z6450,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u53 Z2721 53),Z7737,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5656 u48 48) u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2014,Z6898,Z2014,Z2014⟩,(R u121 Z2933 121)⟩,⟨⟨Z493,Z4511,Z493,Z493⟩,⟨Z1450,Z5867,Z1450,Z1450⟩,⟨Z2242,Z7155,Z2242,Z2242⟩,(R Z3101 u128 128)⟩,⟨⟨Z728,(R (R Z5165 u48 48) u112 112),Z728,Z728⟩,⟨Z1595,Z6224,Z1595,Z1595⟩,⟨(R Z2452 u112 112),Z7465,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3420⟩,⟨⟨(R u4 Z984 4),(R (R Z5398 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1803,Z6534,Z1803,Z1803⟩,⟨(R u117 Z2741 117),Z7772,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3879,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1311,Z5707,Z1311,Z1311⟩,⟨(R u120 (R u100 Z2062 100) 120),Z6936,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z563 4),Z4907,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1504,Z5998,Z1504,Z1504⟩,⟨Z2320,Z7199,Z2320,Z2320⟩,Z3183⟩,⟨⟨(R Z755 u77 77),(R Z5234 u87 87),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨(R u64 Z1622 64),Z6298,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2585,Z7543,Z2585,Z2585⟩,Z3471⟩,⟨⟨Z1076,(R (R Z5525 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u53 Z1879 53),Z6581,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),Z7837,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3692⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u72 72),(R Z4203 u87 87),(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨(R u91 Z1368 91),(R (R (R Z5771 u48 48) u106 106) u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2154,Z6986,Z2154,Z2154⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z692 78),(R (R Z4995 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1535,Z6070,Z1535,Z1535⟩,⟨Z2382,(R Z7299 u77 77),Z2382,Z2382⟩,(R u64 Z3265 64)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5292 u48 48) u87 87) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1655 u128 128),Z6361,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2660,Z7675,Z2660,Z2660⟩,Z3530⟩,⟨⟨Z1116,(R (R Z5569 u48 48) u112 112),Z1116,Z1116⟩,⟨Z1933,Z6658,Z1933,Z1933⟩,(R u53 Z2822 53),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1193,(R (R Z5625 u48 48) u112 112),Z1193,Z1193⟩,⟨Z1982,Z6845,Z1982,Z1982⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z421 65),Z4427,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1407,(R (R Z5841 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2220,(R Z7053 u77 77),Z2220,Z2220⟩,(R u64 Z3071 64)⟩,⟨⟨Z714,(R (R Z5120 u48 48) u112 112),Z714,Z714⟩,⟨Z1567,(R Z6170 u77 77),Z1567,Z1567⟩,⟨Z2440,Z7403,Z2440,Z2440⟩,Z3373⟩,⟨⟨Z917,(R (R Z5356 u48 48) u112 112),Z917,Z917⟩,⟨(R (R Z1763 u66 66) u106 106),Z6466,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R u53 Z2725 53),Z7744,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3854,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5673 u48 48) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2024,Z6908,Z2024,Z2024⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z517 u27 27),(R (R Z4593 u48 48) u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1471,Z5954,Z1471,Z1471⟩,⟨(R (R Z2267 u36 36) u48 48),(R Z7173 u77 77),(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z736,(R (R Z5175 u48 48) u112 112),Z736,Z736⟩,⟨Z1609,(R Z6242 u77 77),Z1609,Z1609⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7479,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3427⟩,⟨⟨(R u4 Z990 4),Z5406,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u100 (R u68 Z1851 68) 100),Z6542,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R u117 Z2745 117),Z7784,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3645⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3883,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1317,(R (R Z5732 u48 48) u112 112),Z1317,Z1317⟩,⟨(R u57 Z2089 57),Z6940,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2954 57)⟩,⟨⟨Z613,(R Z4925 u87 87),Z613,Z613⟩,⟨Z1511,Z6010,Z1511,Z1511⟩,⟨Z2332,Z7238,Z2332,Z2332⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z779 u14 14),(R Z5242 u87 87),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u64 Z1626 64),Z6310,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2608,Z7575,Z2608,Z2608⟩,Z3481⟩,⟨⟨Z1088,(R (R Z5535 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u117 Z1900 117),Z6594,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 (R u117 Z2783 117) 120),Z3710⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z4235 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1374 91),(R Z5788 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2160,Z6996,Z2160,Z2160⟩,(R u121 Z3026 121)⟩,⟨⟨(R u78 Z696 78),(R Z5013 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1539,Z6082,Z1539,Z1539⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7317 u77 77),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3317⟩,⟨⟨Z869,(R (R (R Z5297 u48 48) u87 87) u112 112),Z869,Z869⟩,⟨(R u1 Z1663 1),Z6378,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z7700,Z2668,Z2668⟩,Z3539⟩,⟨⟨Z1123,Z5575,Z1123,Z1123⟩,⟨Z1942,Z6674,Z1942,Z1942⟩,(R u117 Z2843 117),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3805,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1208 u56 56),(R (R Z5635 u48 48) u112 112),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z1995,Z6860,Z1995,Z1995⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z436 u77 77),(R (R Z4443 u48 48) u112 112),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R Z1419 u27 27),(R (R Z5846 u48 48) u112 112),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2230,Z7078,Z2230,Z2230⟩,Z3087⟩,⟨⟨Z718,Z5137,Z718,Z718⟩,⟨(R u91 Z1580 91),Z6186,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2444,Z7434,Z2444,Z2444⟩,Z3382⟩,⟨⟨(R Z942 u27 27),Z5367,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1787 u36 36),Z6493,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u53 Z2731 53),Z7755,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3866,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),(R (R Z5688 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2028,Z6914,Z2028,Z2028⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z538 91),(R (R Z4663 u48 48) u112 112),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1495,Z5970,Z1495,Z1495⟩,⟨Z2295,(R Z7183 u77 77),Z2295,Z2295⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z740,Z5186,Z740,Z740⟩,⟨Z1614,(R Z6262 u77 77),Z1614,Z1614⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7486,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3443⟩,⟨⟨(R u53 Z1032 53),Z5417,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z6550,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R u117 Z2751 117),Z7791,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u78 Z274 78),(R Z4055 u87 87),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1330,Z5741,Z1330,Z1330⟩,⟨(R u121 Z2123 121),Z6953,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2974 121)⟩,⟨⟨Z619,(R (R Z4945 u48 48) u112 112),Z619,Z619⟩,⟨Z1527,(R Z6038 u77 77),Z1527,Z1527⟩,⟨(R Z2346 u77 77),Z7262,(R Z2346 u77 77),(R Z2346 u77 77)⟩,(R u64 Z3221 64)⟩,⟨⟨(R Z783 u48 48),(R Z5256 u87 87),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1638,Z6329,Z1638,Z1638⟩,⟨Z2613,Z7609,Z2613,Z2613⟩,Z3495⟩,⟨⟨Z1098,(R Z5542 u106 106),Z1098,Z1098⟩,⟨(R u117 Z1909 117),Z6610,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2787 117),Z3719⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z4285 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1381 91),(R (R Z5800 u48 48) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2194,Z7006,Z2194,Z2194⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 (R Z700 u77 77) 78),(R (R Z5036 u48 48) u112 112),(R u78 (R Z700 u77 77) 78),(R u78 (R Z700 u77 77) 78)⟩,⟨(R u78 Z1543 78),Z6110,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2414,(R Z7358 u77 77),Z2414,Z2414⟩,Z3327⟩,⟨⟨Z882,(R Z5312 u87 87),Z882,Z882⟩,⟨(R u65 Z1698 65),Z6409,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2693 120),Z7712,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3546⟩,⟨⟨Z1127,Z5587,Z1127,Z1127⟩,⟨Z1950,Z6694,Z1950,Z1950⟩,(R u120 Z2895 120),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3782,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1146,Z5605,Z1146,Z1146⟩,⟨Z1971,(R Z6770 u77 77),Z1971,Z1971⟩,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u4 Z353 4),Z4387,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1389 91),(R (R Z5818 u48 48) u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2206,Z7017,Z2206,Z2206⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z707,Z5042,Z707,Z707⟩,⟨Z1553,Z6130,Z1553,Z1553⟩,⟨Z2419,(R Z7367 u77 77),Z2419,Z2419⟩,Z3351⟩,⟨⟨Z899,Z5340,Z899,Z899⟩,⟨Z1720,Z6438,Z1720,Z1720⟩,⟨(R u120 (R u100 Z2704 100) 120),Z7733,(R u120 (R u100 Z2704 100) 120),(R u120 (R u100 Z2704 100) 120)⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3830,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1244 57),Z5642,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2008,Z6886,Z2008,Z2008⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z462 u14 14),(R (R Z4487 u48 48) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1433,Z5856,Z1433,Z1433⟩,⟨Z2239,Z7134,Z2239,Z2239⟩,Z3098⟩,⟨⟨Z723,(R Z5148 u106 106),Z723,Z723⟩,⟨Z1589,Z6214,Z1589,Z1589⟩,⟨(R Z2449 u112 112),Z7459,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3413⟩,⟨⟨(R u4 Z978 4),(R (R Z5383 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u100 Z1797 100),Z6524,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u117 Z2738 117),Z7763,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3629⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3876,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1305,Z5697,Z1305,Z1305⟩,⟨(R (R (R Z2055 u36 36) u48 48) u56 56),(R Z6927 u77 77),(R (R (R Z2055 u36 36) u48 48) u56 56),(R (R (R Z2055 u36 36) u48 48) u56 56)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z557 4),Z4707,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1500,Z5989,Z1500,Z1500⟩,⟨Z2316,Z7194,Z2316,Z2316⟩,(R u64 Z3172 64)⟩,⟨⟨(R Z752 u77 77),(R Z5223 u87 87),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨(R u64 Z1619 64),(R Z6282 u77 77),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2576,Z7529,Z2576,Z2576⟩,Z3467⟩,⟨⟨(R u117 Z1067 117),Z5515,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z6562,Z1871,Z1871⟩,⟨(R u53 Z2760 53),Z7812,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3689⟩⟩,⟨⟨⟨Z303,Z4139,Z303,Z303⟩,⟨Z1338,(R (R (R Z5761 u48 48) u106 106) u112 112),Z1338,Z1338⟩,⟨Z2147,Z6979,Z2147,Z2147⟩,Z2999⟩,⟨⟨(R u78 Z689 78),Z4977,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1532 78),Z6061,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2356,Z7290,Z2356,Z2356⟩,(R Z3260 u128 128)⟩,⟨⟨Z833,(R (R Z5268 u87 87) u106 106),Z833,Z833⟩,⟨Z1649,Z6350,Z1649,Z1649⟩,⟨Z2639,Z7663,Z2639,Z2639⟩,Z3506⟩,⟨⟨Z1105,Z5564,Z1105,Z1105⟩,⟨Z1924,Z6642,Z1924,Z1924⟩,(R u53 Z2819 53),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,(R (R Z5618 u48 48) u112 112),Z1182,Z1182⟩,⟨Z1975,Z6796,Z1975,Z1975⟩,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u1 Z395 1),Z4415,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1393 91),Z5823,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2214,Z7031,Z2214,Z2214⟩,Z3061⟩,⟨⟨Z711,Z5087,Z711,Z711⟩,⟨Z1561,Z6150,Z1561,Z1561⟩,⟨(R Z2426 u48 48),Z7400,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3357⟩,⟨⟨(R (R Z914 u66 66) u84 84),Z5346,(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R Z1736 u36 36),Z6453,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u53 Z2722 53),Z7738,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3839,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u121 Z1268 121),Z5662,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2016,(R Z6901 u77 77),Z2016,Z2016⟩,(R u121 Z2934 121)⟩,⟨⟨Z506,Z4549,Z506,Z506⟩,⟨Z1461,Z5868,Z1461,Z1461⟩,⟨Z2245,Z7160,Z2245,Z2245⟩,Z3102⟩,⟨⟨Z729,Z5171,Z729,Z729⟩,⟨(R u91 Z1598 91),Z6226,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2453,Z7468,Z2453,Z2453⟩,Z3422⟩,⟨⟨(R u4 Z986 4),(R (R Z5400 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,Z6537,Z1808,Z1808⟩,⟨(R u117 Z2742 117),Z7773,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3880,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1312,(R (R (R Z5710 u48 48) u106 106) u112 112),Z1312,Z1312⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6937,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z564 4),Z4913,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1505,Z6002,Z1505,Z1505⟩,⟨Z2321,Z7212,Z2321,Z2321⟩,Z3203⟩,⟨⟨(R Z757 u77 77),(R Z5236 u87 87),(R Z757 u77 77),(R Z757 u77 77)⟩,⟨Z1623,Z6302,Z1623,Z1623⟩,⟨Z2600,Z7549,Z2600,Z2600⟩,Z3472⟩,⟨⟨Z1081,Z5530,Z1081,Z1081⟩,⟨(R u53 Z1883 53),Z6582,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7846,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3694⟩⟩,⟨⟨⟨(R (R (R Z330 u67 67) u72 72) u87 87),(R Z4219 u87 87),(R (R (R Z330 u67 67) u72 72) u87 87),(R (R (R Z330 u67 67) u72 72) u87 87)⟩,⟨(R u91 Z1370 91),(R (R (R Z5772 u48 48) u106 106) u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2157,Z6987,Z2157,Z2157⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z693 78),Z5001,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u78 Z1536 78),Z6074,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u78 Z2383 78),(R Z7302 u77 77),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5293 u48 48) u87 87) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1656 u128 128),Z6362,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2661,Z7692,Z2661,Z2661⟩,Z3531⟩,⟨⟨Z1117,(R (R Z5570 u48 48) u112 112),Z1117,Z1117⟩,⟨Z1935,Z6662,Z1935,Z1935⟩,(R u120 (R u117 Z2833 117) 120),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1196,Z5631,Z1196,Z1196⟩,⟨Z1984,Z6848,Z1984,Z1984⟩,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z422 65),Z4435,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1410,(R (R Z5842 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2222,(R Z7065 u77 77),Z2222,Z2222⟩,Z3072⟩,⟨⟨Z715,Z5125,Z715,Z715⟩,⟨Z1568,Z6174,Z1568,Z1568⟩,⟨Z2441,Z7418,Z2441,Z2441⟩,Z3375⟩,⟨⟨(R Z938 u27 27),Z5361,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1765,Z6470,Z1765,Z1765⟩,⟨(R u53 Z2726 53),Z7745,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3859,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5680 u48 48) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2025,Z6909,Z2025,Z2025⟩,(R u121 Z2938 121)⟩,⟨⟨(R u91 Z531 91),Z4619,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1472,Z5958,Z1472,Z1472⟩,⟨(R (R Z2268 u36 36) u48 48),(R Z7178 u77 77),(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z737,(R (R Z5176 u48 48) u112 112),Z737,Z737⟩,⟨Z1611,(R Z6246 u77 77),Z1611,Z1611⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7480,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3428⟩,⟨⟨Z1023,Z5407,Z1023,Z1023⟩,⟨(R u100 (R u68 Z1853 68) 100),Z6545,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R u117 Z2747 117),Z7785,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3647⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3884,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1325,(R (R Z5735 u48 48) u112 112),Z1325,Z1325⟩,⟨(R u57 Z2095 57),Z6941,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2955 57)⟩,⟨⟨Z614,(R (R (R Z4930 u48 48) u87 87) u112 112),Z614,Z614⟩,⟨Z1513,Z6014,Z1513,Z1513⟩,⟨Z2342,Z7253,Z2342,Z2342⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5244 u87 87),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1634,Z6314,Z1634,Z1634⟩,⟨Z2609,Z7585,Z2609,Z2609⟩,Z3488⟩,⟨⟨Z1090,Z5536,Z1090,Z1090⟩,⟨(R u117 Z1903 117),Z6602,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2784 117),Z3712⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z4251 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1375 91),(R (R Z5789 u48 48) u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2161,Z6997,Z2161,Z2161⟩,(R u121 Z3027 121)⟩,⟨⟨(R u78 Z697 78),(R (R (R Z5014 u48 48) u106 106) u112 112),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u78 Z1540 78),Z6085,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2401,(R Z7329 u77 77),Z2401,Z2401⟩,Z3319⟩,⟨⟨Z873,(R Z5298 u87 87),Z873,Z873⟩,⟨Z1680,Z6386,Z1680,Z1680⟩,⟨Z2681,Z7702,Z2681,Z2681⟩,Z3540⟩,⟨⟨Z1124,Z5576,Z1124,Z1124⟩,⟨Z1945,Z6677,Z1945,Z1945⟩,(R u117 Z2844 117),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u120 Z1223 120),(R (R Z5636 u48 48) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2001,Z6871,Z2001,Z2001⟩,(R u57 Z2926 57)⟩,⟨⟨Z440,Z4447,Z440,Z440⟩,⟨Z1420,(R (R Z5850 u48 48) u112 112),Z1420,Z1420⟩,⟨Z2233,Z7079,Z2233,Z2233⟩,Z3088⟩,⟨⟨Z719,(R Z5138 u106 106),Z719,Z719⟩,⟨Z1582,Z6193,Z1582,Z1582⟩,⟨Z2445,Z7441,Z2445,Z2445⟩,Z3384⟩,⟨⟨(R u91 Z958 91),Z5371,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1788 u36 36),Z6494,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u53 Z2732 53),Z7756,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3868,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1288,(R (R Z5690 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2029,(R Z6917 u77 77),Z2029,Z2029⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4665 u48 48) u112 112),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R Z1496 u77 77),Z5974,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2299,(R Z7184 u77 77),Z2299,Z2299⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z741,Z5191,Z741,Z741⟩,⟨(R u64 Z1615 64),(R Z6266 u77 77),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7522,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3445⟩,⟨⟨(R u53 Z1038 53),(R Z5511 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z6553,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u117 Z2752 117),Z7794,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z4067,(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨Z1331,Z5742,Z1331,Z1331⟩,⟨(R u121 Z2125 121),Z6954,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z620 u14 14),Z4946,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1528,Z6042,Z1528,Z1528⟩,⟨(R Z2347 u77 77),Z7269,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3231⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z5257 u87 87),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1640,Z6330,Z1640,Z1640⟩,⟨Z2621,Z7615,Z2621,Z2621⟩,Z3498⟩,⟨⟨Z1100,(R (R (R Z5544 u48 48) u106 106) u112 112),Z1100,Z1100⟩,⟨(R u117 Z1911 117),Z6614,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2788 117),Z3721⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z4287 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1384 91),(R (R Z5801 u48 48) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2195,Z7009,Z2195,Z2195⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 (R Z701 u77 77) 78),(R (R Z5037 u48 48) u112 112),(R u78 (R Z701 u77 77) 78),(R u78 (R Z701 u77 77) 78)⟩,⟨Z1544,Z6114,Z1544,Z1544⟩,⟨Z2415,(R Z7359 u77 77),Z2415,Z2415⟩,Z3331⟩,⟨⟨Z885,Z5327,Z885,Z885⟩,⟨(R u65 Z1700 65),Z6410,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2694,Z7715,Z2694,Z2694⟩,Z3550⟩,⟨⟨Z1128,(R (R Z5591 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1961,Z6702,Z1961,Z1961⟩,(R u120 Z2897 120),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3783,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1151,Z5607,Z1151,Z1151⟩,⟨Z1972,(R Z6776 u77 77),Z1972,Z1972⟩,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z387,Z4391,Z387,Z387⟩,⟨(R u91 Z1390 91),(R (R Z5820 u48 48) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2207,Z7019,Z2207,Z2207⟩,Z3052⟩,⟨⟨Z708,(R (R (R Z5066 u48 48) u87 87) u112 112),Z708,Z708⟩,⟨Z1555,Z6134,Z1555,Z1555⟩,⟨Z2420,(R Z7380 u77 77),Z2420,Z2420⟩,Z3352⟩,⟨⟨Z908,(R Z5342 u106 106),Z908,Z908⟩,⟨Z1729,Z6440,Z1729,Z1729⟩,⟨(R u100 Z2706 100),Z7735,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3833,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1253 57),Z5646,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2010,Z6895,Z2010,Z2010⟩,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z472 78),Z4491,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5861,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2240,Z7142,Z2240,Z2240⟩,(R Z3099 u128 128)⟩,⟨⟨Z724,(R (R (R Z5150 u48 48) u106 106) u112 112),Z724,Z724⟩,⟨(R u91 Z1591 91),Z6218,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2450 u112 112),Z7463,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3417⟩,⟨⟨(R u4 Z980 4),(R (R Z5390 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u100 Z1799 100),Z6526,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u117 Z2739 117),Z7766,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3877,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1309,Z5701,Z1309,Z1309⟩,⟨(R (R (R Z2056 u36 36) u48 48) u56 56),(R Z6928 u77 77),(R (R (R Z2056 u36 36) u48 48) u56 56),(R (R (R Z2056 u36 36) u48 48) u56 56)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z560 4),Z4731,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1501,Z5990,Z1501,Z1501⟩,⟨Z2318,Z7197,Z2318,Z2318⟩,(R u64 Z3173 64)⟩,⟨⟨(R Z753 u77 77),(R (R (R Z5228 u48 48) u87 87) u112 112),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨Z1620,(R Z6286 u77 77),Z1620,Z1620⟩,⟨Z2581,Z7533,Z2581,Z2581⟩,Z3469⟩,⟨⟨(R u117 Z1069 117),Z5519,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),Z6570,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),Z7824,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3690⟩⟩,⟨⟨⟨Z322,Z4143,Z322,Z322⟩,⟨Z1339,(R (R (R Z5768 u48 48) u106 106) u112 112),Z1339,Z1339⟩,⟨Z2149,Z6982,Z2149,Z2149⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z690 78),(R (R Z4984 u48 48) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1533,Z6062,Z1533,Z1533⟩,⟨Z2365,(R Z7297 u77 77),Z2365,Z2365⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5270 u48 48) u87 87) u106 106) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1653,Z6354,Z1653,Z1653⟩,⟨Z2649,Z7667,Z2649,Z2649⟩,Z3527⟩,⟨⟨Z1113,(R (R Z5566 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1929,Z6646,Z1929,Z1929⟩,(R u53 Z2820 53),Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1184,Z5623,Z1184,Z1184⟩,⟨Z1976,Z6815,Z1976,Z1976⟩,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4419,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,(R (R Z5838 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2215,(R Z7037 u77 77),Z2215,Z2215⟩,(R u64 Z3069 64)⟩,⟨⟨Z712,(R (R Z5108 u48 48) u112 112),Z712,Z712⟩,⟨Z1562,Z6154,Z1562,Z1562⟩,⟨Z2438,Z7401,Z2438,Z2438⟩,Z3359⟩,⟨⟨(R Z915 u66 66),Z5350,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1744,Z6454,Z1744,Z1744⟩,⟨(R u53 Z2723 53),Z7739,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3840,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5665 u48 48) u106 106) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2021,Z6902,Z2021,Z2021⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z514 u27 27),Z4551,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1469,Z5872,Z1469,Z1469⟩,⟨Z2258,Z7164,Z2258,Z2258⟩,(R Z3103 u128 128)⟩,⟨⟨Z730,(R (R Z5172 u48 48) u112 112),Z730,Z730⟩,⟨(R Z1603 u87 87),(R Z6234 u77 77),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2507,Z7471,Z2507,Z2507⟩,Z3424⟩,⟨⟨(R u4 Z987 4),(R (R Z5401 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1817 u67 67),Z6538,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u117 Z2743 117),Z7779,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3642⟩⟩,⟨⟨⟨(R Z225 u77 77),Z3881,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1313,(R (R Z5718 u48 48) u112 112),Z1313,Z1313⟩,⟨Z2083,Z6938,Z2083,Z2083⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z566 4),(R (R Z4914 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1507,Z6006,Z1507,Z1507⟩,⟨Z2322,Z7224,Z2322,Z2322⟩,(R Z3205 u128 128)⟩,⟨⟨Z758,(R Z5238 u87 87),Z758,Z758⟩,⟨(R u64 Z1624 64),Z6306,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2601,Z7558,Z2601,Z2601⟩,Z3475⟩,⟨⟨Z1082,Z5531,Z1082,Z1082⟩,⟨(R u53 Z1885 53),Z6590,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u120 (R u117 Z2781 117) 120),Z3696⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u72 72) u87 87),(R Z4223 u87 87),(R (R (R Z332 u67 67) u72 72) u87 87),(R (R (R Z332 u67 67) u72 72) u87 87)⟩,⟨(R u91 Z1372 91),(R (R (R Z5773 u48 48) u106 106) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2158,Z6989,Z2158,Z2158⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z694 78),(R (R Z5005 u48 48) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1537,Z6078,Z1537,Z1537⟩,⟨(R u78 Z2384 78),(R Z7303 u77 77),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u64 Z3271 64)⟩,⟨⟨Z859,(R (R (R Z5295 u48 48) u87 87) u112 112),Z859,Z859⟩,⟨(R Z1657 u128 128),Z6370,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2665,Z7694,Z2665,Z2665⟩,Z3534⟩,⟨⟨Z1118,(R (R Z5571 u48 48) u112 112),Z1118,Z1118⟩,⟨Z1937,Z6666,Z1937,Z1937⟩,(R u120 (R u117 Z2834 117) 120),Z3738⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3801,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1203,(R (R Z5632 u48 48) u112 112),Z1203,Z1203⟩,⟨Z1985,Z6852,Z1985,Z1985⟩,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z427 65),Z4439,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1415 u27 27),(R (R Z5844 u48 48) u112 112),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2224,Z7074,Z2224,Z2224⟩,Z3076⟩,⟨⟨Z716,Z5126,Z716,Z716⟩,⟨Z1569,Z6178,Z1569,Z1569⟩,⟨Z2442,Z7420,Z2442,Z2442⟩,Z3376⟩,⟨⟨Z940,(R Z5363 u106 106),Z940,Z940⟩,⟨Z1776,Z6478,Z1776,Z1776⟩,⟨(R u53 Z2728 53),Z7750,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3593⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z3860,(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5686,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2026,Z6912,Z2026,Z2026⟩,(R u121 Z2939 121)⟩,⟨⟨Z532,Z4647,Z532,Z532⟩,⟨Z1473,Z5962,Z1473,Z1473⟩,⟨(R u100 Z2276 100),(R Z7179 u77 77),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z738,(R (R Z5177 u48 48) u112 112),Z738,Z738⟩,⟨Z1612,(R Z6253 u77 77),Z1612,Z1612⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7481,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3430⟩,⟨⟨(R u53 Z1027 53),Z5411,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u100 (R u68 Z1854 68) 100),Z6546,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R u117 Z2748 117),Z7788,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3885,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1326,(R (R Z5736 u48 48) u112 112),Z1326,Z1326⟩,⟨(R u57 Z2102 57),Z6942,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2956 57)⟩,⟨⟨Z615,(R Z4935 u87 87),Z615,Z615⟩,⟨Z1515,Z6018,Z1515,Z1515⟩,⟨(R Z2344 u77 77),Z7254,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3209⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R Z5245 u87 87),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1635,Z6318,Z1635,Z1635⟩,⟨Z2610,Z7594,Z2610,Z2610⟩,Z3489⟩,⟨⟨Z1093,Z5540,Z1093,Z1093⟩,⟨(R u117 Z1905 117),Z6606,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2785 117),Z3713⟩⟩,⟨⟨⟨(R u4 Z340 4),Z4259,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1377 91),(R (R Z5796 u48 48) u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2162,Z6998,Z2162,Z2162⟩,(R u121 Z3028 121)⟩,⟨⟨(R u78 Z698 78),(R (R Z5022 u48 48) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1541,Z6086,Z1541,Z1541⟩,⟨Z2412,(R Z7340 u77 77),Z2412,Z2412⟩,Z3321⟩,⟨⟨Z877,(R Z5301 u87 87),Z877,Z877⟩,⟨(R u65 Z1692 65),Z6390,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2690 u36 36),Z7708,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3542⟩,⟨⟨Z1125,Z5585,Z1125,Z1125⟩,⟨Z1948,Z6682,Z1948,Z1948⟩,(R u117 Z2846 117),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3808,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R Z5637 u48 48) u112 112),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2002,Z6878,Z2002,Z2002⟩,(R u57 Z2927 57)⟩,⟨⟨Z450,Z4463,Z450,Z450⟩,⟨(R u91 Z1421 91),(R (R Z5851 u48 48) u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2236,Z7087,Z2236,Z2236⟩,Z3092⟩,⟨⟨Z720,(R (R Z5141 u48 48) u112 112),Z720,Z720⟩,⟨Z1583,Z6202,Z1583,Z1583⟩,⟨Z2446,Z7450,Z2446,Z2446⟩,Z3385⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5372,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R Z1789 u36 36),Z6502,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u53 Z2735 53),Z7759,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3873,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1299,(R (R Z5691 u48 48) u112 112),Z1299,Z1299⟩,⟨Z2030,(R Z6922 u77 77),Z2030,Z2030⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z548 4),(R (R Z4667 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1497 u77 77),Z5978,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2302,(R Z7185 u77 77),Z2302,Z2302⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z748,Z5192,Z748,Z748⟩,⟨(R u64 Z1616 64),(R Z6270 u77 77),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7523,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3446⟩,⟨⟨(R u117 Z1056 117),Z5512,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 (R u68 Z1862 68) 100),Z6557,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨Z2753,Z7797,Z2753,Z2753⟩,Z3677⟩⟩,⟨⟨⟨Z281,Z4119,Z281,Z281⟩,⟨Z1335,Z5751,Z1335,Z1335⟩,⟨(R u121 Z2126 121),Z6975,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z621 u14 14),Z4950,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u78 Z1529 78),Z6046,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2348,Z7275,Z2348,Z2348⟩,Z3237⟩,⟨⟨(R u78 Z787 78),(R Z5262 u87 87),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1643,Z6334,Z1643,Z1643⟩,⟨Z2622,Z7620,Z2622,Z2622⟩,Z3500⟩,⟨⟨Z1101,(R Z5548 u106 106),Z1101,Z1101⟩,⟨(R u117 Z1913 117),Z6618,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2789 117),Z3725⟩⟩,⟨⟨⟨(R u4 Z347 4),Z4307,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1386 91),Z5805,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2196,Z7010,Z2196,Z2196⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u78 (R Z703 u77 77) 78),(R (R Z5039 u48 48) u112 112),(R u78 (R Z703 u77 77) 78),(R u78 (R Z703 u77 77) 78)⟩,⟨(R u78 Z1545 78),Z6122,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2416,(R Z7362 u77 77),Z2416,Z2416⟩,Z3337⟩,⟨⟨Z887,(R (R Z5333 u48 48) u112 112),Z887,Z887⟩,⟨Z1706,Z6418,Z1706,Z1706⟩,⟨(R u120 Z2697 120),Z7720,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3563⟩,⟨⟨Z1134,Z5597,Z1134,Z1134⟩,⟨Z1963,Z6725,Z1963,Z1963⟩,(R u120 Z2898 120),Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25952 ok25952)
