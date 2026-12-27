import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s12502 : Store4 := (node (node (node (node (node (lf 90119) (lf 1564859) (lf 3162407) (lf 1144016568390123578)) (node (lf 2214731791) (lf 51132458639373) (lf 3490139) (lf 108858295500860)) (node (lf 10335977612) (lf 14967070935) (lf 86868935409694) (lf 10335977612)) (node (lf 11879653543) (lf 8523817079) (lf 981902372551442484) (lf 11879653543))) (node (node (lf 1155205) (lf 55531042021443) (lf 3277113) (lf 139646433263692)) (node (lf 1543675923) (lf 62127843434573) (lf 3260777) (lf 792723698397610020)) (node (lf 17044242358287) (lf 1818832) (lf 1035930175722176556) (lf 17044242358287)) (node (lf 12819243151) (lf 1007707) (lf 837769594302578742) (lf 12819243151))) (node (node (lf 79791760605869320014184452) (lf 7896134315035445444742) (lf 3260743) (lf 1144034160575987796)) (node (lf 84023517438318590189256710) (lf 103367511432038939215151174) (lf 3187075) (lf 84023517438318590189256710)) (node (lf 158331889188880) (lf 15503769766) (lf 1144031961552699436) (lf 158331889188880)) (node (lf 34638441930791) (lf 3211529) (lf 1035927977370370102) (lf 34638441930791))) (node (node (lf 10403029131) (lf 14027399367) (lf 3490133) (lf 8053981284)) (node (lf 5972959257) (lf 104576584816600607743361050) (lf 8053686277) (lf 5972959257)) (node (lf 10847144912192706764806) (lf 811051) (lf 102259682132020) (lf 10847144912192706764806)) (node (lf 12416639129) (lf 3326229) (lf 1144016568389894202) (lf 12416639129)))) (node (node (node (lf 77978150488493595035746308) (lf 17114325175) (lf 3309863) (lf 7516880972)) (node (lf 3288473613) (lf 1695823) (lf 3514795) (lf 122052435230780)) (node (lf 10335977612) (lf 14967038159) (lf 86868935475230) (lf 10335977612)) (node (lf 12416524453) (lf 8523800679) (lf 119853479051316) (lf 12416524453))) (node (node (lf 122887) (lf 97926681115941660810297348) (lf 3440955) (lf 139646433361996)) (node (lf 10403094675) (lf 5839167571) (lf 3391851) (lf 828753594928267302)) (node (lf 122606218076303) (lf 843875) (lf 119852807847980) (lf 122606218076303)) (node (lf 12752044174) (lf 8523604031) (lf 100063074943030) (lf 12752044174))) (node (node (lf 1253521) (lf 1646665) (lf 3440973) (lf 8053981268)) (node (lf 6715326495144419672198) (lf 119311441649815) (lf 3383707) (lf 6715326495144419672198)) (node (lf 11208532131) (lf 66528037642343) (lf 1144034160575987756) (lf 11208532131)) (node (lf 34638307581975) (lf 3326217) (lf 102261292892218) (lf 34638307581975))) (node (node (lf 9887797105876965343236) (lf 14564270277) (lf 3473751) (lf 76972458213388)) (node (lf 12416393365) (lf 1794202) (lf 139646433132551) (lf 12416393365)) (node (lf 1384489) (lf 7584211023) (lf 1144016568389681204) (lf 1384489)) (node (lf 94905178124558541550600218) (lf 3277079) (lf 8486484160886587736122) (lf 94905178124558541550600218)))) (node (node (node (lf 1204359) (lf 12819292319) (lf 3457325) (lf 117655797940300)) (node (lf 5436219409) (lf 52232104501263) (lf 3457381) (lf 828744798835245078)) (node (lf 18144022454287) (lf 17114587295) (lf 1144001175227236382) (lf 18144022454287)) (node (lf 15637881001) (lf 7986667575) (lf 7517012020) (lf 15637881001))) (node (node (lf 1171591) (lf 56630687948871) (lf 3350935) (lf 113257214672974)) (node (lf 46732801155093) (lf 51133264076821) (lf 3482023) (lf 8560181064089500958776)) (node (lf 855771350710796430) (lf 1603338648727339044) (lf 113257214492716) (lf 855771350710796430)) (node (lf 3691421747) (lf 17114579134) (lf 100062269702198) (lf 3691421747))) (node (node (lf 1646745) (lf 7047028807) (lf 3440975) (lf 9371927891819419615318)) (node (lf 7896026205551422750854) (lf 12691760790363645214744) (lf 3506559) (lf 7896026205551422750854)) (node (lf 88255274414891845003001860) (lf 66527500738633) (lf 1144040757645852716) (lf 88255274414891845003001860)) (node (lf 105015642742935) (lf 3162383) (lf 1144016568389828666) (lf 105015642742935))) (node (node (lf 9961376916589078724614) (lf 15638143177) (lf 3227993) (lf 84669039607834)) (node (lf 50031738740763) (lf 69825364451415) (lf 981871586225586206) (lf 50031738740763)) (node (lf 7046766631) (lf 7584211049) (lf 139646433067060) (lf 7046766631)) (node (lf 12752216218) (lf 3277089) (lf 1035930175722520634) (lf 12752216218)))) (node (node (node (lf 106501) (lf 12752191664) (lf 3473717) (lf 119854821228620)) (node (lf 11879456909) (lf 114912858267791) (lf 3424615) (lf 90163980304416)) (node (lf 52229017165847) (lf 9371950412022486253726) (lf 8053489708) (lf 52229017165847)) (node (lf 33538124849165) (lf 8120901689) (lf 139646433361972) (lf 33538124849165))) (node (node (lf 204817) (lf 98531217821735768226848774) (lf 3293509) (lf 1144027563506466894)) (node (lf 83572884127876) (lf 12544200348022960848916) (lf 3506547) (lf 8560262132181328658494)) (node (lf 1297054836638023696) (lf 108203214782563847118798918) (lf 139646433132588) (lf 1297054836638023696)) (node (lf 33538661720085) (lf 3227907) (lf 981884781841825846) (lf 33538661720085))) (node (node (lf 1812045835) (lf 5973352521) (lf 3260753) (lf 119854821310554)) (node (lf 2214797333) (lf 14564384921) (lf 139646432870405) (lf 2214797333)) (node (lf 1368103) (lf 108807751488355205487591464) (lf 100060658843700) (lf 1368103)) (node (lf 1515577) (lf 3326223) (lf 981886979388637242) (lf 1515577))) (node (node (lf 13892837519) (lf 6107521035) (lf 3359067) (lf 96763667513392)) (node (lf 14698143899) (lf 69825364418639) (lf 819742001116659742) (lf 14698143899)) (node (lf 3825606697) (lf 62129454063665) (lf 119852807913524) (lf 3825606697)) (node (lf 69823216705591) (lf 3178789) (lf 1035930176393625658) (lf 69823216705591))))) (node (node (node (node (lf 155659) (lf 17114325179) (lf 3211559) (lf 1144016568390189114)) (node (lf 3288473615) (lf 12249052440094493458500) (lf 3539291) (lf 114355853721660)) (node (lf 10335977612) (lf 14967070927) (lf 86869472280606) (lf 10335977612)) (node (lf 12416524455) (lf 8121147495) (lf 117655261069364) (lf 12416524455))) (node (node (lf 1220741) (lf 55530505183301) (lf 3309881) (lf 126451891093580)) (node (lf 1812111379) (lf 12396716465226540187664) (lf 3309929) (lf 882795691481989156)) (node (lf 87421577519247) (lf 14899937488) (lf 102262098051116) (lf 87421577519247)) (node (lf 12819161231) (lf 1007675) (lf 9371783759039157452854) (lf 12819161231))) (node (node (lf 1187975) (lf 8486430125394151096454) (lf 3293511) (lf 7517012052)) (node (lf 84023517546408279848181766) (lf 103367511432038939215151126) (lf 3219847) (lf 84023517546408279848181766)) (node (lf 2617548835) (lf 1908841) (lf 119853479051308) (lf 2617548835)) (node (lf 34638441930775) (lf 3227913) (lf 100063612108854) (lf 34638441930775))) (node (node (lf 10403045515) (lf 14564270279) (lf 3359063) (lf 139646433362020)) (node (lf 10268893333) (lf 104576584825607806998102042) (lf 8053686279) (lf 10268893333)) (node (lf 10847144912192639614982) (lf 614443) (lf 1035930175722176564) (lf 10847144912192639614982)) (node (lf 101717040758936) (lf 3162391) (lf 8486466146488078221370) (lf 101717040758936)))) (node (node (node (lf 1138821) (lf 1564831) (lf 3326247) (lf 8053751884)) (node (lf 5435957261) (lf 52232238784583) (lf 3375461) (lf 127550328954940)) (node (lf 1212556) (lf 17114587351) (lf 9371909846634584522782) (lf 1212556)) (node (lf 15637749925) (lf 8523800663) (lf 119854284357684) (lf 15637749925))) (node (node (lf 188423) (lf 109964384813188) (lf 3473723) (lf 139646433427532)) (node (lf 10403111059) (lf 6107603027) (lf 3457387) (lf 855775192826740774)) (node (lf 105014031999119) (lf 811075) (lf 7516815404) (lf 105014031999119)) (node (lf 1450033) (lf 115457101795695841518534718) (lf 100063611813942) (lf 1450033))) (node (node (lf 1384593) (lf 4899528773) (lf 3457357) (lf 139646433362004)) (node (lf 7895918115861830975622) (lf 122060287959238) (lf 3408255) (lf 7895918115861830975622)) (node (lf 55528894341157) (lf 66528037642341) (lf 7517012012) (lf 55528894341157)) (node (lf 65425170161703) (lf 3195149) (lf 1035930175722324026) (lf 65425170161703))) (node (node (lf 9887797121270329483268) (lf 15638012101) (lf 3490135) (lf 78071969841166)) (node (lf 14563877013) (lf 51133398294605) (lf 981871586225520670) (lf 14563877013)) (node (lf 2751782949) (lf 8523735143) (lf 119852807847988) (lf 2751782949)) (node (lf 94905178115550791936065562) (lf 3178785) (lf 981886980865081402) (lf 94905178115550791936065562)))) (node (node (node (lf 1204363) (lf 12752191664) (lf 3522861) (lf 1144031961552699468)) (node (lf 9731956877) (lf 100949364644900102929465414) (lf 3506533) (lf 7305739397988488773654)) (node (lf 34636831121435) (lf 122610245099727) (lf 86869472575518) (lf 34636831121435)) (node (lf 3959791659) (lf 66528440295481) (lf 8053882932) (lf 3959791659))) (node (node (lf 1237127) (lf 98530627489893313900199942) (lf 3547567) (lf 113257751543886)) (node (lf 10182836929063844724740) (lf 48933972254741) (lf 3359091) (lf 104459779162172)) (node (lf 999903581552459926) (lf 1603336999258325028) (lf 119852807913516) (lf 999903581552459926)) (node (lf 3959857203) (lf 8523817073) (lf 100063075008566) (lf 3959857203))) (node (node (lf 7379454317793767374980) (lf 5436416069) (lf 3457359) (lf 1144031961552814166)) (node (lf 1677910037) (lf 12691900403601495359512) (lf 3539327) (lf 1677910037)) (node (lf 92370051022980) (lf 66527500738601) (lf 8053981228) (lf 92370051022980)) (node (lf 104465954168998) (lf 3211535) (lf 8486430117691059191866) (lf 104465954168998))) (node (node (lf 81605370651179753903570950) (lf 5302231115) (lf 3277145) (lf 6644269088)) (node (lf 50031738707987) (lf 52232909938719) (lf 86868935213086) (lf 50031738707987)) (node (lf 3288670245) (lf 62129856913489) (lf 113257214492724) (lf 3288670245)) (node (lf 33539064504365) (lf 3326241) (lf 102262098395194) (lf 33539064504365)))) (node (node (node (lf 172037) (lf 1507504) (lf 3522869) (lf 1144034160575987788)) (node (lf 14026940557) (lf 122609573945487) (lf 3457383) (lf 891813885987192864)) (node (lf 34636831121423) (lf 14967054545) (lf 139646432870444) (lf 34636831121423)) (node (lf 11068316686594672508964) (lf 66527500640313) (lf 139646433427508) (lf 11068316686594672508964))) (node (node (lf 335889) (lf 98531217821735768159698950) (lf 3342661) (lf 119853479051348)) (node (lf 1237015) (lf 1761367) (lf 3252619) (lf 8560289157077627813956)) (node (lf 158331889238040) (lf 108203214782563297027211302) (lf 981902372551442476) (lf 158331889238040)) (node (lf 11363464596172608782372) (lf 3514795) (lf 100063075139638) (lf 11363464596172608782372))) (node (node (lf 2885787659) (lf 7047094345) (lf 3342673) (lf 1144034160576069722)) (node (lf 3825410069) (lf 119311374549144) (lf 139646432870407) (lf 3825410069)) (node (lf 10846928731713944436742) (lf 128108541313192) (lf 100062269456436) (lf 10846928731713944436742)) (node (lf 66524279136309) (lf 3195157) (lf 1035930175722389562) (lf 66524279136309))) (node (node (lf 7600770206283894702214) (lf 51132458688581) (lf 3391835) (lf 101161714024504)) (node (lf 14698111123) (lf 69825364418591) (lf 8486340030305348829214) (lf 14698111123)) (node (lf 7046832169) (lf 7583965233) (lf 7516880948) (lf 7046832169)) (node (lf 69823216705567) (lf 3195173) (lf 1035930176930496570) (lf 69823216705567))))) (node (node (node (node (lf 286731) (lf 1564855) (lf 3227943) (lf 1144027563506122828)) (node (lf 5435957263) (lf 12249052438445024641036) (lf 3244383) (lf 118753900298300)) (node (lf 1261716) (lf 17114587355) (lf 1144001175227039774) (lf 1261716)) (node (lf 15637749927) (lf 8121147479) (lf 117655797940276) (lf 15637749927))) (node (node (lf 1351813) (lf 55531042086981) (lf 3359035) (lf 1144040757645852748)) (node (lf 1812127763) (lf 12396716465226405969936) (lf 3342697) (lf 90166127984676)) (node (lf 105014032031895) (lf 1769680) (lf 102262634922028) (lf 105014032031895)) (node (lf 12752126118) (lf 2089087) (lf 963870381587398710) (lf 12752126118))) (node (node (lf 1253511) (lf 8486466154191170060422) (lf 3342663) (lf 8053882964)) (node (lf 118208171548823) (lf 103367511432038389123694614) (lf 3416479) (lf 118208171548823)) (node (lf 2885984291) (lf 62129454243941) (lf 119854284357676) (lf 2885984291)) (node (lf 65425170178103) (lf 3260681) (lf 1144014369366868022) (lf 65425170178103))) (node (node (lf 1155085) (lf 15638012103) (lf 3408215) (lf 139646433427556)) (node (lf 12416393367) (lf 1818843) (lf 139646433067013) (lf 12416393367)) (node (lf 15503646887) (lf 13355992208999971373098) (lf 102262098051124) (lf 15503646887)) (node (lf 94905178124558541550665770) (lf 3211543) (lf 963872582892437562) (lf 94905178124558541550665770)))) (node (node (node (lf 1335429) (lf 2089151) (lf 3375405) (lf 139646433132620)) (node (lf 3288604689) (lf 44535523106831) (lf 3391845) (lf 78071500079118)) (node (lf 1302559) (lf 14967038111) (lf 981871586896986142) (lf 1302559)) (node (lf 12416589993) (lf 8523800631) (lf 119854821228596) (lf 12416589993))) (node (node (lf 319495) (lf 13423386756) (lf 3506491) (lf 113257751412814)) (node (lf 1220629) (lf 6107619411) (lf 3539307) (lf 855785088431390776)) (node (lf 122606218043535) (lf 811043) (lf 8053686316) (lf 122606218043535)) (node (lf 1450153) (lf 2089182) (lf 1144014369366573110) (lf 1450153))) (node (node (lf 1646737) (lf 5436416071) (lf 3490125) (lf 139646433427540)) (node (lf 7896026202252887867526) (lf 1777753) (lf 3441023) (lf 7896026202252887867526)) (node (lf 88253503491431971867082756) (lf 62129454227529) (lf 8053882924) (lf 88253503491431971867082756)) (node (lf 105015777091735) (lf 3244301) (lf 102262098198586) (lf 105015777091735))) (node (node (lf 79174300680324) (lf 14564335817) (lf 3178841) (lf 81370504724500)) (node (lf 14564139161) (lf 1826911) (lf 86868935147550) (lf 14564139161)) (node (lf 3288670247) (lf 7449927759) (lf 7516815412) (lf 3288670247)) (node (lf 94905178124557991190806554) (lf 3211553) (lf 981886981401952314) (lf 94905178124557991190806554)))) (node (node (node (lf 1597587) (lf 1556664) (lf 3375413) (lf 119853479051340)) (node (lf 11879456911) (lf 100949364644899552838074382) (lf 3539301) (lf 855766396733718550)) (node (lf 18144022421519) (lf 140202699579599) (lf 1144001175227334686) (lf 18144022421519)) (node (lf 24741897609229) (lf 8121032793) (lf 139646433263668) (lf 24741897609229))) (node (node (lf 1368199) (lf 98531217785703672605851654) (lf 3178821) (lf 1144027563506303054)) (node (lf 10182981044251920580612) (lf 51132995510293) (lf 3391859) (lf 107758314094652)) (node (lf 999903581552459918) (lf 65427989127207) (lf 7516880940) (lf 999903581552459918)) (node (lf 3959873587) (lf 3162371) (lf 963870383332311094) (lf 3959873587))) (node (node (lf 1138699) (lf 5973286981) (lf 3490127) (lf 117655798153302)) (node (lf 2214797335) (lf 12691900403601361141784) (lf 8926462004) (lf 2214797335)) (node (lf 92370051022980) (lf 108807456308923179341512744) (lf 139646433361964) (lf 92370051022980)) (node (lf 855785096552431766) (lf 3244303) (lf 927843785873408058) (lf 855785096552431766))) (node (node (lf 9961593097067841052678) (lf 6107537483) (lf 3293529) (lf 90166597746724)) (node (lf 50031738707979) (lf 52232909873183) (lf 86869472083998) (lf 50031738707979)) (node (lf 3825541157) (lf 7584161873) (lf 113257751363636) (lf 3825541157)) (node (lf 1564735) (lf 3359011) (lf 102262635266106) (lf 1564735)))) (node (node (node (lf 303109) (lf 4765294659) (lf 3211577) (lf 7517012044)) (node (lf 14027202705) (lf 122609439662223) (lf 3506535) (lf 6174507040)) (node (lf 52229017165839) (lf 14899937488) (lf 100060658843692) (lf 52229017165839)) (node (lf 11068316684945203691532) (lf 13872496543862660726840) (lf 837769592960401462) (lf 11068316684945203691532))) (node (node (lf 598033) (lf 118211393167559) (lf 3162439) (lf 119854284357716)) (node (lf 47832447049751) (lf 52232775720983) (lf 3408249) (lf 47832447049751)) (node (lf 158331889238032) (lf 128108608413863) (lf 117655261069356) (lf 158331889238032)) (node (lf 11363464594523139899412) (lf 3383707) (lf 100063612010550) (lf 11363464594523139899412))) (node (node (lf 1812062219) (lf 7047159881) (lf 3424597) (lf 119854821408858)) (node (lf 5972893717) (lf 104576584825608357357961290) (lf 100064484524086) (lf 5972893717)) (node (lf 10847144904496058220550) (lf 15638003880) (lf 100063074762804) (lf 10847144904496058220550)) (node (lf 11511025036863824265240) (lf 3277077) (lf 102262098264122) (lf 11511025036863824265240))) (node (node (lf 1187857) (lf 51132727140421) (lf 3440987) (lf 104460248924220)) (node (lf 14698373275) (lf 69825364353055) (lf 837756400163045406) (lf 14698373275)) (node (lf 7046897705) (lf 811059) (lf 8053751860) (lf 7046897705)) (node (lf 69823216672799) (lf 3227941) (lf 9371981919621785370682) (lf 69823216672799))))) (node (node (node (node (lf 286739) (lf 12819292319) (lf 3260711) (lf 117653516222540)) (node (lf 2214731789) (lf 12249052440094493409292) (lf 3318163) (lf 6644531260)) (node (lf 1261708) (lf 14967070879) (lf 927828392710619166) (lf 1261708)) (node (lf 11879653541) (lf 8121147447) (lf 1144031961552699444) (lf 11879653541))) (node (node (lf 1613957) (lf 97926681079912863791333380) (lf 3391803) (lf 8053981260)) (node (lf 10134659219) (lf 114912791167120) (lf 3359083) (lf 882795693092667428)) (node (lf 122606218076311) (lf 827491) (lf 1144016568389681196) (lf 122606218076311)) (node (lf 12752126094) (lf 8523735103) (lf 100062269636662) (lf 12752126094))) (node (node (lf 1253509) (lf 8486466157489772093574) (lf 3375437) (lf 139646433263700)) (node (lf 118209782210711) (lf 122610110881943) (lf 3359103) (lf 118209782210711)) (node (lf 87650737709102135901454371) (lf 66527500755045) (lf 119854821228588) (lf 87650737709102135901454371)) (node (lf 31339772698647) (lf 3293449) (lf 963872580610654266) (lf 31339772698647))) (node (node (lf 9887652990688889487364) (lf 14027399365) (lf 3424599) (lf 139646433427568)) (node (lf 14563877015) (lf 14899962010) (lf 139646433067015) (lf 14563877015)) (node (lf 8486322021408760414342) (lf 8523751535) (lf 102262634922036) (lf 8486322021408760414342)) (node (lf 94905178124558541550665754) (lf 3227927) (lf 9371909862027747311674) (lf 94905178124558541550665754)))) (node (node (node (lf 1138823) (lf 17114325151) (lf 3440941) (lf 117655261069388)) (node (lf 5436088337) (lf 52232238784527) (lf 3424613) (lf 747680005542428694)) (node (lf 18144022454295) (lf 17114587343) (lf 9371927861033094037534) (lf 18144022454295)) (node (lf 15637815465) (lf 7986798679) (lf 1144034160575987764) (lf 15637815465))) (node (node (lf 581639) (lf 1630279) (lf 3522875) (lf 963883578008715342)) (node (lf 46732801122323) (lf 51133264076869) (lf 3285391) (lf 7969885253729721565240)) (node (lf 122608365592719) (lf 1603338648727339076) (lf 139646433067052) (lf 122608365592719)) (node (lf 1450129) (lf 2089150) (lf 927841586313281590) (lf 1450129))) (node (node (lf 1384601) (lf 5973286983) (lf 3359055) (lf 981902373222563926)) (node (lf 7896026205551489900678) (lf 66526426882133) (lf 3473791) (lf 7896026205551489900678)) (node (lf 88255274378863047984037892) (lf 62129454227497) (lf 139646433263660) (lf 88255274378863047984037892)) (node (lf 101717107859607) (lf 3260685) (lf 102262635069498) (lf 101717107859607))) (node (node (lf 1171471) (lf 15638077641) (lf 3211609) (lf 82470016352278)) (node (lf 1269787) (lf 52232909938767) (lf 86869472018462) (lf 1269787)) (node (lf 3825541159) (lf 8523735119) (lf 8053686324) (lf 3825541159)) (node (lf 1556667) (lf 3244321) (lf 9371927876426256826426) (lf 1556667)))) (node (node (node (lf 1597603) (lf 1556656) (lf 3424565) (lf 119854284357708)) (node (lf 14026940559) (lf 122609573945543) (lf 3408231) (lf 8560262110191096102934)) (node (lf 34636831121431) (lf 140202699579551) (lf 7516618796) (lf 34636831121431)) (node (lf 26941055082509) (lf 8121032761) (lf 8053981236) (lf 26941055082509))) (node (node (lf 1630343) (lf 98531217821732469624815622) (lf 3195205) (lf 113257751642190)) (node (lf 10182981059645284720644) (lf 12544200349672429731908) (lf 3424627) (lf 1044942872669356092)) (node (lf 1297054836638023696) (lf 57731273252903) (lf 8053751852) (lf 1297054836638023696)) (node (lf 31339638464533) (lf 3195139) (lf 981884781036519478) (lf 31339638464533))) (node (node (lf 1006739467) (lf 7047028805) (lf 3244369) (lf 119854284439642)) (node (lf 3825410071) (lf 14564384969) (lf 9060679732) (lf 3825410071)) (node (lf 11275640964) (lf 108807751456828358694338600) (lf 139646433427500) (lf 11275640964)) (node (lf 104465886920854) (lf 3293455) (lf 9371873833230728282170) (lf 104465886920854))) (node (node (lf 13892722831) (lf 6107553867) (lf 3342681) (lf 91266109374502)) (node (lf 12550660251) (lf 69825364451359) (lf 819742000311353374) (lf 12550660251)) (node (lf 7046766629) (lf 7584161841) (lf 1144027563506122804) (lf 7046766629)) (node (lf 34638576148511) (lf 3424547) (lf 1144016568390025274) (lf 34638576148511)))) (node (node (node (lf 565253) (lf 13356277955) (lf 3227961) (lf 8053882956)) (node (lf 1204243) (lf 1712209) (lf 3211625) (lf 1044953867785797664)) (node (lf 52231030448159) (lf 1818840) (lf 1144014369366392876) (lf 52231030448159)) (node (lf 11879637135) (lf 1040507) (lf 837769593765707830) (lf 11879637135))) (node (node (lf 598057) (lf 127008023109831) (lf 3227975) (lf 119854821228628)) (node (lf 84022336846697872777953286) (lf 48934106488855) (lf 3449251) (lf 84022336846697872777953286)) (node (lf 1297054836638023696) (lf 15571148966) (lf 117655797940268) (lf 1297054836638023696)) (node (lf 1499191) (lf 3178761) (lf 1144014369366769718) (lf 1499191))) (node (node (lf 9597722763) (lf 13490512069) (lf 3473749) (lf 1144034160576168026)) (node (lf 3825475609) (lf 104576584825608357357895706) (lf 100064618741814) (lf 3825475609)) (node (lf 88859811120682653817520134) (lf 811083) (lf 100063611633716) (lf 88859811120682653817520134)) (node (lf 11511308765289750265880) (lf 3293461) (lf 102262635135034) (lf 11511308765289750265880))) (node (node (lf 1140973581) (lf 51132727140365) (lf 3473755) (lf 107758783856700)) (node (lf 10403094669) (lf 12913288357382309134366) (lf 9371783745845017919518) (lf 10403094669)) (node (lf 11342766245) (lf 13651140118577370775602) (lf 139646433132596) (lf 11342766245)) (node (lf 12819325111) (lf 3309861) (lf 102262635364410) (lf 12819325111))))))
set_option maxRecDepth 524288 in
private def p12502 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x129c2dc8395072e0ab413b82c10d5e11a407384530d361a4c08a829489870e0c176830b060217142dc84bf0756132c23d84c4897f07d410a43d381e2167a1d8c3b707a5018e031806c8427084c172821309f216e41d884a185ee0eb42e243b18b7217042e183830426137c26e83b10985084e2e0832909be137417685c3070612fc1808305060616d42e285af06d606b410984478756133c22384a5094112fe2e185c107060bb426f84dd0b7212fc261c5c506d606b410983ab099611ec26144c585da130e2d984c1890e16a2109c1f5042512fe17685c1061e0c2c2d780d10b6a0db411882ad0b6a170c2d982db059e128c1cb86ae835b06bc0d68052876308341d84461865e0adc2308492897706cc25b44b9830e009216ec27705b912ce15b845d08f912c605580c8895f0c0417244ad844a0cba253c5b50b820c3c18280d10b5e16e411882ad0d620e6425144a5868e16ea243c275090d07a61d181e889470ca425344a1871e1ba2247c2590da512361d186c2891300ac2b3448787421b62197c327065d02ce00d80b286730ca419c414f803a053a0a8c01d02a1053600e814c844f007c1134229803e08a2033c01900cd01a600c806880d7006403540c180560302061c02b018502fe01580be80e300a40384073805201ca03ac02900e90576016815c82bf00b40af415b805a056a0b1c02d02c502de00d80b682c300b40b040b5803602d211ac02f046908de0178236846700bc119423b805e08ea11cc02f04711206262848c878f13241e343c589920f12231c4c908c5101e2578406879f12bc1e74459895e1282220c4af08b110fe2578440801312ec0044405897610121f3c4bb07cd10ce25d843e883710cc20d44138866104a235c48908d511862448460889b12242264477896212020a3c4bf028d105e25f841688bb12fc22e443b897e123a218c4310875116e21884a4888b10c423b44378862116a204c4310889100624384a287ff121c20443f7890e0ffa1dbc4c3076d0fd62618436876b13041da43c9898210021bfc4b906fd0f1e259837e86cb12b41b2414787ee051a1e2c3f5028d01061e4804087830f1c02043bf878201021dcc3bf008100261dc8008876f0edc00441e5874607920f6c3a303d9079e1d181e683d70e8c0f543ab873e0eaa171c3a105c50b761d082dc85c30e841704331864e0cc2199c3270665091e019855e8047008c1e2424580661b72121c1850489059e01a8166848300dc1214157806e0902068c037048d032e01980ca819b00cc06640cf8066034203dc033019d01b6018807a8043008403640b9804602e2064c03301910096012815682ab00940aa422b804e08aa116c02704590ed61da80088ddf042c082806100d91bb60a5819a83bf036c0ef46eb8376066c371c419082312c420844538962114a36bc0230042042a364c1bb0923124425884188b37123c25f840e89331b241bf4451893212fc2284593896212421e1c4bb0786010224dc2a3093601022c6c0e500a50f8e26083e2896b131425a837e89ab04e426a83e68b0b02340a0457d88de0f6e26183da88e311c425d857587de05022b3c0a10181157e07380c8896f12fc25b837e8a3312ec23844f587d60f4626083d089af11c426ac4bb07dd12ae1f78138894f0e3c16086d706710f2e26183ca89370f0c25d845687fb12ec1fe4455812e014a217c0ed00a507a60f482e305bf10bc21984828333066436d8566850f122422a419985be06641d6859a833315bc0cc8275093616320ccc59706ce0b7c28c81930b260c9c2b783a306ca129c25584c9096210ac24d858d050e0c842be829f05d608940cc428789ae135421082870abe13d41038321063e085c10a826d01da0634254c09d00a5126e17282df8a32064c2c983270ade165c1d182ed05be163424d859b06ce0c1c180830309ea16142ba81fb071609cc25483aa8937126c16fc56f05be0bac2be46bd886610ba16fc56f04ea0bb428c81930b260c9c2cb83a30d7a166c1b38365095612c423f82df05ba03c415686e309e91af62b7827505da14640c98593064e165c1d186bd06ca12ac258847f05be0b7407882ad09ea0c5c2c246bd86d20c3c2ba449b860a1632223c4b1093510861d181f908410a1e0fd86bc83330c9c24584470666066414340fd81fa07c2227c4c9089d1ba611883388dcf09ac02946e587e205fe0bf8040883f12ec20f46e3861a1612211c48708451b8615682c2890312ac1b244678902119a23cc4c908f11b7e11f83408dbb02ac0684481897e133219dc329067507860f08214877b0ef4253836483e308040f843bb8776120223dc4c508f5112e258844a8db708040f746d985560bac16e46d7893612c42344421836a07921e2c0a70171077e0ef8041084205fe25783c482a700940bf81528dab0f6c26183ec8da70dec15146d1804603a40294245867a099412241538292054a122c03504891b3e01a818300a509160b3801704890fee26183fa801b00d40c18167001a014a21ec4c108791b3610683ae83fb0e7c1c681fd07551b2e13780528d9312dc25f84288d8f0c0c17244258992109235fc3270d7d1b161f384bb07a91b0e07881ec86270c4c17246c18996109e26284268d7f052c19944a986ca132c26284a8841f083c1d846bd874203c40f444c78992131a1a0c1650681) (ReplayFast.packedGroup 6 0x83a1b0c2ab0da9069e15581a684ef0ca41b6827708ed07961b0837d03c90fa620383f082b7056c20383e8884701cc1b9c4f5027102ce05180b2861303c436942e7844a0c9c13a82eb0b26112c23b84ad06e60a0a07cc0f9060e0b9a16fc2eb0611074e1128422826b0cfc0e9834082130194056810882670b7c3654103826604d4011836b02051b560f686ca890702a405c41ed874611f424184b70d7a0d840f646cb85d61b2a0f4c0f103d11b4e15582f504ee0b8a365c2ab04ea0b82361c3c70915099608580990ddd075e07580b883a70644132835c8197059436181d703a6005407280ca86170c2c1d644bd874612f2361c341067e09940ab447b836607cc23d4331885610a42c9841706620e5c0dd44d181b2134234dc11b0d35135e07084d685af035416b44d5814a13521fec26707f902f61c880bc8d6306d4358455f81b6157a2b3c0850acd1aee06c80b4828f0cb40a343c5865a0f12247c091091d090613282408d7309bc1154155831605522dcc1910b71059e0c28166891303a405c429585fa0a52069c0d3091108f612f823c8d63064c0fc81e485bf0b7c0f5442f831a10ba14dc25901220ee20a7c143029d090619e82408253025c14d812900c50c6605180dd0631134615a84d08d5f0444261469f81360082262c18f09890fe60a183f909b91a6e04083d500e91a5e23982d28d270f2c2d7423980da0a2411c4233851608ca130c2610532055a2e2c4090081170e1f581388b830aec16d45b981da078a0b3c33d02cd16d610f825f045516be02c80688467093411944d581aa043c26a80c08b3f064402942d781421342007c12305ad002e005800f00a515d609385748afb036422b4575858e0b5a2b3c28f023a01ca135c26b0455114e00d845285af039c16b4315862a0eb22afc0a3036e02ca26bc2b10272135c168455d81aa029408784d5017d13e605180dd056202d42be82d089bf02ac12344dd82d6050c0a844d182721b5405a44c984be0a7411e44c5813a1b2a261c05d00e112f623b842b03d512ee212841488c3089423044b3855201da253c0e705920332252c0e70592098c16d402381c6008a251c09d042d0cbe112832e804b062401244a181ca01ea24ec3c30ae9124e1ca82b6889b164c23f432f865e0a0c2268492860b0c141d6449783160092240c1b1078d11ee0c981e488470d2c19743df890212f21ecc40907b10cde0ee842307bd08e619b815d0472102420544698032022c1dc445388a60efa1fcc46907f1001e05f800702b511ae21883e0867f059419f4469879205721b5c09306d50ff610f822a80cf0ff41e6806688af028c05a445387b602d2223c00300d10f4e1fb83de8713071c0a1815e86ff017c049806c804f009c373436b80be00821adc0a5017d0cee02e807286330ac405a42c5845e0b12187c2a9078d02f615480bc861309d414242d982ca075a16bc0ab019507fe0a5833083df07fc0f7420384060eba165c14b03750b0e11283328583023c0a0429586de07f205ec0bd059e0b0a11fc0e3019106a6372813682b302f41c886e080df039c03d400d82b213e4253800d02b213e416c83ad0b8a170c2d985bb00de16bc0d482cd059e16d411f82ca83530aac0d385a882b306a41768303061216e42da82ad02b2170a143c43308ad06a62d782870b8a0dbc0d482ed09f2170c1c083010b6a16cc154855d0b760c9c03b80fd0b3d0a1e18281a8847b087c0ab4213844a083615b82830896117a0d4c1a90d9a0c62100c46b06fd06b615682cf034d06a618585c50b7216bc17684f90b8601be1b7838109850036006806f05c900362dc806f09f212842dc85c3001a16d41568159835216ca006c00d02b201bc11e82d7059505662e085af0b860e0c27c82f506da056426185c482b30eb4037c2ed0b8201bc2e185b302b20c0c18485b90b6a0ab40d4c2cf0b52069c2dd415989f20bb42e2838906d616cc25184b3060216e203bc39f03f606cc1d584b5099501be17685c109f20c2c182830f0b6a16e42d7838f055a09dc1b682310b8601dc19c833b072a0564160846908a60a54037820d0351069e1128446801b084c090800d0b8213e425385c30b6616a42dd822d068e089435d41a581560394064412183220d6a03bc277055a125c24e847b050e11ac171829502420b12006c5c109f2084c26285b5071e0bb419485c30d9a17141b584a3060616e415681a70b660b3c006804f01ca0d6c2ae8201094a0f4a006c4dd09be06b415685c106d60e3c1948077001a157410081a480ef01dc265847b0981128e2e2836b0b6a0bb42d782310b660b3c15484a50945069e07682da80ef0dac1c784df09ba0eac0fa81ad00ee069a100c39f03ea08041d5859f09761332262c2ed0b820c2418583010b5e17142dc836d0712130e2d984b389820eec26883ab03ea07ec0f7859e87a71a7c34b81170d71084e1e984f90426129e1d685c505ee0b6617285b884270f4c10985c105b216d41c785c30b6616a41d685c506d612fc1d584cf0b2616ec1a384ac888f0bac259848685b30b6418f43d385da084c02785c109f2170c1ad8383088e0c3c18183090b8a16e42da836b055a12fc1d584cb08f608542d4827505c608041e944478b820e0c17683290b5e0db426185b501a2129c2e284bf088d129e2e085b504620db41c182ed060a)) (q (ReplayFast.packedGroup 6 0xe94100854e874b0e94366854e86f705e424e42018a9a0ecc2a5415b868a07fa038c1b30401001e1bd80910549001600d80d9011a0ee2001c16d000e0f540388003000a056a147c0a5057a0d7203ac28f00e901fe03f837303ed083e10784ca88ef04fc22d83f288cf06f4371819c860f1b5c18342658dae0992217c6d7085d115e36b84c488ab1b5c37744538dae1b3a029c6d700a5114636b826d0951101e017840683e30e840f8422d854208b21e9c19307a511360f984ba80db025c036442781021aba0fbc07f03ed06b612881ac85cf0e841734407811e101a211c487089a12b21fcc2c700dd0a5636b8294879f00641fc435d821e03020eec0db036e07721a4c21d049608a214cc18906b9047608e813880db0a640364339870a0da4118834905270ce422882928627037c09f422d84e60da414942238c8e052c27481b3032607cc18981ff07a61b5409e848b092a036c0bc8425082607ac171819d0146115c22983dd04920f3c2d78223045a1a8c24b86b680671b5c019858c86cb0214146807486c31b5c132821684f709ec140836106c90ab60d88201864e12da0acc2ad04020562210c14b05d608943534411864e0ef420686ec87a707fc0f986d883b7089435f414387a6157a01dc143007a00ec1ff83f70802057c26e81db06ad056e0ad80be880f09340bf43f98d260efa1f3c191004d0f5e0c886d087630ffc1eb439d81aa04e21c3c08f02710dbe1b984c2861b0c340ef4363808e192a18ac663062a16621b0c41303390cc60ff840708f50c560a585548627192c326834b0c8d0c2e043813781b204da183c26d08a9055e13184a7059200540ab42fd876201ca17dc057084508fe0e3815e83bf029c11f419b8996109c2668417099e10442c98193036607cc0a581ff0842066c0dd82e3037a0ccc12b817b03bd078e0f1865d0332189c32486610aa60be613a82eb0556089410641e3860a199c17283030c6e0c0432a83070a2603f42ff81fb0b2e078c2a942f787160bec1d542f583e606620f1c47b0d82078a0f8c2ab096d03de07b81f085e70bb437042ef84120eba171c19d0112066a16ec487034e11fc1ca8593095906561b18194821303bc08442b98556089417582b8850b16fc02385f6841717ec2fc85630be2082c2ed83b30bfa0c142f485210b96052c11c4195832a0a1211cc487089a0b0a105c20b09f608e42fe82fb05fa0bdc2f185d3062617a211cc20b09f60c1411c85e8852b09bc2cf423985e60bd42f183150ba5082e2ed80f90bd2172c13a85210be2082c2f182ad05d608942b1820d82960b0c106848b05da08e2106c321063e0a7c166820c847311e4243420f836212d2105c20f0bfa17e41d985fa800f0f9c202800683ef015c03841ed855a0bbc16e41e582d60fe20f1c38b05f104861388120835b05c411c413d83fe052c3644047808e078c1c381b507460eb418283af06160bb418881ed03ea07dc1058295027a150c32781f303c904f61c381b5074604f40d682a90a750a562c482e30b01082e28684f1035a13aa0fbc6150a5206b42b541e382060e1c0da83a303c6082c17284af05da0a5419881f706c20aa41b781e486c3040c3298541035a161a198c5150a22142c171c2a902790a5608185050c4215c41b0852e8417040c28781f70529078e1c380f903c6186c2c7865f0cb6076c1a5839d03a5078e16682cf063e0c341838650808f1b341558103070e06d41d181bf04160b8c19881f5042a085c0c681e3008e03a4132433183e60aac0818387036a0e8c23d81ad0852188425b82eb0d0d07960fb838703c90146028833086df082c0f982e286c307dc0d6433180920a9a0f6c3af03ea07b2191c29f06450b8e2aa854f027a14ba14ac1030cb615240d6858e841716642ca813d0ae107b632b8545035a162a0f3c14902a906b60da81db029611ec0f9848d085104ee1d1819308ed040e0f383b3020615ec0f985348207079c1d981f9070e06d410581f30a9614ac09d854503da06b41b084ed020614f209dc3b301f212bc36384ed0a7a14c409d84670529082e1d981f9070e06d42b685910a2e0b8c2c581ed035a0d842798583020703bc105830d02050b8e2c8832701f21b1c27982e30ae5079e19881e7076607e41c385350a8a14ac0f682eb09da082c359433183ce0ecc0fc8387036a0e8c3588429082e0cc41b7857b03b618c40dd436f855612dc193868705d61872198c6570da6162a0f3c1f9070e06d417482e501de0bb40f386bd09a61b9c1d5836f0d8e0cc2373c3b3070e0b9418183010dcd18c61d9814b0c850cc61d981b50a620cc431846e78b060be42b9433186621ac2372c32902b90be61b782f907550f7e025804903c50e761ef839c815302a40eb46e1859a0c8a36ec1d90356086a24cc0e3019904f6193813c85c70dbc14a82e3099d123620b81ba86bf0634368413d8d86074a09dc2fb017900e609d803902790b8e1d1819304e611da0f6c2f703ee06d41d182ab01e207b4171836306be126424641ed83ee06d407881ec8db3166c37642198356076410c46d5829607fc24881bc897706cc0c9814b03d612ec0de46d3836607cc23d833182960cc2249c225092612b2240c1eb080f109424541e5836a02f415481e508c906b617881ac83cb0e8c21381e509690df6133822c862f0e1c240420f862e) (ReplayFast.packedGroup 6 0x9a407982c70d12047c09b83eb07de10f420f81dd0cea01c405840f381ce0b6a057c0af004619b406ec2b50d0d036601780d5894a1a0205bc08f011a1a0c33c8181042502be0e7867b004602bc33640b183ce1a2a057c1bf02a602dc33a408b82de05d433b808382a619d2038c32b06520aec164868104a208da034c67301aa19bc06c866d01be029c33d4067865a1b9202dc34501050026033805b064e0e8436d82230556022c27384e50a5e17440a581b303e6064c09a80710dda0b8c0ce817b015e037403480b1079a06f42268405083210540798593084a0f1c199847b044200241e281cb02c101c60f981b302960aac207841700e206ec1c9862a815f064c0f981b302960aac1e183b9079a0f240a280af029a0674207840d0876105c0388425037607ac23d80f5038a0584199814704420ed20b0c33502c1053606e8068828b064c0f981b30296113423380f500d104d61a8862a81bb07cc02c82790559022e36d82230556016c13a822505d6083436d852700ce088c2ab8343068e011c2a8833f0a3d019e033805b0116122c0ff852e8117019c02d84790c1a0aac19383a10c560c5c2d686db0ba206cc1e38383070a1894309813502ca1b7c0ea860506121412033c067011502ce176831c81171b6c111406785d60aac211846104ea0cbc14f82f280b715c42bf827505d60aac0a682ed00b6118419782cd0645016e2b882750afe0bac112808b0506112421d82ab00b6117c033408b8afe15c402d847f0d96117c15c80dd01660f8422283dd08820f6c11282ab05d60adc12e84d909b6022c1df834f06a60a8c0f682d2811715fc2b8822505560bac02d845f01160b7c224843b00cf124c0cc405b8afe0bac11282750b26112c161828305be05dc045823900b606540338144847315fc173859881bb0aac17582250572037415b414d8afe0bac112827509b2136c2438423034e08e423f847d02ee0974225845d05060b7c15c808b01ba0efc02083fb08b60514173849b04ee0b741ac4145828a06540a642cf85d60c7c19082cd053e080a156c2ab032606cc22681eb085610b42c983bb0d7e0ad4170405180a20c9207ec0fd0d9a183214bc63f0c7a0a5c31e863f0c760d2c36d85d9075e07d42bc83310a650a5e1d98640852b039c109401180220cea149c01106bd09be00883e68427004422840b980220a52029c01107ad01160088456804f0044013404380a600460228043002202e2054c1070152042a101c2ab04ea084a0fcc08d06f502d61a480b483df09340d441c7838e03541ad40e181c209740d441c981020e2408e41b984de12320dac2970479029e05384888337121c23e845d047206e415c415b85620b420acc0a5039202fa07bc0a1056a02d205dc20301ee03f415481ef02b202ec17682f105ca186205dc38b073e138c270819903c6187c29685cf06ce0c9c0cd81b302b60eac25a862303ea119405d415987160ecc30e856d0a561734149819303e61b4c20781f50dda06ac10b40f781ee03f630583b30c1103de07b85a901ee0ecc2d540f7840606d407e81e30206173416782f1073e187419380f70ada056428040fd83c6040c2e680fd0c2d06d610182ad07660d9c154838b073e186407e85cf0c3e07e40da8327096e133417b80f9085d0ab61b3820305520e2c1cf82f10766066430f82ad099a07f42178367075607e407b85ce85271824149861c8407184430782030766184a101c2030b8e18441d7820905b106c61d881f682b306c40ac41fb83f61b4a108c21103c510de2ac80470add10be28183b30a01018e04b8062843b087411b439188b21a5a108c5b3042217721bcc5d705421742152c25b054905661c8815886770274136842e861b0c340264287849a08d414382a2800f10dc00341c18382131434a81c70d55070e148833a838313140e181c10d1d04c61038130854b0de415242d384b20b4a223c14b033904f609e8330855b0e44156421984320d2c09ec1f502790c4e1f5831285b3181c02385a4858b0e041c585e481770d0405d82d885270aa403840bb81760b12118c34b03fd020e11882928007020c00143cf836612f21c4c4f5067501de1b382a907160c9c03b436381360082038c3a300e102e605c84548423040c1b141d5818e08440ea436d8d8a07da1aec3eb07da0f8c1e5844701810a9e052835c823b020408e408981b20a9a035c08900d509de1d0827680eb021403a428f81c20a3a1aec0d506b907760ba81dc866f05ac1c4422b84ce08aa0a7c16b029d0a4e1b6829285f7021c1e742a7810e0bea06bc26d012e0a9a030c3370171000e06b800280430184010404d814e1262001c1c700050126026804905b5132e07380da84c7063c01840d184c6034225ec1930979131634886ad03921aa2261c0d9035102de0db80b6806b00d40c080528977015c2b3449184a608a2018c031092112b6018809300a5097e133800b8136002a01bc03704be014a035c19700d50cde00980208017002c34f40db8156033205bc0db066e02da1a4c46b069108661a58330827b06cc0f983d3043204f20f4c27503d10c1e01883068953025c01880ed05290e3e04e826f054d056e19381b307460e3c361815a893b052c376859b0585124604a8052891b00d40c2805285970b2c24886be844715fc29c82230bc10e9609181008403))) (q (q (ReplayFast.packedGroup 6 0x1a0411983d906c9000600d867304d2039c08680270cf20014341809100d2002c000805d00b219ac33484ad02d206a412680d48017028c339801b021a00143418069065a0cac1c383eb01b20ed2002c673000a1a14007800b0026091a005c10d07fa1a040138679011a001434280e7001e01a409c83eb087a0f2418d868900160334009c0150455002e073832b06520aec038823704761a2c01f829100ce19ac33b8185060d001613380270cf201a433980050016004c00e80e50cf600bc018c5b50d0100be046802f049e0dea00ec00f03be010c258809b0201002e00d80190cda19a4071800a8027004c345825d004e19e40bd810d000a19cc046826700621a0410f801d018a010c04b866b0052038200ec06904c219ac01481a8802719cc013867900fe004c33b80650d020074018817303ce19d200ec01d04d619d400b8154806300bc086808d001e01a4195832902fe0ee41f8843d046e0aec02681370cd9004e0b68030800b009c33c8673011a01a419683290096013c0b48005021a00cc34581b9002619da019c10d02d2023403480310cee060c33d8477018d00c6086808d00d20cb4194801382ba0fa409f400582d2013c025867304ce009c33c800f065a0cac25880c900f6077c3388013013e0aec3368031003619ec13784530d1619dc12e802d00660014335805d076900ce196806d035a1a02018c66d06520c9c018868b031606e433a803b0ced00c63368671018e127c1ed83190d0d009e3398027006619ec0078031009a19b401b8685052a132c0b481870ce2017c33a4037804e00cc33d800f00620134336868705620b34034832b06520c7c1cc81b50d02093c16a847508da100421e80c7046a1a2c144838e8063009c019867b04ce00dc0188684806f02740738295008a00d40b481870d1619dc01b8674806706340a34031804e099c018866d057600cc045825d01061a2a045c0690113056c3434083804e01fe127868100cb087c35c4033857601a423a846d0a32100421e83ef018e1a2c019803d028100ce1958329046e1a0410f826a80630aec04e806901c60a4c0228043006a19ec3458169030e19dc33a80370d0a0e6c12e8391018d009e0138031057619cc341868504b2023c0078033061a0c72019c6850ce601a4336868708e2056a018c6730d06023c0078069065a0cac026866d0036019433580290066027c055867100ba0444018403380ca19ac014800f009a19b400d86730d06009c3428259011e00cc33d8069019e0434255806901160f0a032c00f009a19b43398683004e1a1412c808f006619ec0d0867d00fe0194067407f803602ac0cf86710cee044c016816f098501f6196832b019a01ec04f810d00630ed42e140278ce600cc33d868301ce09a4018868b031e098c013866b013219a416d832b05760b1c16486890d0212ec1ec82328063039c047800f00d20cb4195817d04b601f433a8187008600c404c866b0cd200a400c846900ae02c41da809f019901f60be800f003a02c4265804d0ce219b402fc143023d00ee0db81e4806f0074194832700e202c401d8442806703940c681af04de00cc01b868b04d21a04339805f00c7008c336405f8d06023c072832b0652018c334805f0cd60a341ba828680bf003c196805f00ca01ec15d819f035a19da032c12d0639018e056868301ca0194031866b074a039400784b10201018e007828d0112043408884b10ce1003e03480830cee03d407281cd0cfa029c33f800f02d205c40b6868b0cf2009c04a80990ce619ac334811b00fd003e011866d0036029c33f80f5010619dc016800f0d0a06fc034832d0652057c1ff807d0312051433c81470d06096403183c0828f099c04e8032828b03d403e8189037e0cb419480830cee057c1e483eb004619b400d80a70cfe073433e802d001e1a14034829b0d06099c01986730136025c334866b02360c2a03ec1bf065a0ca4041867702be100c1fd80a70cfe03d4072800f0d0a0c9c33a814f00fa096412e86830d1601140c8867904be065c334407d837e0cb419480830cee057c19380f50046102c22d83ff0cda006c053867f01ca00b4007868500d20f0403e826f0d160e541ab40a781ea0514053866c828b003c3428255010619dc0df832d065202bc21c83ff02c503d633d80830cee05bc0df832d0652057c20183fb01ea19b408f8675001e1a14205845b018e04d624b868a823f0cb419381b702a103d600786850cf606fc1968329010619dc0b7815f0816116c063868b07920fac07180f50cfe19cc0348585028219e403e818f004d03d60df832d0652020c33b815f08060fd4007868506560c9c079c25504520abc34340c786520c9c1cd817d04ba0d5a057c32b064e0acc1144083839e19ec0df832d064e020c0a980230cea19b40db815107f610740ee4063811e19ca007c00f00c619dc041c1cf0cf605d40414063801e05bc0b581710cf619d434582710531003e011866d0036039c0df8069065a0ca40578677005a057c1e4867300c6003c33580810772092416d400f80c6008c007810480c706fc1968329015e19dc0af840b0812008c19582bb058e031c16486890d0208cc11d868305120a44335837f00c60402057c0af0ce502c61648681005e01a403882510b8902be0e8867d0046073c33d866d01ce06fc05b80af0cfe) (ReplayFast.packedGroup 6 0x1c00d80190cda19a407580ff0ce2170426a40078016001c33486830ce6023c001867f000a1a1413480010cde01a4343827f070e0d7408582bb01d60b6a005c687001619cc000866f022e19f40d08679000e19cc334868304fe023c03482c107da0fc41e5844100d60a9409a8674800f001c00580930041002e000866f0ce619ac08a8683000619fc034838707d610f4018824d0039001e3398683000219bc33880a5021e002c335805d000d002e33980010cde19c40878683011e000c33f800b00b219a426a855d0576003c34084c90641003e341867300d206fc04780030cfe00143428269000219bc01581ef02d2004c256867901da06840cf81c08017000433780a500560cb419583b707da19cc000866f021e1a0c0348386800b00143394007810a000c33f80010cde00ac034832d06560edc00383e505120a340608681057608f2003c32d06560bf2002c68304b20004337808f000e19b40028689057a046400740058036002c334800500220ac4343401180020b5c337400f89ae1a1a002c0010cde043408a800f0cd610241bf8005053a1a02005c0010cde006c034800b088a005408a866b0022022200ac0010cde028400d802b00d20cb4195813907d60f8c1da80d300ae0044335400b80d20fcc0078138800f1a0c12c80010cde002c0878115022e19c4335867d03421a1c33c80ff0cd2006413f8007001d0046001867f000219bc15d82bf09921a02005c683011e0964001867f000219bc034813907d610f4018800586560ca415f82368007000c34283270656001407940038ce6004434180010cde000c33680a1000a0cac193800b0d0e0ad4268803d0451002e000800b0cdd0046001866d000a0cac19380dd0921000e002801f06560c9c001868b04ae089c33980150cf6005c000866f005601a41948327002219e40bd808d0082116c1bb8354802b19cc1958327000a000c3458257044e03ac00f80010cde0ca40be802d0cf20054341826d013a084c01a81870cee19d41cb833706ae116c205400381d6007c00180270d06011433c80290cf619cc016c0010cde00ac03481f88053009c341832b064e0014001822701d602e404d8687050219a2013c327065600140018015044d005e341801584fa1a1a001c03f007a094c12586830d0219cc000866f0006002e0878115023219c433581290d11000e13880030cd612a404b867b00160f24189400381d6011433c8271000219bc00a8053091a19ec0018676802b0cb4194809b0cd2005433b81b102b9005604d866900ae00043378069067a0054144807302420f44189867a802b0cf412080d1002e0aec0b381bf06da030a002c01f000219bc21c843507ea0ffc1e883ed0ce60014124803f007a0954129825704961a14341868b0d020054336800b012e026c3358669022a07da00ac0010cde00ac196832b014204dc1da810d022a0154036866a80170004337832d065203ac029848d0cf608fc33b40058ce610d41f18431003e000433780050d0a003c00a866d01d6009c046808f016e002c33c86830cee19c400881c70cf5009e00f84310ce6003c1fa83ed00020e74337401d86560ca41468234802b10c41f080010cde01a407b8686802705e40bd867b0b721a2a007c0010cde00ac0348115022e19ac33e81a10cf20234020816d034619da002c67308620f84000866f000a19b405082b30d75002e04380ff0cd1001600f8435086219cc00286710ce60fd41f6806901fe19a40438140800b0f8c000866f005601a4196832b054e043c052828f05760afc05f83b50d121a040df805d00b219ac334829d06fe04bc33e81590cee067c12186790d1602340bd80408003018c002800f0ce2049c34481230cd6000433f800b0d0a09543398069015e0fd41f6811c801f000433f800b0d0a095433980230cda0acc057846b0af9002e0028673000219fc00f800f00d2039c00580db0ce2004c344812d0cd600a4040805d00f9004e073800f0016036c3388673009a19b4066809f000a0434000867f00d2004c34081570512072403c866a802701a419380dd0169002e002810d0ce6000433f832905760b1c16486890d02092c10e843307aa12140058671002619ac095867d002a0ea417f40158d020a2414580d70d05004e04081c28017000433f824b0652087421980050ce6048c092866b0cfa0a4434d40058ce6003c0ef80050d0a137c0824005801e077c33680010cfe01a412a82b3015e0fd4218846f07c20b442be82bb048a19c2000c0270cf201a4339800107e21612000c001000a1a0c007832b087e002c03783f905760b2434482330d01002e21f800f0002077c33686730036001434180270cf201a419583290d0a09640058681005e08dc33d82bb0941002e00286830d0a0964220800b001e00040ef80270cf2004c15d823d0512123a009c6850cda19c427c86868017003c00081df0cda006c0138679000a1a0c0488069034a137c12286730cf61a1415d817904b2022c23a847307ee1004203817f023e031c340802d0cea1a2c33b814902cd00060138679000a1a0c0488069021a000409181270ce619ac344837300e9000608680270cf20014341809100d219c40008689025a19cc1b7866a80030014059800b0ce20004031400b821a0014341800f065615d405584cb02461a2425382bb0cd6)) (q (ReplayFast.packedGroup 5 0x6cc0c9814b027a07cc10c86a50c2e09ec1cb82ca801b000c1d98009801a007436686db0006088c009800f0ad217dc00481db0bde122c07c82e5089e118c27f82ed06060c041bc85d70bce09cc1168339017a08bc10583410b45003e00986cd0db6088c00680030326003c00b865b050a16540d981f3026603bc0788107020a00441b580230261003e009819307461b3436d8223001a007400182e506060ba4077800f0b2a15dc0e9827306d2122c19383bc801f064c0d981f3003207ac31a842b04e60da400740138d9a1b6c1118003003a0034293851b0402004c1d181b3064e074c24582e5060215041c2830e803b1b3400686db0c0216642aa81f3032606cc3258663062a076c2458495084a104c20d81eb088e04240de4017801208942c785ef036607cc16581d9097e1b4a009c20100121522006c6db001a004c00180fd0b92011c177801680271884006c6db001a1b342e8400d803a000c07e8047075a0ebc009831104120d2c0064013800603f402383af03ea082400983310a390076001852f0c5208642b84019836608c40c981f30901003e0f980010275000e00783a3000606640f1801b003e006414b86450a6e09d40c982f5003a06ac1e983710821007e00d800f033206cc0f184e30a5a187c0c982f502961a6400e81ab04ca1bac1e980ad02fa037c1a6844d05f6119a00ec14b042e1a840fa83770661006e25c80250435006600781990366000c00c82010cb2064c17a82eb02661a7407780f10072041c1f5836b07a2109c34640198332000c11280190a8e0bac16782ed034e066c16686b506fa0c9200cc225001e06640d9819305ea127436e82ca801f000c36d85ed0bbe14942e785f505f20662001c6db0006003c36385d4801f000c17282ed0332078c07c830506021b1c31c862f0c5a18cc03b8506800712bc00181e306d20a2417282ed033203e436d80bb054209cc00c85df09fa14942fa85e5058a076c19382a900b6122c007820b098e16841d581f50195006600c832700020bd41004019833206cc00180bb04e6078c1b482e901de0b9417680f9003214dc277853f071612ca00cc2f50979000e0f1836905d203bc0cc86db060a199431585570c06000c1938273079d005e2dd85a7002e16fc18285b70db616742ad83ad0b6208041d782ed06220aac0c981f303ea07a427b4017876616f200ac26501d2120a009c56d01fa1b6c2b0843707660bbc2b840118a1e0024288400f873e0e3410781fc80170ecc32b4007876614242bd85350c8607ec2ee400585d6080a001c1990c0607cc2ab4001800619fc1be80030cfe00043378683000a1a141348673011e) (q (ReplayFast.packedGroup 3 0x419280a90006026410b821b040a0f7a001c01508a9000636d8009001a00041be85cd00020034291800b003617742b284210be500060068013000600041088011000d0006001810307020a7c0058005036607cc00081f1085211f423d81f50752003c26040058ada00142c840138006080414f800b00260034295800584ea0bac0028395065d004e1d985348023081c007c01306c2041c0f084a300c1002e00880030db6002400d800b076617ac2c5800f0a890056075806080230b941748303060203ec00a810b08aa0d8c00840158906075c0284013842e005410a401180920c92007c39f001e0e9c369400f864e) (ReplayFast.packedGroup 0 0xd9a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12502 : (runProg 5 (evenMask 217) (s12502,get4 s12502 0) p12502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  intro h62 h64 h78 h87 h96 h110 h112 h124 h126
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u126 (R u96 (R u78 Z1542 78) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u128 := (R u64 Z3264 64)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126) u128 128)
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u126 (R u118 (R u117 Z2781 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2784 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2787 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2788 117) 118) 126)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have good : Claims4 f s12502 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u96 (R u87 Z1581 87) 96),Z3498,(R Z5583 u120 120)⟩,⟨(R u4 Z339 4),Z1942,Z3739,(R Z6541 u94 94)⟩,⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R u112 Z2428 112),(R (R Z4998 u102 102) u120 120),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u68 Z1002 68),(R u57 Z3000 57),(R Z5382 u90 90),(R u68 Z1002 68)⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),Z1720,Z3585,(R (R Z5697 u102 102) u114 114)⟩,⟨(R u1 Z389 1),Z2033,Z3797,(R Z7502 u94 94)⟩,⟨Z716,(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R Z5110 u86 86),Z716⟩,⟨(R u87 Z1163 87),(R u57 (R u53 Z3122 53) 57),(R Z5428 u124 124),(R u87 Z1163 87)⟩⟩,⟨⟨(R u4 Z158 4),Z1813,Z3647,(R Z5767 u106 106)⟩,⟨Z515,Z2210,Z3866,Z515⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z2665 u113 113) u119 119) u123 123),(R Z5164 u86 86),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1346,Z3352,(R Z5499 u120 120),Z1346⟩⟩,⟨⟨(R u65 Z206 65),(R u68 Z1851 68),Z3713,(R (R (R Z5857 u114 114) u120 120) u124 124)⟩,⟨(R u4 Z564 4),Z2320,(R (R Z4501 u102 102) u124 124),(R u4 Z564 4)⟩,⟨(R Z942 u23 23),(R u53 Z2732 53),(R (R Z5328 u90 90) u102 102),(R Z942 u23 23)⟩,⟨(R u96 Z1426 96),Z3420,(R Z5550 u106 106),(R u96 Z1426 96)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u96 Z1586 96),Z3505,(R (R (R Z5668 u102 102) u106 106) u120 120)⟩,⟨(R u4 Z346 4),Z1977,Z3763,(R Z6557 u94 94)⟩,⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R u112 Z2432 112),(R (R Z5017 u106 106) u120 120),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u68 Z1010 68),(R u57 Z3010 57),(R (R Z5391 u90 90) u114 114),(R u68 Z1010 68)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),Z1736,Z3593,(R (R Z5704 u102 102) u120 120)⟩,⟨(R u65 Z418 65),(R u57 Z2086 57),Z3803,(R Z7578 u94 94)⟩,⟨Z746,(R u57 (R u53 Z2518 53) 57),(R (R Z5130 u86 86) u102 102),Z746⟩,⟨(R (R u87 (R Z1181 u85 85) 87) u119 119),(R u64 Z3221 64),(R (R Z5450 u102 102) u120 120),(R (R u87 (R Z1181 u85 85) 87) u119 119)⟩⟩,⟨⟨(R u68 Z168 68),Z1818,Z3674,(R (R (R Z5783 u106 106) u120 120) u124 124)⟩,⟨Z540,Z2224,Z3881,Z540⟩,⟨(R u65 Z840 65),Z2671,(R Z5171 u86 86),(R u65 Z840 65)⟩,⟨Z1358,Z3359,(R (R Z5526 u102 102) u114 114),Z1358⟩⟩,⟨⟨(R Z250 u14 14),(R u68 Z1859 68),Z3721,(R Z5989 u94 94)⟩,⟨(R u68 Z586 68),(R (R (R (R Z2346 u101 101) u105 105) u110 110) u125 125),(R Z4587 u106 106),(R u68 Z586 68)⟩,⟨Z970,(R u53 Z2809 53),(R Z5339 u90 90),Z970⟩,⟨Z1471,Z3427,Z5561,Z1471⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u87 Z1596 87),Z3531,(R (R Z5677 u102 102) u124 124)⟩,⟨(R u4 Z353 4),Z1995,Z3780,(R Z7238 u94 94)⟩,⟨Z707,(R u112 Z2437 112),(R Z5046 u114 114),Z707⟩,⟨(R u68 Z1016 68),(R u57 Z3015 57),(R (R (R Z5404 u90 90) u114 114) u120 120),(R u68 Z1016 68)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),Z1782,Z3613,(R (R Z5739 u114 114) u120 120)⟩,⟨Z456,Z2149,Z3830,Z7716⟩,⟨(R Z752 u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z5144 u86 86) u120 120),(R Z752 u80 80)⟩,⟨(R u57 Z1239 57),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R Z5467 u106 106) u114 114),(R u57 Z1239 57)⟩⟩,⟨⟨(R u68 Z172 68),(R u4 Z1828 4),Z3683,Z5795⟩,⟨Z545,(R Z2264 u48 48),Z3885,Z545⟩,⟨Z888,Z2680,(R Z5186 u86 86),Z888⟩,⟨Z1384,Z3382,(R Z5531 u102 102),Z1384⟩⟩,⟨⟨(R Z302 u23 23),(R u68 Z1864 68),Z3727,(R Z6253 u94 94)⟩,⟨Z615,Z2413,(R Z4944 u90 90),Z615⟩,⟨(R u4 Z980 4),(R u64 Z2864 64),(R (R Z5362 u90 90) u102 102),(R u4 Z980 4)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),Z3472,(R Z5572 u114 114),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R u96 (R Z1657 u80 80) 96) u128 128),Z3568,(R (R Z5684 u102 102) u124 124)⟩,⟨(R u68 Z372 68),Z2010,Z3787,(R (R Z7401 u80 80) u94 94)⟩,⟨Z712,Z2453,(R (R (R Z5085 u86 86) u90 90) u124 124),Z712⟩,⟨Z1093,(R u64 Z3071 64),(R (R Z5414 u90 90) u120 120),Z1093⟩⟩,⟨⟨(R u4 Z152 4),Z1790,Z3639,(R Z5751 u124 124)⟩,⟨(R (R Z490 u90 90) u106 106),(R Z2161 u58 58),Z3840,Z7789⟩,⟨(R (R Z780 u14 14) u48 48),Z2634,(R (R Z5156 u86 86) u106 106),(R (R Z780 u14 14) u48 48)⟩,⟨Z1305,Z3321,(R Z5484 u120 120),Z1305⟩⟩,⟨⟨(R u1 Z180 1),(R u4 Z1836 4),Z3692,(R (R Z5825 u114 114) u124 124)⟩,⟨(R u4 Z557 4),(R u112 Z2275 112),(R Z4309 u90 90),(R u4 Z557 4)⟩,⟨Z917,Z2691,(R (R Z5315 u90 90) u102 102),Z917⟩,⟨Z1394,Z3390,(R Z5543 u106 106),Z1394⟩⟩,⟨⟨(R u87 Z327 87),(R u53 Z1891 53),Z3733,(R Z6453 u94 94)⟩,⟨(R u78 Z629 78),Z2418,(R Z4962 u120 120),(R u78 Z629 78)⟩,⟨(R u4 Z987 4),Z2878,(R (R Z5374 u90 90) u106 106),(R u4 Z987 4)⟩,⟨Z1566,Z3488,(R Z5577 u120 120),Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u96 Z1583 96),Z3500,(R Z5585 u124 124)⟩,⟨(R u4 Z340 4),(R Z1945 u54 54),Z3741,(R Z6545 u94 94)⟩,⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R u112 Z2429 112),(R (R Z4999 u102 102) u124 124),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u68 Z1004 68),(R u57 Z3001 57),(R (R Z5386 u90 90) u120 120),(R u68 Z1004 68)⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),Z1724,Z3586,(R (R Z5699 u102 102) u124 124)⟩,⟨(R u1 Z392 1),(R Z2055 u48 48),Z3799,(R Z7523 u94 94)⟩,⟨Z742,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R Z5111 u86 86) u120 120),Z742⟩,⟨(R u87 Z1172 87),(R u57 (R u53 Z3123 53) 57),Z5430,(R u87 Z1172 87)⟩⟩,⟨⟨(R u68 Z160 68),Z1814,Z3649,(R (R (R Z5775 u106 106) u114 114) u120 120)⟩,⟨Z518,Z2212,Z3868,Z518⟩,⟨(R u1 Z814 1),Z2666,(R (R Z5166 u86 86) u114 114),(R u1 Z814 1)⟩,⟨Z1347,Z3353,(R (R Z5503 u120 120) u124 124),Z1347⟩⟩,⟨⟨(R u65 Z212 65),(R u68 Z1853 68),Z3716,(R (R Z5859 u114 114) u120 120)⟩,⟨(R u68 Z574 68),Z2321,(R (R Z4503 u102 102) u124 124),(R u68 Z574 68)⟩,⟨(R Z943 u23 23),(R u53 Z2735 53),(R Z5335 u90 90),(R Z943 u23 23)⟩,⟨(R (R Z1444 u90 90) u124 124),Z3422,Z5554,(R (R Z1444 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u96 (R u87 Z1587 87) 96),Z3506,(R (R (R Z5669 u102 102) u106 106) u124 124)⟩,⟨(R u4 Z347 4),Z1982,Z3775,(R Z6561 u94 94)⟩,⟨(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R u112 Z2433 112),Z5028,(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110)⟩,⟨(R u68 Z1012 68),(R u57 Z3011 57),(R (R Z5393 u90 90) u120 120),(R u68 Z1012 68)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z1762 u106 106) u114 114),Z3594,(R (R Z5706 u102 102) u124 124)⟩,⟨(R u65 Z424 65),(R u57 Z2089 57),Z3806,(R Z7588 u94 94)⟩,⟨Z748,(R u57 (R u53 Z2524 53) 57),(R (R (R Z5134 u86 86) u102 102) u120 120),Z748⟩,⟨Z1182,Z3237,(R (R Z5451 u102 102) u124 124),Z1182⟩⟩,⟨⟨(R u68 Z169 68),(R u4 Z1822 4),Z3675,(R (R Z5785 u106 106) u120 120)⟩,⟨Z541,(R (R Z2236 u105 105) u123 123),Z3882,Z541⟩,⟨Z882,Z2677,(R (R (R Z5179 u86 86) u114 114) u120 120),Z882⟩,⟨Z1359,Z3373,(R Z5527 u102 102),Z1359⟩⟩,⟨⟨(R Z254 u14 14),(R u68 Z1860 68),Z3722,(R Z6061 u94 94)⟩,⟨(R u68 Z587 68),Z2353,(R Z4913 u86 86),(R u68 Z587 68)⟩,⟨(R u4 Z973 4),(R u53 Z2817 53),(R (R Z5355 u90 90) u102 102),(R u4 Z973 4)⟩,⟨Z1472,Z3469,(R Z5562 u120 120),Z1472⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u96 (R Z1654 u94 94) 96) u128 128),Z3534,(R Z5679 u102 102)⟩,⟨(R u68 Z361 68),Z1998,Z3782,Z7241⟩,⟨Z708,Z2438,(R (R Z5051 u120 120) u124 124),Z708⟩,⟨(R u53 Z1032 53),Z3061,(R (R (R Z5405 u90 90) u114 114) u124 124),(R u53 Z1032 53)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z1787,Z3620,(R (R Z5740 u114 114) u124 124)⟩,⟨(R Z461 u14 14),Z2151,Z3833,(R (R Z7737 u94 94) u110 110)⟩,⟨(R Z754 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z5149 u86 86) u106 106),(R Z754 u80 80)⟩,⟨(R u57 Z1242 57),(R u64 Z3269 64),(R (R Z5469 u106 106) u120 120),(R u57 Z1242 57)⟩⟩,⟨⟨(R u68 Z174 68),(R u4 Z1831 4),Z3684,(R Z5806 u114 114)⟩,⟨(R u4 Z548 4),(R Z2267 u48 48),Z3886,(R u4 Z548 4)⟩,⟨(R (R Z913 u86 86) u114 114),Z2681,(R (R (R Z5187 u86 86) u120 120) u124 124),(R (R Z913 u86 86) u114 114)⟩,⟨(R (R Z1389 u89 89) u123 123),Z3384,Z5537,(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z303,(R u53 Z1874 53),Z3729,(R (R Z6309 u80 80) u94 94)⟩,⟨Z618,Z2414,(R (R Z4948 u90 90) u120 120),Z618⟩,⟨(R u4 Z982 4),Z2865,(R (R Z5369 u90 90) u120 120),(R u4 Z982 4)⟩,⟨Z1505,Z3475,(R (R Z5573 u114 114) u120 120),Z1505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z3570,(R Z5686 u102 102)⟩,⟨(R u68 Z373 68),Z2012,Z3789,(R Z7437 u80 80)⟩,⟨Z713,(R u112 Z2485 112),(R (R Z5087 u86 86) u90 90),Z713⟩,⟨(R Z1098 u54 54),Z3072,(R (R Z5416 u90 90) u124 124),(R Z1098 u54 54)⟩⟩,⟨⟨(R u4 Z153 4),Z1791,Z3641,(R (R Z5762 u106 106) u114 114)⟩,⟨Z493,Z2189,Z3854,Z7815⟩,⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z2639,(R Z5157 u86 86),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R Z1310 u58 58),Z3337,(R (R Z5495 u114 114) u120 120),(R Z1310 u58 58)⟩⟩,⟨⟨(R u1 Z181 1),(R u4 Z1837 4),Z3696,(R Z5827 u114 114)⟩,⟨(R u4 Z560 4),(R (R Z2292 u106 106) u124 124),(R Z4311 u90 90),(R u4 Z560 4)⟩,⟨(R Z938 u23 23),(R (R Z2717 u120 120) u124 124),(R (R Z5321 u90 90) u114 114),(R Z938 u23 23)⟩,⟨Z1398,Z3413,(R Z5546 u106 106),Z1398⟩⟩,⟨⟨Z329,Z1929,Z3735,(R Z6493 u94 94)⟩,⟨(R u78 Z632 78),Z2420,Z4974,(R u78 Z632 78)⟩,⟨(R u4 Z989 4),(R u64 Z2879 64),(R (R (R Z5378 u90 90) u106 106) u120 120),(R u4 Z989 4)⟩,⟨Z1569,Z3489,(R Z5578 u124 124),Z1569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u96 (R u87 Z1584 87) 96),Z3501,(R Z5662 u102 102)⟩,⟨(R u4 Z341 4),(R Z1949 u54 54),Z3753,(R Z6549 u94 94)⟩,⟨(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R u112 Z2430 112),(R Z5001 u102 102),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110)⟩,⟨(R u68 Z1006 68),(R u57 Z3002 57),(R (R Z5387 u90 90) u124 124),(R u68 Z1006 68)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),Z1729,Z3589,(R Z5701 u102 102)⟩,⟨(R u1 Z398 1),(R Z2056 u48 48),Z3800,(R (R Z7527 u94 94) u110 110)⟩,⟨Z743,(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R Z5112 u86 86) u124 124),Z743⟩,⟨(R (R u87 (R Z1177 u85 85) 87) u119 119),Z3211,(R Z5445 u102 102),(R (R u87 (R Z1177 u85 85) 87) u119 119)⟩⟩,⟨⟨(R u68 Z161 68),Z1815,Z3651,(R (R (R Z5776 u106 106) u114 114) u124 124)⟩,⟨Z526,Z2215,Z3875,Z526⟩,⟨(R u1 Z817 1),Z2667,(R (R Z5168 u86 86) u120 120),(R u1 Z817 1)⟩,⟨Z1348,Z3355,(R Z5505 u120 120),Z1348⟩⟩,⟨⟨Z228,(R u68 Z1854 68),Z3718,(R (R Z5861 u114 114) u124 124)⟩,⟨(R u68 Z580 68),(R (R (R (R Z2342 u101 101) u105 105) u110 110) u125 125),(R Z4509 u102 102),(R u68 Z580 68)⟩,⟨(R u87 Z961 87),(R (R u53 Z2736 53) u54 54),(R (R Z5336 u90 90) u120 120),(R u87 Z961 87)⟩,⟨Z1469,Z3424,(R Z5556 u124 124),Z1469⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 (R u87 Z1588 87) 96),Z3527,(R (R Z5671 u102 102) u106 106)⟩,⟨(R u4 Z351 4),Z1984,Z3776,(R (R Z6997 u94 94) u110 110)⟩,⟨Z705,(R u112 Z2434 112),(R Z5030 u114 114),Z705⟩,⟨(R u68 Z1013 68),(R u57 Z3012 57),(R (R Z5394 u90 90) u124 124),(R u68 Z1013 68)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z1764 u102 102) u106 106) u114 114),Z3595,(R (R Z5714 u106 106) u124 124)⟩,⟨Z440,(R u57 Z2095 57),Z3809,(R Z7688 u94 94)⟩,⟨Z749,(R u57 (R u53 Z2525 53) 57),(R (R (R Z5135 u86 86) u102 102) u124 124),Z749⟩,⟨(R u96 (R u87 Z1213 87) 96),(R (R (R (R Z3258 u119 119) u123 123) u125 125) u128 128),(R Z5453 u102 102),(R u96 (R u87 Z1213 87) 96)⟩⟩,⟨⟨(R u68 Z170 68),(R u4 Z1825 4),Z3677,(R (R Z5787 u106 106) u124 124)⟩,⟨Z543,Z2242,Z3883,Z543⟩,⟨Z885,Z2678,(R (R (R Z5180 u86 86) u114 114) u124 124),Z885⟩,⟨Z1373,Z3375,(R (R Z5528 u102 102) u120 120),Z1373⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),(R u68 Z1862 68),Z3725,(R Z6129 u94 94)⟩,⟨(R u68 Z592 68),Z2401,(R (R Z4917 u86 86) u120 120),(R u68 Z592 68)⟩,⟨(R u4 Z976 4),(R u53 Z2818 53),(R (R (R Z5359 u90 90) u102 102) u120 120),(R u4 Z976 4)⟩,⟨Z1473,Z3470,(R Z5563 u124 124),Z1473⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z3563,(R (R Z5681 u102 102) u114 114)⟩,⟨(R u68 Z366 68),Z2003,Z3783,(R Z7248 u94 94)⟩,⟨Z710,Z2444,(R Z5053 u120 120),Z710⟩,⟨Z1082,(R u64 Z3069 64),(R (R Z5407 u90 90) u114 114),Z1082⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z1788,Z3632,(R Z5742 u114 114)⟩,⟨(R Z462 u14 14),Z2154,Z3835,(R (R Z7744 u94 94) u110 110)⟩,⟨(R Z755 u80 80),Z2622,(R (R (R Z5153 u86 86) u106 106) u120 120),(R Z755 u80 80)⟩,⟨(R u57 Z1248 57),Z3317,(R Z5477 u120 120),(R u57 Z1248 57)⟩⟩,⟨⟨Z175,(R u4 Z1833 4),Z3686,(R (R Z5811 u120 120) u124 124)⟩,⟨(R u4 Z551 4),(R Z2268 u48 48),(R (R Z4302 u90 90) u124 124),(R u4 Z551 4)⟩,⟨(R (R Z914 u90 90) u114 114),Z2689,(R (R Z5189 u86 86) u120 120),(R (R Z914 u90 90) u114 114)⟩,⟨(R Z1392 u123 123),Z3385,(R Z5539 u124 124),(R Z1392 u123 123)⟩⟩,⟨⟨(R Z306 u23 23),(R u53 Z1879 53),Z3730,(R Z6361 u94 94)⟩,⟨Z619,Z2416,(R (R Z4949 u90 90) u124 124),Z619⟩,⟨(R u4 Z984 4),(R u64 Z2876 64),(R (R Z5370 u90 90) u124 124),(R u4 Z984 4)⟩,⟨Z1553,Z3477,(R (R Z5574 u114 114) u124 124),Z1553⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u1 Z1663 1),Z3582,(R (R (R Z5694 u102 102) u114 114) u120 120)⟩,⟨(R u68 Z379 68),Z2021,Z3791,(R (R (R Z7449 u80 80) u94 94) u110 110)⟩,⟨Z714,(R u112 (R (R Z2502 u80 80) u110 110) 112),(R (R Z5090 u86 86) u102 102),Z714⟩,⟨(R Z1101 u54 54),(R Z3076 u58 58),(R Z5425 u114 114),(R Z1101 u54 54)⟩⟩,⟨⟨(R u4 Z154 4),Z1796,Z3642,(R (R Z5764 u106 106) u120 120)⟩,⟨Z512,Z2196,Z3859,Z512⟩,⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z2649,(R (R Z5161 u86 86) u120 120),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R Z1313 u58 58),Z3341,(R (R Z5496 u114 114) u124 124),(R Z1313 u58 58)⟩⟩,⟨⟨(R u1 Z186 1),(R u4 Z1838 4),Z3710,(R (R Z5832 u120 120) u124 124)⟩,⟨(R u4 Z561 4),Z2316,(R Z4354 u120 120),(R u4 Z561 4)⟩,⟨(R Z940 u23 23),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R Z5323 u90 90) u120 120),(R Z940 u23 23)⟩,⟨(R Z1415 u32 32),Z3417,(R (R Z5547 u106 106) u120 120),(R Z1415 u32 32)⟩⟩,⟨⟨Z334,Z1935,Z3737,(R Z6533 u94 94)⟩,⟨(R u78 Z635 78),Z2421,(R Z4976 u124 124),(R u78 Z635 78)⟩,⟨(R u4 Z990 4),(R u57 Z2927 57),(R (R (R Z5379 u90 90) u106 106) u124 124),(R u4 Z990 4)⟩,⟨Z1572,Z3491,Z5580,Z1572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u96 Z1585 96),Z3503,(R (R Z5663 u102 102) u106 106)⟩,⟨(R u4 Z345 4),(R Z1950 u54 54),Z3756,(R (R Z6553 u94 94) u110 110)⟩,⟨(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R u112 Z2431 112),(R Z5009 u124 124),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110)⟩,⟨(R u68 Z1008 68),(R u57 Z3003 57),(R Z5389 u90 90),(R u68 Z1008 68)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),Z1735,Z3591,(R (R (R Z5702 u102 102) u120 120) u124 124)⟩,⟨(R u65 Z415 65),(R (R Z2079 u102 102) u120 120),Z3801,(R Z7542 u110 110)⟩,⟨Z744,(R u57 (R u53 Z2512 53) 57),(R Z5114 u86 86),Z744⟩,⟨(R (R u87 (R Z1179 u85 85) 87) u119 119),(R u64 Z3220 64),(R (R Z5448 u102 102) u114 114),(R (R u87 (R Z1179 u85 85) 87) u119 119)⟩⟩,⟨⟨(R u68 Z165 68),Z1816,Z3671,(R (R Z5778 u106 106) u114 114)⟩,⟨Z538,Z2222,Z3880,Z538⟩,⟨Z833,Z2668,(R (R Z5169 u86 86) u124 124),Z833⟩,⟨Z1349,Z3357,(R Z5523 u102 102),Z1349⟩⟩,⟨⟨(R Z249 u14 14),(R u68 Z1857 68),Z3719,(R (R Z5870 u120 120) u124 124)⟩,⟨(R u68 Z581 68),(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z4511 u102 102),(R u68 Z581 68)⟩,⟨Z967,(R u53 Z2808 53),(R (R Z5337 u90 90) u124 124),Z967⟩,⟨Z1470,Z3425,Z5558,Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u96 Z1589 96),Z3530,(R (R Z5676 u102 102) u120 120)⟩,⟨(R u4 Z352 4),Z1986,Z3778,(R Z7217 u94 94)⟩,⟨Z706,(R u112 Z2435 112),Z5035,Z706⟩,⟨(R u68 Z1015 68),(R u57 Z3013 57),(R Z5396 u90 90),(R u68 Z1015 68)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z1765,Z3596,(R Z5722 u124 124)⟩,⟨Z450,Z2147,Z3823,Z7713⟩,⟨Z751,(R (R Z2581 u54 54) u58 58),(R (R Z5137 u86 86) u102 102),Z751⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R (R (R Z3259 u119 119) u123 123) u125 125) u128 128),(R Z5460 u120 120),(R u96 (R u87 Z1216 87) 96)⟩⟩,⟨⟨(R u68 Z171 68),(R u4 Z1827 4),Z3680,(R Z5790 u114 114)⟩,⟨Z544,Z2245,Z3884,Z544⟩,⟨Z887,Z2679,(R (R Z5182 u86 86) u114 114),Z887⟩,⟨Z1375,Z3376,(R (R Z5529 u102 102) u124 124),Z1375⟩⟩,⟨⟨Z281,(R u68 Z1863 68),Z3726,(R Z6193 u94 94)⟩,⟨Z599,Z2412,(R (R Z4918 u86 86) u124 124),Z599⟩,⟨(R u4 Z978 4),(R u53 Z2820 53),(R (R (R Z5360 u90 90) u102 102) u124 124),(R u4 Z978 4)⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125),Z3471,Z5565,(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z3566,(R (R Z5683 u102 102) u120 120)⟩,⟨(R u68 Z367 68),Z2008,Z3786,Z7285⟩,⟨Z711,Z2446,(R (R (R Z5084 u86 86) u90 90) u120 120),Z711⟩,⟨Z1088,(R u64 Z3070 64),(R (R (R Z5412 u90 90) u120 120) u124 124),Z1088⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z1789,Z3633,(R (R Z5747 u120 120) u124 124)⟩,⟨(R Z466 u14 14),(R Z2157 u58 58),Z3837,(R Z7746 u94 94)⟩,⟨(R (R Z779 u14 14) u32 32),Z2623,(R (R (R Z5154 u86 86) u106 106) u124 124),(R (R Z779 u14 14) u32 32)⟩,⟨Z1302,Z3319,(R Z5482 u114 114),Z1302⟩⟩,⟨⟨(R u1 Z176 1),(R u4 Z1834 4),Z3691,(R (R Z5824 u114 114) u120 120)⟩,⟨(R u4 Z554 4),(R u112 Z2273 112),(R (R Z4304 u90 90) u124 124),(R u4 Z554 4)⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),Z2690,(R (R Z5191 u86 86) u124 124),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨(R (R Z1393 u89 89) u123 123),Z3388,Z5541,(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R u87 Z317 87),(R u53 Z1885 53),Z3732,(R Z6409 u94 94)⟩,⟨(R u78 Z628 78),Z2417,(R Z4960 u114 114),(R u78 Z628 78)⟩,⟨(R u4 Z986 4),(R u64 Z2877 64),(R Z5372 u90 90),(R u4 Z986 4)⟩,⟨Z1565,Z3481,(R Z5576 u114 114),Z1565⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u65 Z1689 65),Z3583,(R (R (R Z5695 u102 102) u114 114) u124 124)⟩,⟨Z387,Z2030,Z3794,(R Z7481 u80 80)⟩,⟨Z715,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R Z5101 u86 86),Z715⟩,⟨(R u87 Z1161 87),(R u57 (R u53 Z3116 53) 57),(R Z5427 u120 120),(R u87 Z1161 87)⟩⟩,⟨⟨(R u4 Z157 4),Z1808,Z3645,(R (R Z5765 u106 106) u124 124)⟩,⟨Z514,Z2198,Z3861,Z514⟩,⟨(R (R Z783 u32 32) u48 48),(R (R (R Z2661 u113 113) u119 119) u123 123),(R (R Z5162 u86 86) u124 124),(R (R Z783 u32 32) u48 48)⟩,⟨Z1341,Z3351,(R Z5498 u114 114),Z1341⟩⟩,⟨⟨(R u65 Z202 65),(R u68 Z1848 68),Z3712,(R Z5834 u120 120)⟩,⟨(R u4 Z563 4),Z2319,(R Z4356 u120 120),(R u4 Z563 4)⟩,⟨Z941,(R u53 Z2731 53),(R (R Z5324 u90 90) u124 124),Z941⟩,⟨(R Z1419 u32 32),Z3418,(R (R Z5548 u106 106) u124 124),(R Z1419 u32 32)⟩⟩,⟨⟨(R u4 Z335 4),Z1939,Z3738,(R Z6537 u94 94)⟩,⟨(R u78 Z683 78),(R Z2426 u48 48),Z4978,(R u78 Z683 78)⟩,⟨(R u68 Z999 68),(R (R u57 Z2929 57) u58 58),(R (R Z5381 u90 90) u106 106),(R u68 Z999 68)⟩,⟨(R u96 Z1580 96),Z3495,(R (R Z5581 u120 120) u124 124),(R u96 Z1580 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12502 ok12502)
