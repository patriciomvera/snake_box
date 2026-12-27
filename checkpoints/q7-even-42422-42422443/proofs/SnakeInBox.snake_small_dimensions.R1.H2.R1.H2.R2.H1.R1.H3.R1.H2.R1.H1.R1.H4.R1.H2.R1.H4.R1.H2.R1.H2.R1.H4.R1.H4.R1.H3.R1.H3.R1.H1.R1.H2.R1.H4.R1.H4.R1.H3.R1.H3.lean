import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s12706 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 14027448465) (lf 3326211) (lf 1135039055815114780)) (node (lf 12013707411) (lf 8389402653) (lf 3408241) (lf 8043744285419708792884)) (node (lf 126455045701766) (lf 1080992019110461608) (lf 131950321729582) (lf 8043744299713359953998)) (node (lf 94905178115550791936065562) (lf 2023669) (lf 125351036829724) (lf 1135039055949430896))) (node (node (lf 1220741) (lf 14430134467) (lf 3277083) (lf 8043744281021662281772)) (node (lf 14563877013) (lf 15101321423) (lf 3416479) (lf 1026940568519524406)) (node (lf 1417261) (lf 1859755) (lf 123154362794042) (lf 981902374564741206)) (node (lf 1459221259480481796) (lf 8389566565) (lf 3892756508) (lf 122052435230752))) (node (node (lf 1253521) (lf 52232775721031) (lf 3440955) (lf 113254932627502)) (node (lf 2214830101) (lf 1876195) (lf 9060139036) (lf 981897974504865850)) (node (lf 3691421747) (lf 16980484269) (lf 125353252077668) (lf 8855473103149164445786)) (node (lf 15638012101) (lf 7986798679) (lf 131948912001052) (lf 693631312455745548))) (node (node (lf 9961448974183116652550) (lf 1794139) (lf 3318163) (lf 1026943867054456878)) (node (lf 8338730055520019054755) (lf 135805324288167) (lf 138546786828295) (lf 1135030259721961530)) (node (lf 134152566751380) (lf 1974385) (lf 810742494416699420) (lf 1135030259722158176)) (node (lf 129756332376204) (lf 14020088513050675347516) (lf 1035947767908483100) (lf 129756332376204)))) (node (node (node (lf 1204359) (lf 16174948497) (lf 3383707) (lf 138546921832476)) (node (lf 12147925139) (lf 69825498701915) (lf 3424627) (lf 9298185932829023305780)) (node (lf 7046897705) (lf 892971) (lf 1026919680013271092) (lf 8855419053356566134862)) (node (lf 68723570860085) (lf 2023651) (lf 138546786975772) (lf 1022401787740766228))) (node (node (lf 188423) (lf 14161584277) (lf 3309863) (lf 9298185928430976794668)) (node (lf 50031738707979) (lf 1843297) (lf 3359103) (lf 1026943867054456886)) (node (lf 95119165653132) (lf 8389533805) (lf 138547525812282) (lf 1035945570495938646)) (node (lf 1876165) (lf 2072821) (lf 123151745204252) (lf 124805710217254))) (node (node (lf 7379454317793767374980) (lf 135804653084887) (lf 3547567) (lf 125351036928046)) (node (lf 4093878293) (lf 1876069) (lf 119852807454725) (lf 117655797940282)) (node (lf 12148170915) (lf 8523751535) (lf 126452763705446) (lf 1080983765390327898)) (node (lf 1695947) (lf 66527500640313) (lf 963883575726948380) (lf 693635710502256660))) (node (node (lf 927820697673220230) (lf 6107586587) (lf 3424613) (lf 1135033558256893998)) (node (lf 88255274414894044026257412) (lf 62129454243941) (lf 9060728860) (lf 1135032458745249850)) (node (lf 11437512781245968695318) (lf 13577312605488242360368) (lf 1008900880973791260) (lf 1035953267077333092)) (node (lf 52232238784583) (lf 1720444884832141406) (lf 119855223881756) (lf 52232238784583)))) (node (node (node (lf 1335443) (lf 5839151171) (lf 3293449) (lf 810742494819418156)) (node (lf 14429659287) (lf 69825364451415) (lf 3375481) (lf 119852807700534)) (node (lf 1400875) (lf 614443) (lf 119855827861558) (lf 1035941172449427534)) (node (lf 33538661785629) (lf 1859795) (lf 963869282075574300) (lf 124804636573718))) (node (node (lf 1368199) (lf 118761350267028) (lf 3522863) (lf 98959939239982)) (node (lf 119857170497674) (lf 123710025179345) (lf 3473791) (lf 1135032458745249846)) (node (lf 129753983254668) (lf 8389500973) (lf 117656670683222) (lf 117656200872022)) (node (lf 127008023109831) (lf 2007221) (lf 138546787041308) (lf 1044959919260631078))) (node (node (lf 9597722763) (lf 1777753) (lf 3424599) (lf 8456192046)) (node (lf 1237135) (lf 9003074085041039229124) (lf 125351036682245) (lf 1026940568519524410)) (node (lf 33538930286629) (lf 7449927759) (lf 138547525812344) (lf 119855224127578)) (node (lf 14698537163) (lf 1024123) (lf 1135020364117164060) (lf 122052099407904))) (node (node (lf 5436219409) (lf 1126021967331868874) (lf 3424615) (lf 8456699950)) (node (lf 99517413531813) (lf 62129454243881) (lf 1026915281966759980) (lf 1135033558256894010)) (node (lf 66524279136297) (lf 958563) (lf 1135001672419213340) (lf 125352782266468)) (node (lf 8781650092566125297862) (lf 2072801) (lf 123153758814236) (lf 8781650092566125297862)))) (node (node (node (lf 172037) (lf 1794259) (lf 3178773) (lf 94566053527596)) (node (lf 5972893719) (lf 123710025195727) (lf 3187075) (lf 981902372551442486)) (node (lf 3959775267) (lf 1941707) (lf 8926511158) (lf 1135020364251758670)) (node (lf 5570650179) (lf 2007157) (lf 1080962874132037660) (lf 6644170784))) (node (node (lf 1187973) (lf 134154915709076) (lf 3522871) (lf 119852807667758)) (node (lf 1946378261) (lf 827491) (lf 94567060045852) (lf 1135039055815114806)) (node (lf 62125695688721) (lf 16980484325) (lf 123154228822112) (lf 1008926171754922074)) (node (lf 5973352521) (lf 8121147447) (lf 119852807700508) (lf 127558583386172))) (node (node (lf 9887652997285959254020) (lf 12691792317210438467608) (lf 3473755) (lf 1026940568519524398)) (node (lf 1297089471455658008) (lf 9003074083391570215076) (lf 131950321729564) (lf 1135026961187029050)) (node (lf 93091568025198314593337364) (lf 7449731119) (lf 138546921832453) (lf 1035951067651424352)) (node (lf 15906513037) (lf 2072827) (lf 117655797940252) (lf 15906513037))) (node (node (lf 1812127763) (lf 9224371956382669815962) (lf 3441003) (lf 1035926877187293236)) (node (lf 30239724199971) (lf 66527500738601) (lf 94566926499884) (lf 131949851967546)) (node (lf 33539064422427) (lf 974899) (lf 3892690972) (lf 126452293894246)) (node (lf 62128917192783) (lf 3195139) (lf 125352782102556) (lf 62128917192783))))) (node (node (node (node (lf 1204357) (lf 15101206729) (lf 3416479) (lf 131949851967516)) (node (lf 14161191059) (lf 191321466421276) (lf 3457393) (lf 981883682867068980)) (node (lf 3288670247) (lf 1080992019110232232) (lf 138547391594542) (lf 9298122896727891165262)) (node (lf 11585104749883086422042) (lf 2007267) (lf 126450682675228) (lf 138546921832568))) (node (node (lf 1351813) (lf 14430134419) (lf 3178785) (lf 981879284820557868)) (node (lf 1269787) (lf 122610245099727) (lf 3441021) (lf 1080983764853276726)) (node (lf 33538393350181) (lf 1663147) (lf 125353251864634) (lf 9298140915524447191126)) (node (lf 1614019) (lf 8389566517) (lf 113254932594716) (lf 127558583386144))) (node (node (lf 1384601) (lf 103367511432038939215151174) (lf 3473723) (lf 117653516009518)) (node (lf 2214830093) (lf 1892579) (lf 3892543493) (lf 1135020364117164090)) (node (lf 3959857203) (lf 1941677) (lf 125352782102535) (lf 1035947769116541018)) (node (lf 15638143177) (lf 7986798647) (lf 8053538844) (lf 76969840738316))) (node (node (lf 9961593089371192508422) (lf 6376087635) (lf 3490145) (lf 123153356161070)) (node (lf 1351717) (lf 9076870068535266394310) (lf 8455946245) (lf 123153758814266)) (node (lf 1098977826827436180) (lf 62129722695761) (lf 94561624227868) (lf 123153759010912)) (node (lf 129755929673868) (lf 139105000128748) (lf 1080983764853276700) (lf 129755929673868)))) (node (node (node (lf 1204363) (lf 8855446076609906933904) (lf 3178761) (lf 94561892679724)) (node (lf 12147957909) (lf 69825498701911) (lf 3473779) (lf 9298239976024551850036)) (node (lf 11342766245) (lf 909411) (lf 1080962875541815348) (lf 981897976518230094)) (node (lf 33539064438813) (lf 2023635) (lf 8456093724) (lf 81370504495124))) (node (node (lf 319495) (lf 14564237461) (lf 3457325) (lf 1035922480751755308)) (node (lf 10404368996933625331722) (lf 6510288977) (lf 3383707) (lf 123153356161078)) (node (lf 129753983303844) (lf 7584194605) (lf 113258154016773) (lf 1080981566367072342)) (node (lf 56630151028807) (lf 16980549813) (lf 125351036895260) (lf 124805710282790))) (node (node (lf 1138699) (lf 8191327264458147414166) (lf 3342661) (lf 131948912001070)) (node (lf 4093878285) (lf 107598678076773038304280644) (lf 119855693643804) (lf 1135024762163740730)) (node (lf 12148170899) (lf 7584211023) (lf 126452293746695) (lf 9298239996915272777818)) (node (lf 1663171) (lf 13872496543863466164312) (lf 981897974504865820) (lf 81367887249428))) (node (node (lf 2214731791) (lf 6107521051) (lf 3457381) (lf 126452293746734)) (node (lf 99517413499043) (lf 66527500755045) (lf 810742499852582956) (lf 125352782102586)) (node (lf 11437512780695877238806) (lf 13577312604388730732592) (lf 1026915279751708700) (lf 1080989262948466788)) (node (lf 100949364644900102929465414) (lf 1720444884832075870) (lf 1026943867054456860) (lf 100949364644900102929465414)))) (node (node (node (lf 1597587) (lf 5839151123) (lf 3244301) (lf 9297969755648862617644)) (node (lf 14429642899) (lf 69825364451407) (lf 3408249) (lf 138546787074102)) (node (lf 3154485291) (lf 109412288176133264657432618) (lf 131950321729590) (lf 1080977168320561230)) (node (lf 68723570810925) (lf 1859763) (lf 981883680853491740) (lf 124804905009178))) (node (node (lf 1630343) (lf 134154915823764) (lf 3309873) (lf 1135006070465789998)) (node (lf 18143888236565) (lf 15101321433) (lf 3506559) (lf 125352782102582)) (node (lf 11142328842871013457934) (lf 16175177957) (lf 117656200593415) (lf 1135024762298269782)) (node (lf 8486430125394151096454) (lf 8523817079) (lf 8456159260) (lf 127558583386160))) (node (node (lf 10403029131) (lf 66526963769431) (lf 3277145) (lf 1135020364117164078)) (node (lf 1826967) (lf 9003074085041039229092) (lf 125353251864604) (lf 1035947767908483130)) (node (lf 33538930286613) (lf 7449927727) (lf 8456699909) (lf 1135026961321525338)) (node (lf 14698504387) (lf 1040507) (lf 113258154016796) (lf 90163980402724))) (node (node (lf 9731956877) (lf 1126021967331868826) (lf 3457383) (lf 138546921832494)) (node (lf 125906229502117) (lf 66527500755017) (lf 94566926450732) (lf 126452293746746)) (node (lf 66524279136281) (lf 958547) (lf 94566456066076) (lf 1135032458879664228)) (node (lf 8781650092566125297806) (lf 1974497) (lf 1080989262411497500) (lf 8781650092566125297806)))) (node (node (node (lf 303109) (lf 1728707) (lf 3162391) (lf 1135001672419328044)) (node (lf 3825475609) (lf 15101321435) (lf 3219847) (lf 117655797940278)) (node (lf 3959775243) (lf 1941675) (lf 119855693643834) (lf 8265123247394833252438)) (node (lf 13356277955) (lf 8389599349) (lf 98964099989532) (lf 6644269088))) (node (node (lf 1253509) (lf 1761367) (lf 3309881) (lf 131948911968302)) (node (lf 1946378253) (lf 843875) (lf 9060073500) (lf 138546787582006)) (node (lf 62125695672337) (lf 1941733) (lf 1080989263820882020) (lf 8855464095949909688410)) (node (lf 13490512069) (lf 8523800679) (lf 123151745237020) (lf 666609712812425228))) (node (node (lf 11610988683) (lf 15101272279) (lf 3539291) (lf 119854821228590)) (node (lf 1297089471455658000) (lf 57731273252903) (lf 8926461980) (lf 119855223881786)) (node (lf 93091568007182266614972436) (lf 16175194343) (lf 138547391611004) (lf 1035951068054077536)) (node (lf 129756332376260) (lf 2056411) (lf 117656200593436) (lf 129756332376260))) (node (node (lf 5570256915) (lf 8389402715) (lf 3457387) (lf 1080962874132086836)) (node (lf 56628540203047) (lf 66528037642281) (lf 8925921326) (lf 138546787582010)) (node (lf 11585104750433446281258) (lf 811059) (lf 117653515911196) (lf 1135033558391292006)) (node (lf 62127843434513) (lf 3227907) (lf 1135033558256893980) (lf 62127843434513))))) (node (node (node (node (lf 1335429) (lf 16174948553) (lf 3514795) (lf 138546787581980)) (node (lf 1220629) (lf 191323345518620) (lf 3482023) (lf 9298140896832749518900)) (node (lf 3825541159) (lf 1080992018976014504) (lf 138547525812270) (lf 963883578411368526)) (node (lf 33539064504365) (lf 2007251) (lf 131948911902748) (lf 76972457984012))) (node (node (lf 1613957) (lf 14698569923) (lf 3211553) (lf 9298140892434703007788)) (node (lf 50031738724379) (lf 14967070935) (lf 3473789) (lf 1135026961187029046)) (node (lf 90673421238059478307651620) (lf 9224444023323630321834) (lf 131950321729594) (lf 981902374967394390)) (node (lf 15369543875) (lf 7852564533) (lf 117653515976732) (lf 1022408385884373028))) (node (node (lf 1646745) (lf 103367511432038389123694614) (lf 3522875) (lf 119852807700526)) (node (lf 4093911069) (lf 1859779) (lf 3892543495) (lf 981902372551442490)) (node (lf 3959873587) (lf 1957999) (lf 125353386295396) (lf 9298194960918998990938)) (node (lf 1663051) (lf 7986667575) (lf 138546787074076) (lf 999876089398919180))) (node (node (lf 13892722831) (lf 6376087627) (lf 3375461) (lf 1135030259721961518)) (node (lf 55528894341157) (lf 9076870067985174806694) (lf 8926511132) (lf 1035953265466703930)) (node (lf 31339772698647) (lf 13577312605488510992464) (lf 94561892663324) (lf 1135030259856408672)) (node (lf 129756332327052) (lf 14093884496544902529118) (lf 119854821228572) (lf 129756332327052)))) (node (node (node (lf 1335435) (lf 1728595) (lf 3227913) (lf 1135001672419229740)) (node (lf 810731505810817156) (lf 69825498701903) (lf 3539315) (lf 1135006070466347060)) (node (lf 15637749927) (lf 909355) (lf 98964972961844) (lf 9298140911126400680014)) (node (lf 68723570860077) (lf 2023603) (lf 98959670804508) (lf 1022407285298987028))) (node (node (lf 1171591) (lf 16443449493) (lf 3522861) (lf 1135001672419835948)) (node (lf 14698111123) (lf 6510288929) (lf 3408255) (lf 1135030259721961526)) (node (lf 129753983303820) (lf 8389501029) (lf 113258154016775) (lf 1080981566769725526)) (node (lf 56630687899719) (lf 2007269) (lf 131948911968284) (lf 124805710315558))) (node (node (lf 1812062219) (lf 9076798002144061571222) (lf 3457359) (lf 8053538862)) (node (lf 1269911) (lf 107598678076773038304280612) (lf 119852807454727) (lf 117656200593466)) (node (lf 1482805) (lf 7584210991) (lf 131950321844336) (lf 1080983765792981082)) (node (lf 1794251) (lf 13872496543863466164280) (lf 1080977167783411740) (lf 8560027921910960783380))) (node (node (lf 5435957261) (lf 50033349713947) (lf 3359079) (lf 1135039055815114798)) (node (lf 125905692565667) (lf 57731273498697) (lf 94566925910060) (lf 1080990361923141690)) (node (lf 31339772813337) (lf 1085498367919587536) (lf 1080958476085461020) (lf 1080989263351119972)) (node (lf 100949364644899552838074382) (lf 14093884496544902529118) (lf 123153356161052) (lf 100949364644899552838074382)))) (node (node (node (lf 7158066364012550996100) (lf 12470404365078690807826) (lf 3162383) (lf 810742499382820908)) (node (lf 1677910037) (lf 69825364418639) (lf 3424633) (lf 1080977167783411766)) (node (lf 3959791659) (lf 1958125) (lf 138547391594550) (lf 1135020364117508174)) (node (lf 68723570810909) (lf 1728691) (lf 1008905279020367900) (lf 90166597550112))) (node (node (lf 204817) (lf 1098997070428668052) (lf 3424565) (lf 98964502642734)) (node (lf 33537319477275) (lf 15101272273) (lf 3539327) (lf 1135033558256894006)) (node (lf 11142328842320922066958) (lf 1974509) (lf 119855828107354) (lf 1008926171352268890)) (node (lf 8486466154191170060422) (lf 8121147495) (lf 113254932627484) (lf 15234203704))) (node (node (lf 11476770955) (lf 66526426882121) (lf 3391835) (lf 981902372551442478)) (node (lf 122056126677134) (lf 8707908163813707907236) (lf 125351036682247) (lf 1080983764853276730)) (node (lf 31339638464533) (lf 8523735119) (lf 8926511224) (lf 1026943868396666976)) (node (lf 14698504331) (lf 1007707) (lf 981902372551442460) (lf 90163980468260))) (node (node (lf 14026940559) (lf 1126021967331803290) (lf 3539303) (lf 1135006070465806388)) (node (lf 6641602578041397330052) (lf 66528037642341) (lf 1135001673023848492) (lf 131949449314362)) (node (lf 66524279119897) (lf 958515) (lf 98959536537628) (lf 1080990362862747750)) (node (lf 1712209) (lf 16913400032) (lf 125352379449372) (lf 1712209)))) (node (node (node (lf 565253) (lf 1728659) (lf 3293463) (lf 94566456180780)) (node (lf 5973155865) (lf 123710025162959) (lf 3375485) (lf 1135024762163740726)) (node (lf 11611234467) (lf 1958091) (lf 119855827861562) (lf 8486484176279750525014)) (node (lf 14161600707) (lf 8121131109) (lf 1135006070465789980) (lf 15234203680))) (node (node (lf 1384581) (lf 48934106587207) (lf 3359035) (lf 8053506094)) (node (lf 4093878299) (lf 811075) (lf 98959536390149) (lf 8456699958)) (node (lf 11216124826914660876304) (lf 15906676909) (lf 125353252028516) (lf 1026940569861783642)) (node (lf 14027399367) (lf 8523800663) (lf 125351036928028) (lf 666609714691473420))) (node (node (lf 11611021453) (lf 123709622509721) (lf 3178845) (lf 1135026961187029038)) (node (lf 2617548835) (lf 108203214782563847118798918) (lf 9060679708) (lf 1035951066443415610)) (node (lf 99517816152213) (lf 16175194319) (lf 138547525828732) (lf 1080987063925211232)) (node (lf 114362766885004) (lf 2072701) (lf 1008926169741606940) (lf 114362766885004))) (node (node (lf 10134659219) (lf 6510305309) (lf 3285391) (lf 1135006070465839156)) (node (lf 88859811084653856798556166) (lf 132506789404901) (lf 8925954094) (lf 8456699962)) (node (lf 11585104750433446281242) (lf 679987) (lf 119852807602204) (lf 1135039055815180400)) (node (lf 15101206735) (lf 3260675) (lf 126452293746716) (lf 15101206735))))) (node (node (node (node (lf 1138823) (lf 16175079633) (lf 3547567) (lf 8456699932)) (node (lf 10182836931262867980292) (lf 1826911) (lf 3359091) (lf 1008905280631341108)) (node (lf 3825606697) (lf 909421) (lf 8926511150) (lf 8486484171881704013902)) (node (lf 33539064504349) (lf 2007219) (lf 8053440540) (lf 124804099702798))) (node (node (lf 122887) (lf 14564352149) (lf 3309861) (lf 1008900882584829996)) (node (lf 50031738707987) (lf 14967070927) (lf 3539325) (lf 119855223881782)) (node (lf 90673421238059478307651596) (lf 7584194661) (lf 138547391594554) (lf 1008923972329013334)) (node (lf 1646789) (lf 16980549861) (lf 119852807667740) (lf 124805576097828))) (node (node (lf 1646761) (lf 122610110882003) (lf 3350935) (lf 123151745237038)) (node (lf 1946329101) (lf 1859747) (lf 9060171804) (lf 1035945568885194810)) (node (lf 3691405347) (lf 7584211047) (lf 126452293746693) (lf 1035947769519194202)) (node (lf 6107553867) (lf 16577781975) (lf 8456192028) (lf 693635708623208468))) (node (node (lf 13892706443) (lf 6376087579) (lf 3391845) (lf 1135032458745249838)) (node (lf 88255274378863047984037892) (lf 1908841) (lf 8455946247) (lf 1080989262411497530)) (node (lf 11437512781245968695334) (lf 13577312605488510992432) (lf 981879282806915100) (lf 9298194966416557129828)) (node (lf 1695823) (lf 1720444884832141422) (lf 1135026961187029020) (lf 1695823)))) (node (node (node (lf 1597579) (lf 6107619411) (lf 3260681) (lf 94566456082476)) (node (lf 10256777027746147745798) (lf 52232909938767) (lf 3252619) (lf 1135006070600597556)) (node (lf 15637749925) (lf 811051) (lf 98964973010996) (lf 1008919574282502222)) (node (lf 68723570860061) (lf 2056371) (lf 98959939239964) (lf 124804502355988))) (node (node (lf 1237127) (lf 134154915823812) (lf 3457327) (lf 1135001672554086444)) (node (lf 14698111115) (lf 12986944728738332016672) (lf 3441023) (lf 123153758814262)) (node (lf 1062944631225090188) (lf 7315693613) (lf 117656200593413) (lf 1135024762164019286)) (node (lf 56630687948871) (lf 16443547829) (lf 8053506076) (lf 1022425978204897318))) (node (node (lf 5033385995) (lf 9076798002144061472918) (lf 3227987) (lf 138546787074094)) (node (lf 1826971) (lf 107598678076771388835266596) (lf 119855827861532) (lf 1008926169741606970)) (node (lf 33538930286643) (lf 8523735143) (lf 138547391594616) (lf 1135026961187274842)) (node (lf 1663115) (lf 13872496543863466033208) (lf 113257751363612) (lf 84666422132762))) (node (node (lf 3288604689) (lf 104576584825607806998102042) (lf 3408231) (lf 138546787581998)) (node (lf 125906229436579) (lf 66528037642343) (lf 94566925942828) (lf 126451891093562)) (node (lf 66524279136309) (lf 974965) (lf 94566053412892) (lf 1135032458745413732)) (node (lf 114912858267791) (lf 2072817) (lf 1135030259721961500) (lf 114912858267791)))) (node (node (node (lf 106501) (lf 1761491) (lf 3244303) (lf 981879282807029804)) (node (lf 2214797335) (lf 123710025195735) (lf 3449251) (lf 1135020364117164086)) (node (lf 3959808043) (lf 1941731) (lf 138547525812278) (lf 113258154360910)) (node (lf 68723570745373) (lf 9224480056518695862450) (lf 1026919677798285340) (lf 124805710135328))) (node (node (lf 79791760605869320014184452) (lf 134154513055892) (lf 3424567) (lf 117653515976750)) (node (lf 2214830107) (lf 123709958062288) (lf 94566925828124) (lf 126452293746742)) (node (lf 62125695688749) (lf 16175177901) (lf 119855828156506) (lf 9298167939321234718810)) (node (lf 5973286981) (lf 8121147479) (lf 117653516009500) (lf 124807857881148))) (node (node (lf 13624254603) (lf 66526426882073) (lf 3440987) (lf 1135024762163740718)) (node (lf 1297054836503805968) (lf 9003056068993060733092) (lf 125353386082332) (lf 119854821228602)) (node (lf 93091568025198314593337380) (lf 8523735087) (lf 8456699911) (lf 1026943868799320160)) (node (lf 14027366541) (lf 1007675) (lf 1026938369496236060) (lf 91263492096038))) (node (node (lf 1543675923) (lf 1126020317460381850) (lf 3391851) (lf 981883680853540916)) (node (lf 8412526037914533249156) (lf 66527500738633) (lf 1135001673158066220) (lf 1135039055815114810)) (node (lf 11511025036863824265240) (lf 974947) (lf 3624255516) (lf 1135033558257041510)) (node (lf 62127843434569) (lf 3162371) (lf 1135032458745249820) (lf 62127843434569)))) (node (node (node (lf 1155205) (lf 14698602707) (lf 3244315) (lf 9298086849239174463532)) (node (lf 10268893333) (lf 15101321431) (lf 3391869) (lf 1008926169741606966)) (node (lf 11611234443) (lf 1859787) (lf 123154228576314) (lf 8855419057754612645974)) (node (lf 1613893) (lf 8121131061) (lf 98964502642716) (lf 107758783856672))) (node (node (lf 1646725) (lf 48934106587159) (lf 3391803) (lf 138546787041326)) (node (lf 33537319477269) (lf 811043) (lf 98959536390151) (lf 138546921832502)) (node (lf 1466419) (lf 2072813) (lf 125352782102533) (lf 9298185953719744233562)) (node (lf 15638012103) (lf 8523800631) (lf 126450682773532) (lf 693631310576697356))) (node (node (lf 774698310208405636) (lf 1008925627905540248) (lf 3244381) (lf 119855223881774)) (node (lf 12013854883) (lf 108203214782563847118798886) (lf 138546786828293) (lf 123153356161082)) (node (lf 134152566751396) (lf 16040911055) (lf 94561087356956) (lf 9298240000213807661152)) (node (lf 1062963874826322060) (lf 8389566525) (lf 1026940568519524380) (lf 1062963874826322060))) (node (node (lf 10403094675) (lf 8389353501) (lf 3375473) (lf 98964502691892)) (node (lf 92370185240710) (lf 1080992019110461640) (lf 125353251864622) (lf 138546921832506)) (node (lf 11585104750433446215706) (lf 111830139851395718072385586) (lf 123151745138716) (lf 131949852033136)) (node (lf 16174948559) (lf 3293443) (lf 131949449314332) (lf 16174948559))))))
set_option maxRecDepth 524288 in
private def p12706 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xac43314845908a12c2426c3ad10970ac43f9483f81e60cf409543df85020ca41ef883e8903119c2404835906a12ba420c493079920fe42083e087bf20fc1d883de907f20fc2ba484985ea023a420c39b0b0d0f7e42083de8927119c24943df87be09ec19483490afa16042c38219039a0bd41d98271050e0f9425884af08c2113c1b282ab079520a6235882890832104423c0f3067a1f9a422c46106cd210e1d1818907c121062bc818d0abd20fe0c48578907b06a411b4805867a201221cc80106c905ae40d80fb08ea10e40b541e580d6035a0eec1e50632077212fc2b504bd20ee0ae808c86f7052c00a437786ee0dec41cc7fd106f1f840bd4835889e0f32419c3b1049e08d2418c3b9076e1a723abc76305d61d5a110c221049904ce08b8132905f0474192482d889e12ba415c35707c920a607182cc904f0d7c1e381b105c520960c481a0903f0ed42444813831e06242cc448d875e1232407c1fd039207c61af81f0900b03cc169468b828a05f233dc67b0d16061c37b467b832a063c33d47db834608ba30ec0f3067a0b62075c0eb025512ae0e6827083e306c40f842b1839a0cec0d4848b0562076a250c2e7086709441e5443188620f820e1c219091610cc0d481c304be028411b449b842e08ba086c10d01fd12661ce808e892f0f2c24ac4490921123e1ce82eb079910ce19d8432891b03cc0af448b8432121e0d4822e890b06a410b825b075a08ba241c1fd039211f619d880e88f70cec1d6843383520b4209ec037086604f223cc21f04e1115612983ca885f045c0c1440587a6115216ec3c110250b2e15d882483430f5c2174077805201da07ec2bb0c3903a619b813081cf0f4c202408f85720b2a043c2bb05b9006e00d80e880b3006c073401d803a068200bc01700b10186014808e804f009c030402b805603f200cc019010d11b61eb87da87d30f4c1f442df85760b7a233c4a108cd102e255840a889312ac23643fd88fa0ff210ac48f04290fee24783fa8873112421c442d889210b2234c48508f511862428482889f125c24a4435892e10d2225c49708d1111e223844a88671184219442988c210a2213c461084d0fe624d83f884471264111437f891a0dfa208c48b06fd102e243837e862711e41894215889e085201bc411006d100620580368003100400043fd87fa00021ffc3ff00010fee1fd800087f30fe4000417f86ae0f4c052811702fd05ee1eb817a83070f5c0c1417d87ae05f20c0c3d7030109be1ea826e859b0ae416642cf85720b3a386c1ff103d0f6619a870c86030f64180410b8582042a041c03301051f961aa880480ff008403f40ff806203fa080c031020106d601981b4836700cc0d9427587b609d2139c3db04e509e61ed827884e30f6c138427787b609da070c2c701c10236010808c80d300b403442e585860b92169c2c105a50b5e16082d685c70b0c17140f5804603d207bc02301ed0fde1e887e485ab0b0416a42d985820b62111c3f7000108861108223002920961a782de824b0cbc0728124904700cc125482186ae0d3c334481f86ba07240f9440987a2102240ec7d908c9206e15d8353078603ec16f481986ae0de61e883788fbf0e8419683e187a20f82215c48508551c3600f8025040e0792217c1170fbd0de61f0842f06f11136242844c887b0a441f24409881210f2381c3d7022e05ea229c497041a114a235c48508d5018e01380628c3b0d3c16e440d891e103401b441b8932106a30ac6150312187203bc077011d15160a181450ce910de24b84368913125c229c48906fd105624c84148463114c118872288a70a4414a870c888711cc2214249806e092422942398a821514024423185261c0a0cec231070a08e20cdc19d033608ba222c4450892116a3fdc3d70809114624b845088ab0d2414883bd08a912a6224844488e7121423943e787ae1fea1bcc4a9087a0f4c1f3837902f5205e3fb849c902b0eec1a783e4902706bc16e48118392076a21dc4610875118e12d8462893f0d241f2447b88f60c4a201c403093d1026204849d07c1203e0d481da88c7085c1264405877e0fa21c5c40508c5093e10d821d0029092e127838b049520361ab880b87a60efc1f3447787a60eec1a783e68217043408582d288ab11dc1f241cf894211520e5c1cf039600523f7c7ef08a9202623884ae900f0b141638014900b0ef414a83e49007127c250848090031f6423f47ff86921ff61e983e6886310bc2544407880e10c2238c49708e10fb625783e482ff05fc1f647fb828a05ea3fcc117028a060a1f2c3d307c910be255849c881f1214217424988fa103a041c19b036502060418081072d091e1238249072d01fe03f808c8fd30734192405f803e017a14cc21907b60a643f440ad815a02bc00a47f7895610f23fac3d3028a0efc0c187e107cd1fce0e687f187b6086413847ef880612b23f1c3db0fc505fe3f0817e85a30b0416847ed84321fae1ed81cd04ed0a8e1ed82a28fd3074413847e7858206a416c47e587460cc40c983e08fc7086413b43eb87a60fa41f5836f060e0f823f0c4ad087f128421f42a3843e074415182708fbf050c0bd43e387b20f8a181c3d907520cfc1f141c183820c0a3eec3d306ae044c1f38477862612b425084768fb705140c047d9895612a2180c3a907c50bfe17f80470601) (ReplayFast.packedGroup 6 0xfa617284ad087e0ff41b0887d0d160fa22bfc0a50f1d15b61a182248ad30f4c05e831a84e7088c211803510fe1e62136c56904e6122c0c7885907360ee42b688130b0a17bc2f183990be60ae4196826c8ad309cc2ee83f307720e6c2458189031e21642b48595073217ac15c832d0afe09b60a283d710e60c6c258826d095d177613983f30916063c2ee857f0bdf220418d4273860617bc3af830304e61d2c30080a5063619b2139c303043219b418d829b04e517be181873707e617bc18180a50cc90cbe1dc814507ae0f4c439831b031612c425785f705720e74197826d891209b4417473786060fcc39b87ed0146199618d866490b306342454453889e114a091c39d05ca12b421f84b106920cac091482f87ae0d5c08b846888a70ae41ce8453083918361cf861c821b20bc08641238246123a20ec439075e067c128822e875f0e7442c40dd828a060c1d781150c190126045804880ef107403b402b81ba00aa440c0a30fd91a2e02c868a90f7086408a81cd01b5020e12683c7010508d610b825b049609341c083c7010608d2245c3b907360cfa214c2ef05b901660518274805710a4213802b09160162139c0a304e520e608a888087d31a1431283e90e95194e1ab8652867f051419f83e1107221ea440c34906ed21fe08a8349026e0ddc0c585888ca70d54329448d8c4a0eac2f3407380e603521bdc48d06f620fa43ec613030e15c21fec3ab07fa167218dc3570635203e14e880e828f0afc0a3840a90d70f2c1b2825110d521ee19f84309073127418687f707cd120617a848087870d241e1412385ea048a1f4c87b05c902660e68099070a09c21d5c18b091d09de1d5809881b705141388277050e028c41c83e881b304541bb403581b200d406d444385de0ebc221881a89270bd4249843890731f840c147b38766127a208c7ef08790fb609b87b287a70d5c08b883884cb0f4c208848904ca0fb243dc4ad087e0ff21acc1c706b107560e981d504e120660c681150662206243cc32708d121de011802102c504360d883c706be043243ac2fd104d0d761ae81ff06d90c2e1e9830a90e70d5c3fe475b8fb20b923abc7570eb50dfe1a4832908610c2e185837f091212a4257884e86170c3c1854871804a008c16c486f85760d440e38468903f0aec40f431f863e0e5a436c1fd056d21ae0fa82b686b30d642344869868e0bbc1da82de90cf16e410f85b690cb0bbc1da83cc84eb0a6c13a486380a602c2056c27503a602b2424c32705ea0d92240c43909020d920f9c1c903e5002e011801f00151fa619a87e8908f071c13741f383fa07ca422c2f50eed056e071815a90530ee42d9431d864e0bd421c848106cd0c5618a831d03b50b4617380e305a5070617787688217042c16981c105b103d616c82d101e9089617a839d064e0b942588829025503ae08e80ea824711ac23082cd02460d9a0eac1d50029074e11281d304e103e60a28117095a03e421f8182904b0bd4405c83505c91fe61a4832705ca0bd442243a585d6206a14bc3a505ea187210fc21f052d108617a87e682ab0c9c174815508411f9e30e842d905a0b92092c193022604dc1fb8125085a129a218c4310ff91e26421881710491086174881a87fb050c0c2884681f312c42578469086e1224027816700f609b40cc80f907fa1084055461d82de0ee41e643c38652202a1bbc3bf0fcd0c961d9832483cb026c0f2416b878605aa185c30b06ed070e1d681c2891f0514423448b876a123a001c089000505de0e8817688730c9c42442dd86a20b72165c3ad091502561dd82ca80ef025403b40fd877603f21d7c3d70ff10146028878880e701cc21c41bb875e1872041c1bb01051f9e3f383e69067052c419480b8862202a19fc307061220e2094c1cd02510b5e1d682d681330cfc1f14029805202642064855866e0db2419c14900291e9e19c8854826304c40ed478f830e05f22c1c05300bd11e61948842864b0e6c42d431b822e1fd2098c34300be0772094c2a508f1015e19d8582801704a418d81308007002c0048003002220ca02ac05500ae0c923c6c5bd0b2e06242fb478980e6017a21dc39b07c105de1538270806f00dc21d817680d3003c0344467809a009a0aac2cd08ce11ba097c023003e04ba05fc0bf0f1e05443c640bf82a605543d340b3816602fc05a878881671e3c059879290c30d0442fc38307c510e6028806885c70c9c21c4097813e0b8a030c09700c12016037813c80cb01940f9410f85820b1c08780f685cb0d241d987fc84b30ebc402424984920962171c07d01190436172810d05c50b4616c810f05a12176050807e90930e744244275839a09d20f8c1c903fe07c2243c3ad090d216e21883e485bb0aec16e44498892127221ec3bd0879216617a83ca90af05441664855874e0f8a429c19f011d2146257844f07950dee08e811f06f51f9e25484b50ff9160e1d687e689570d6c2c14297852e12aa249c493079512561e58495010d213e3fe830d02f510462348410908f04540bd466185ce11ea21cc34907660bd421c87fc87bf07f440842b187be0ac43ef818f04fe191c322863185361fca305c4b108d60b34071815e85630ac40cb8195031e18c4324860b07330ec442342b187be0ca41f0827f07320e6c32d8219039a0ac4138829b0cc10ac610c81cd04e2)) (q (ReplayFast.packedGroup 6 0x1fcc16080f9048e0b2a08cc21902ed04361ed87e8816b02d40f240f9909a070a06ec39d0c15036e17e847a81570bac3b6408588ae116c24484a9061e060203dc33910e1013e17e82d480930bd42fc401d828a1c0a00dc29d10d9005e1a581f9109100061dc83030002005c024801b0092007400b8001060612b421f848d04fa15c4027832f0b11013e18184ad087e007400b80010092123413e857108f60b9c258846108e6013c1ab881b0bf60bf403d832b10fe0d9a024c01700020c0c1dc804905ca1ff43fd88730ca62084143828b0cda07c432b4049802e0c0c00e84ad087e220406e403586920d9200ec14507720c0c0008017006a013c18d83d3017a05141dc83030002005c01a801d010a006c257804f07ae0e7415c8489063609a42f34035802e000418183b907b600d417287fd0ff621cc1a2865310420a2c33681d10586195c19b810c806b0f5c0a284af01560e741dc82b9091208340e68343095a10fc258846b002e0c0c3f680a301b60c6c0be8111061216242818505030e0894024866d025a04ac02e80e301e20b3401a82eb06b619a2055c01d002e0c0c1dc81450bee15a433340858e7e09f42fb407b8e9609f4300407785520fd2027c589005709f432e401d8056007400b830307720e64024c1450c6615a42ce402b802e000418183b905ca1ff43fd88730cda194c410828b05fa209c32b401d873e12bc22786610c39006e3fd88730512197200bc48b10b2063c00b802b0ace0734245818f10b20ee410c80db022e157a00bc01d0432006c00b848b031e0e6c1dc8343039a1fcc1cc80db050e044418481170ff604bc258846b0b0a04ac09680e301e201742c084bb059a00d417584aa803b006c00b848b031e0e6c00083b906860e6400e802b0bbe0ae4196857d10e612c42358473105e0e940e285e106b6013c0ff8049051a172a027c36d03b60b9c42940498916063c2be831b07ae051415c839b077221cc257848900f60cb4258882f009e0664259838b089e103c1ab84c9099a005c42c800103ea03e40558173083e085422a82f905ee0f24157840d100a01ac099403587620b3416782e7033e215411b8205009100ae13d8000803b09ec2f1401b800209ec245818f0312164c0e683b90432036c08b857480330eb423d81a905ce10cc1174017877200041cd801705ca12bc227827b091606240c7801907320ee4245818f000209ec00b85df0432073406d81170b0100662c985970596128423d401785ca12bc22782e305560eba000c30304da0d8400083f4800707ec0f5400184da0b94256840306920c0c1dc81450056000c03b839b07860ca4421818f010a02a4053817904d2099c132811907320afc15e82b90242134426984d509ae0fe400083ff07f6088c2128447084e104c20c8035003a006c00b80190f421e7c3ca87850f160acc078805d0452016208cc2bf057a0ae425e84bf0f1a0fe400081a9084a111c01a801d0f3d021603b839b04da0f0c0c78145077200ac19482e5095a100c4218003087e12c423584af06060f5c18d8183061e122404283b108a60e642c04085841e083425e84bf0b22046412d84870f1901de001802b04da0c0c03b84e109be02142ce815902330b94257844f096211ac1dc814507ae0ae41ce87f9104a0b8c21c83af091201c40b98171036e083c124408585ca12bc227839f052e187433085f680ef0b94256843f096211ac2578303077205141eb80a50afe0c6c31983b108a601da02cc3b1045e08cc0d38048800709b417284ad080612bc22784b108c211ac1a483b9028a0f5c02c839b078621641948843031e12dc25c85610762114c2b5833b035211ec02b82e701de0d941e581f504a2076c00181ca80b300ac13682e509620d2418183d700b215c408a832b02461fd42fb80a9014e021423481c709061742042c30309be138413682bd057e09ca02cc2e5095a10fc0e784b108c211ac2578303077205141eb80a5075615fc0c1861306120c441d884f709ea0d242298629067606a423d805707be0b9c077861f06ca0a4c0fa826f03b608340e58089046d00ae13682e5095a100c258846b095e0ee40a283d700560e6c1e183291086063c02c80850b26133c26583b108a6177c0dd81a506f50216440826d005601641cd83c3031e0ca417284ad0806210c21f84b108d612bc1dc814507ae060c187811b0232122404283b108a6087c1cc82830bae134426a845f042608441fd4085897a12fc141845d043e16441098211044501661cd83c3031e0ca417284ad0806210c42c84b108d612bc1dc814507ae15842b383b108a6212c2b5402b84da0b94257844f096211ac18183b900560ec402c80850bce086420e8159873217da042c3030772051404280a30fda197405e83d2810b0164136802b06060c6c32e82e506360ec4257844f096211ac18183b90432107403bc3990ccd01661368303077201642f3887b0ae1016601583b105ca12b421f84af089e12c4235830307720eac3128219083a212c314402b85ca12b421f830307fa0fa402c839f05ca12bc21b8145077205bc0b38169089e0a5c21a861d079e0b9c17d82510056179c2fb8219075a0cf411982d3010a056a015c4af089e0f3c21a818707a6055c1858159005608fc03b405986060fa417284ad087e05143428059030604442b6884d0d11) (q (ReplayFast.packedGroup 6 0x55c089415b822e09b20abc01f004603a40ad84ec822703440ad851281a3008c068850100ae14ec1d088190a490346068811309fe13f427d83a102ad044e198812106ae044c1ec816102ca05ae0c6827282cb147c13d851a82c300940e6404f8666008c012804e82b7007c011815b000213bc074852482b7007c011817901d213ca0acc4f500ea13c20abc3bf034d05561a483668283008c01282d6827b064426d41358a4e000428a410f84320a6c138410982de05040ab4101851a056207bc021003e00940ce82b503b9035e01d8021003e009401f83a9033a08dc0ee821704bd034e01d80390046009401e803f05ce0bd416b823881a3008c01283ad06660b6205fc021004a0ec41008395046d02ce29180750a4d01ee010802504b6067203ac3a700f501a603a81bd03de01a40d9409f844e08b41cb409b83a2181203ec2f506920cb41d9849f09620c940ad846b10ad01e61f985c080df169400085b680d70c9c24040618b1a00042c7404d898e137400084c0808f09f4023404b81b609ec0bb40478e361754140872280870d9c401826880630b0401880430d7e0b0c35e804705fe0fcc35782810b65011e16180310d6e0b0435982eb0f721e8c06285b280870c5c42f4031809a018403c87b500620e241c883930706011c3c880430402058403e80cd01a2034c403879304ba1e743c3804b013601ac01386510cbe1054052842301ad010e0218634808f1ed416182c702ca011a021c2c3058e010c023c1010f59010e3da816d029a0b0416381650f22011c0378043013e03dc05f4047829a1ed416082c3058e0b1403e80bf021e03dc3dc804705b61edc04981b480df033406887930f3a1e1c0358467082a108c06b808d016500c6017803100dd02d6055868f0cfe063c2cf40ab815606540c386fe815718240c485c680f3013403c80ab0c1e065c18186728157171c03c80ab062e0e0c1f18608815706342b9407990c219cc328818f0b15018602682c30cd5013602682c3058e0404160806100f20d4c07d87970dd61bfc09e83a101c6055437c83f30dfa1b8c156820880f30134161812e80df1e440b287ac80c709fc3a3406185860b1c08082c110c20fbc05582ff0f6203ec31583ed0ee9013616082c3021201340e0886107de18ac3ba82ff07d901360848117028a0b0c163810106a603ec0b5881b0f621eac2378475087e101c3d487970f5a060c09a806f00f202d40268423082a106c031806103ce06bc0df87ae8383051416182c10ed21dec0e0823f0e050706161818f0bf904f63d2832107260b0418b83830f5a04ac0af82ae82130b0c1638101058202ac0e083f307de0acc14b87ab02121ea43cb87ad00de026c16a82df0aa61dc42ab878305da04f216fc2eb05e614fc2a1813d0ee50b560e082c10586151c2a587690ef21dec17b813d831a04f214bc2c1058603ec3bd8281052d0b3e16785728157070416082c302f202ac3ba42cf859e1bfc0cb85c6859f06340c5860885670b041618756855f0acc157868e856718540c9818d0cfd0abe3b980e50c5d0a761a3834b0e2106fe16182c5037d070616181c105ea0ba43bc41c185820b0c0e0877084130ed41ce82eb092e0b7a0e6c7ed039a0cd40ed81e30412160a14bc6070bf20bac2fe415986aa0562141c19504d109961a183de82f31bd41328749025205e4181877c82f30a0c256840302f209943a487df01f21daa141c2830efe1cac13287490fca0a9c389428384ca1fcc3a4426584ca09f42ff426584ca036a13cc18d022a09b61ab827284cb09942ff863104fe1d22132c3f10ef9091e107884681b7036c123409588ee202404a425d87b60c7c13c424786061d820ccc2b910f105760ae823681b7066419687550662189c1cc86870cc61b7c0c4814303320cb43aa826d0eba1d8c1e983bb01b61d620ccc6df033209b43ae87630dbe0974186834f048e0d543ac870f0d5605141df83e7061612a41d084a7096a1d541f588750e4e0a4408c873484bb1d8c36f827304ca12743ec825d0ff9099636f81150c4e210c132868684e70de41398375106d09ce3fe836f06f109b63b186ab06921b7c1df87fd095a10fc20184790d0e09b431382658bda1b7c0c7826484db0634247426986520f82133c3bf109d09963ef83990ea909761df86aa848f0df41b9830d060e10240bd4201876221da032c20100c908fe40b87de824f0edc0d78351024d08be1db8454837f06fc0d94091853e0e141c0825d01220932114c3f30c0508561d98214844b0bac07e4215885a0eba093c2eb092901b6038806d024d084e36c820d80021a92102c0010d6907fe36180010d2d07e637b81f180021ae20f2c35506ae19020e8c0010b61070e1d987b3105a0eba0dbc3bd0bb1069e0c6833e8333063c2f6417d822e0d620bcc18f0bfd05de13e860482e70efc19f416986aa0a4c1f2415b876620d43d9413385de0ba43b7412f8266056c0b487d9026604bc36383ef0dde1bcc37683b30516127a0b4c133025e1b1c248827707de1bbc33c86f30dda0ecc12983af073e1b9433083ca82671bc409981690db904ce09986310da505661d983e4825f04bc36e815907e21bc20acc12f02b21b72097c129025e1b4a0b4c2810b7d059e1a0830082b70fc436e4159843e1b4c099c27f0b7d04be13e85be8023003400880b08247) (ReplayFast.packedGroup 6 0xe6c13f8269032e00f408e822680eb0ef43fe84ad080601d40df87df04fe1b9c42686d480eb09fc03a40dd877a000406e817881bf037c3498697052a08443f240df8412063c1de80dd0d2a18ec14a817f040d03760c783290ffe056c25684030561033e19583270c360e6437440af85360f6c37d86f70a520ec413a810f043202bc0e980050632107406e86e901de0b4c06f80ce845709fc31886da844f185c1cc86d0844b09fc31886d6844318c43a94085841e0294147808503bd086e23d86e880eb01d4318867684271a34337818702b9007e1a1801e842312b40e781df0c621a92105c27f0e99082613f86310d21081e31886a2840309fc35341ef832a063c33b41e78852112421d40f5867603d20f1c2bd042212220f0c21b0fb503d60d483ad01e902de05b826e810b050c1cf83d70109077e052824683b70bbc05641d5877a1f7c19684a50946216c239844f05d6075411240fd86520e6c1a4826910b612942518473089e0bbc07e81d584820f2a0b0c15307de036c08e816083430f140a2848882bb05740d040e190561f8421740cf800a1fc419180e080970c0c067804b02f5030e3e880c30f89033e06787f2807b12bc22784b108d60bd401e83950839074617a803c819f0c0c02580cf02f7058406d416d82f61d920b0c16d02c205ec13f86cf00021a7a05dc7c301761f3a0a0c16d01b5012e181811d02ca050402541cd86c20fd20c2c5c50b3a06142b8406f80de17620e5c329065615c20e0c0ab0cfe063c34741bf8cf6166430081890b8106f618083f4836b065c30840cf8432033c3f54193831a064c2c7416f8b8a05bc30241a78df619bc18d86ba817f1e0c39987730ef61c6412980be834703dc35f418386921044137411d8fda033c3f94015823a00520bec08901d600520bdc73904fe17c20b0c1610dc1059613e828102c9023e0478178828305040b780e504f60302047c5c1011e16b2060c0c10bc905de00085a682df07443044141828217120b0c1610ec905b62f8816b8b5200042dd41658e9e084c3a94163800215141e9863e82c30004356415f866a0d720aec7e1105505662e985cf0b6a00042d1415587aa21ba03ec39f00f9052e2b785650002158a0a4c3ad1079013602684e88227052408985cb052a17520a4c5db0bd20a3c2e940c98ffe20040aa40c584ca0142015c281005503062d380010b7102e606280b9018202f43e340c5817203043e5403f81ba00fa05cc0c9018202e43e740c18182031405b87c88143031405040cb817a032c3df410b830e065434940a1818602dc3e0409f8c0a170c0c4859a81030eb4160822b05b20284040883b013d031e08580c70192032c3dd410b818a030406187bc818f1f0c06387ca81bf042c17080df072d04fe1a4829c826704cc422876681cf0dac183836880870ca41cd804281cb09ec14085e88137026c2e2408f8002180a02ac159072a0e1c02a815d0b7901562e1839b01ca16ec0a584c70292034c2d085c7077e0f441ca813f070e0ae4196808f08ca124420e85c1040e0cd40ed819f0346015406e408f877e1f6420580e7050e098c3f985b880ab0e4c1c7808f08720bac2e0812f040e0cd41ad805503c1057602b81a902b903961ca814902960394067827b0fda16e2072c4c704f603942dc415984ee17120abc47b0b79012e02585e482a70c0c1fa415184f6169a0a0c27b0b7104f608a816a826b1fdc3ec814504cd049e1a48122824b0cc413c4123822a06341bb411385220a4c2e440ff874606240b940fb830e044a071c3b708e2113c40f8087047a0f2a027c39d08960b34071804e81ef05bc1dc83ce8043062401040b3871a0f6c05940e9828a02940c140ad85ba20243f24005800a02b202cc00500b1039600281d481bb001441940d7800a0882069c00503950346002824e802b001400a40bf873a049a059c3ad024501ee1ea817c80eb0e8c141406583920192027c3b102bd00fe1d88162807b0ec406e403b873e1f9a001c34b000500e61ce8492804b0ecc4054023873e1082010c403087e050c421830902f5007e00281a9043a093c0e5805b03c5004e3d9881d0871003e00780130161001605f800480170e6c0bc40058046001401c803f0016082c00f802503b9002e00580050a9a01d401d84a3089e035c005855b0746002c010802500f606742aa853104a2034c1db83ca8077002c002854d01ae156c03a83a305061392011c00b0a0e00142a6803b09f204dc01180748077002c06b855b09ca00ec14085388077007c01281fd03920582011c0d70016156c1948507069a0fdc09284a50a8211840a040058016155400f802301d2002c03a84f901ae002c2ad81930a0e00ec01c8005004600f401f80ff0a3205bc3ea87d701ca03ec11c804f0a9101d6287800b801602cc27980f702ae01d4059813702f101d605f80b30a1a02cc2798135016601d401180e5027a1f4a03ac0750a7902ce01e8157007e04d403a8305076602fc07b80d10042008c0b280b3026e002c0ac84ef09d60e7417a8113101605440a987cc82cb0ecc0ab80f70a4a142c089818709b102ce09a8075076602fc07b80d10ff202cc2848113030e134a0b0c34303bd04d6068813482830d9c173814082af03441f78135826a153a089c14307a503de06880d70a050346068836101ee0f741fa40d181a2)))) (q (q (ReplayFast.packedGroup 6 0x116148805080770cc409e403385520a7c001402381a208ca007c00f07de008c094800f07e605ec032828104fa018c1d98066801f003c09480228057077418a80c503e500461c083850499003e0a9800f0066008c14f82b50172025c23180d504960f1c034400f82a6003c03f802310ba025c14f80910496066c00d802a801f00cc0638023001e07640de400f90c6003c049829f056a07f4101824b002206ca019c03302a500d605080cb017500ce011829f04b60ada008c24b00660f1c0d8801100e500c601d807500f500ae23183c7046a06cc022807e8023014c00880d7012602c2013c1b90491008e1818023005619f4013868e8047008c01580bd0e65008e011800300620a2c01580b7006a0ef41cf87e5095e113c001825301ee1a4c0858162806b0ef4052403180561e0c1db80230e3200c4001808703821bfc0a180850ea61fb401a80a306b6043408881810882113c0018253073e068a01ac0f9017d00ae1408002804700ac011803507de000c023811901b9011e0018047023202b40c880af02f21b2441c869a815f09f406786c4815b09f431040478006046405640358006008c08c804680470c0c011400b80161b52011c02b006a008c0b2800280cb0a0413e874e8047000c1458065004600ec03dc18f0369008e15380030552008a032c2a700060a2c154807500470fd401180c2806b0c0c032402b815e0fbc06f80af0006057c1738119006a01ec14583bd01d20e7c11784910fb20f941ab802a81d30a2c1de80a504f61b5c07d865a81bf02bc1f78064806b00d406ec27d0d0100d613e86c50caa00d439040af82ce021a056c27d0e49029610986fa810f01dc00140478552011a03dc28104fa1a1201dc075007619f203ac191030e065430d406781ba1b62032c0030232018e140827d0ea501461078182801b003407a402380a21c32005c0010d45000e0b083f10016008c0b080030dfe1b2c15086fb05321b6414883f30dee07f424186e9056e09440e1402382c2000c00580228077061c0c586128047008c24181fd05320a8415b83f304a200ec052806300ca1e0c35f877b08861e02032c31b034e1ae410a86b080c719cc32b866f0cce19b4021c291038500ee3a9874f0e7e08543a54023854207f40e4835f03e601940338131033e0a840fe848305320adc1f982510076029403180430045018e39987830ee61e041db80388087069c18d88310d7200e4358403b8e9e08343a9403787360f2a005c02900160584001803702c20a6413f86da806f00dc14c8074806f0a64100400b8006058401b800b0532018a005c2990016063c0b9827f0d4500de0b0800300760a6403d80e900860a64194827f0d2207bc36b86450762203401e803680870a641a48043093a1f6421e8691101a191201dc03b0652063c0ad8087093a04d431b403b831e0a641de827f015a0e8c1cd803b0d0502b61de818f06fd021e194818f02b60ac203dc3b3077a1b22031c27f0da9010e14c87df04fe00de24186d0806b0ecc07d402987e60582001c16107e6000a00fc057003203b400f40278cea000434640238c7e000433740038046000c013872d0e661b3429785330e0a1ca409f818f0e620ca41cd82ef076a09a402184a5094611cc230844f10d2021c1b288650796040c0d581fb013a0922013c003017a000c01181610c6203a4013810f031e00d41a7827f00521c8201ac27f0e0100a6194839b05de09a424e87d9102a129423084730776021c0f48034804f09fc38e40038046058405680370ef61c642ac86ff0f0208840d7835107820aec107828f038e02bc22c8457089a11cc22881ed03d6000c16e8243048a0d8c0fb82f1005201ec0aa84170236009a01bc0ad0046058401b817f041500de115818f006e18c4031832904fe079c3a84037865204fc1e887110a5a14ac38b83c107360bbc02183e1094a128c2398461089e038c434808706ca21941e58143028a04140d6807104ae00da056c0df015a1bdc0f88178815b037c01180ad0d8604bc0ed86fa815b008c06f80fd046202dc09987e5015a12b417781cf015e1d3a099c7450eee02bc3f787b281fb058401180df016e03f4056884d026503f6102877681bf008c0b0817f01be05e41cd827f0daa1c243a0818f06aa02b40ea82e708f61cea06fc13f01fa04bc0e980de81fb0ca41de818f04fe03f414a832510b61d0c1d080ad0cc21cf207ec3bd0e1603f438341d3815a0bbc112417f8c62058206fc27f0d81008e0b080230c62037c399827f0e49037e06f80bc821f09fc38f40df81be03a613f86c481bf09fc39080cf80021a6205ec6cb0d3a000439740238046058205bc1ff0e2900ee1948349086204f41d0839b0c460e6439e4023804600ec35f87190dfe19cc08b811d0ea603a422280af851e077a01dc0230456008c01d811d00eb01d413f875080eb0e6c0c7807504d2082a03ac18f093a09fc3fb801d0cbd00ee13f811d0d4d008e06f8075021e1bdc01186c30c9e0b0c37d83b10fca12b40e784af089e12c423582950dee0ef405786d9041e071c05b826f017a033c3cd87dd0c360e6401e86e8804719f437d803b00460b9c10d410f8ca60ef43fe84ad087e00040d3866f017a007206ec68501f6197203ac0dd03ca01d406e810f04fe047436a410f86520ef406e81e50ffa12b420183b1044a) (q (ReplayFast.packedGroup 6 0x114202845f014e02a415e80748037120c04b801b026e1fe401e40278026007c032800d024a0ef411d805d04c2006c0238331031a04541eb811307ca216c25884ad06e20dd421f8469030209ac016402587e6004a00fc013045200342b980d30026007c173847b0081007e0588607073601ec251844f094a1184215823b00a2045419884e709c600dc1e6825704aa16cc0b8801f080204ec03680e6803f02c4303839b00f612743fb84a30476014408a84e709c60f5c0a2846d03c6028c13a85e9041e029c05480868027058403f80d0801b171c00f8161001a16d403383570542170c1d980bb0736131426187f3090616e401585bd033e0cb401285c105ea004c01c831d00d600bc14881070272014a006c5c30766009c05d801f02c2003403c4027803e009c2e380bb0b860e6c134849d0fb2128c2278329003e05841d9834910b60a1c01482b703fa16d43f2816910cd00a62e183b30176094401b83af05ce055a013c07902c10096014801f80fe02ea00bc0170b6a16841dc85c7001b001c0308055065200342dc821f00861f940e8884d0b790036194800700c205a4149801f0b7a0e640064017865206340328159004a001c03083610732005c0008293009900963188088802f013c2fc4007829a00c40138189004a04bc0558343000e16d408c85b904f6050440781fd0906010c40885bd052201da003c14d0062009c0c480ab07660e7c00b814100b6010c3f28295095e01f422780070b79016e10f85b9052601f424285bc802f09ec00b85b900b616f2013c09b015500960128063015500960c484c509860ca41e883b505de0d1c1cf80ab05ca02540648073004a02742578103055601c40ba814f01c6009a031c0bb000202f200ec12101a602c42e3839b00f612743fb801d0b6500f601e86070b5e030c09385c2807b018c33880ad0c7a0d24091803c80c7035c031836102a6023405280d504fe049436b40a5869a02bc05280d90181018e090806281af0d84019815281ab029413f87f30ea1008e0118606809f181c414860300ce16cc1a685c7022e0b24020860701620cb415c83d1028a013c2208313085e071413580a30fc617a202cc3ad00b101be03780b081a70c0c167400986060022068c30302dd018e181806280630c0c01840cf860607e205ac3030169026e181809a81970c0c0df40c78606072a04fc303013d02ae18180aa818b0c0c26f40c386061812060c3030df502fe18185e6817b0c0c2d840bb8606171205cc3030ba102de181860081670c0c27040b186061822057c3030d7502b6181866e814b0c0c3c1409986061e0204bc3030bed024e18181cc812317a404985a680e70d240398364811b0aa40574059889e10d430682d100b1022e17382f504b2015a044c1770bd1013602680568107098402e40578b56020c358827f05021a84354821f0b56015c00140838b560fc43548057850202dc358402f9082126200cc00f00c1003623d82e700ae06a41a483b30f660e6c25884af08c2113c1b283cb003207d4128821d08fa07740ce802f001a03bc046407f84f6017608e802c80b708641ed80b3067601fa026c3b3003e1eca016c0c10bd1008e30685b2802b0ec40f08343076203ac016811f002a0224011402d868603ac095812d01e2016c02e802d0099018604180610b3d005e0808801002d021613d816080bf0f5c0d04059873e0422024c33700b1010602486068023096c008400d8082022c006805e809f113c22583b1083a0e54027406f823a0392021c06f0bb500ae150802a807b019c04880430c861934042864704a600f432783ef0c9619440e187a70c91024604286470086190c1458650807b00f4042c2a90086000c0334077833e004a021c0430606193a021c0430c8e01dc10b80430c8e1934042864b07361fcc15182870ca219041d987b3096212bc230844f002e00643244043843e010a042c09707e6191a03bc27b0c8900f61408646803f0ec401e4007800e007a00ac0070029008e003802280b3001c0be403f800e00fa002c007000901360038058805f001c069402d800e0342004c1510b61001e026800f04ee001c0268003014a01da003c007053e0242003c0a507ea01340048007005a00bc04c80b1010a02b204cc2a5013102b60568536810b035413e808501b502de13b800e815f087c00140a587e60294026828102c102961f780a50ab902b6288853500021472052c5170a5200042a84085810a1482048c25b01210286198815b00cd02761d9885105c9025e1408066812705141df80e08107003c2cd40118496004410b8083093501960a58572806300c40324091805e208a043c1470445021618182a5053e05b400082a5053e1ab434f827f02d502061cd83b306fd019e2c580670af101fe16580810291019e2bb80010b0d018e033806280f70cc41f0405180a2176c1db8606808715e413f86448037010c154801b0af1010e1f983f10542120c0fe82a900f60adc128825b0006162c2bd85810b0a010c2c3407b89060a6432e8659074215f40c7863902e6197a00dc00304b6006a00ac11f00290196032818480eb0afc1fd40738eb611fa005c00b02f101a60bb85e480cf063c0cb861880cb064c2b281890ac1018e37d818b0c59002e005874c80a702740134051876606da023c34906aa1732015c1fd0055) (ReplayFast.packedGroup 4 0x7400c80ff0106002200ec00f000204a4072401b817a019c1df815c80170cdc005401787e6002a009c18d0141002e00b800b04fe023a005c1530552004c094800a802f026406781788027000c000c0010085001e30380070ae60074033400786c2005a000c00707e60584000806e800f00040098007002f013c1cc85f8800f000430186070162004c0068061016a11e4251800700820cf402c85b2800f0004058800d00c211e4251844f004500060068067000e00042d7831b0146005c13a85e4802f00042d7800d00ce0ef41ab87fd095a03440108061095e004c10783990bea0ae41d0805e800303441cd800d0002001c03383bd06ae1ff4256802100c212bc22784b108c2004c1f9808f065202040458017054221aa003c013000e003403383bd06ae1ff425680d1004201840b0828b0962045c1eb801b004a0ae4196827b08d2071400f80a3023a024200fc7e3003e0004004402580ae00042fa401b837603cc41f81a5023e012401f400782c20a2c1de800d00ce0d5c3fe84af089e12c408b801307ae001c068808f003616bc18d80a3004a0e642fa40258332071400fc27b0fc6179200dc3bd0002094c0458036800f0034030815d0196001c04f4013804a007c00982a9001a019408a8027018a02cc05b80c700ba006c05c81c7050a))) (q (ReplayFast.packedGroup 2 0x1a4002801300c900161528009000e002c07580048033020c2f48015800e005c04240078002024c12d8007001200341a480d1007600540324007800e002600d800f001a00640048161002e0344194878900cd006e0078019001a06240684009801e00340008019001202c409480bf0512006a004c00f001a) (q (ReplayFast.packedGroup 1 0x24c0198003001e0ec40498005006a096c24d81d7056d000e04982a900060334049829f04b60adc0fe8010800b0aa4001400181a2000400a8019001a) (ReplayFast.packedGroup 0 0x2000c00b804a8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12706 : (runProg 6 (evenMask 217) (s12706,get4 s12706 0) p12706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  intro h46 h64 h78 h79 h91 h95 h96 h102 h106 h124 h128
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u95 Z1636 95) 96) 128)
  have u92 := (R u128 (R u96 (R u95 Z1639 95) 96) 128)
  have u88 := (R u128 (R u96 (R u95 Z1641 95) 96) 128)
  have u80 := (R u128 (R u96 (R u95 Z1642 95) 96) 128)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s12706 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u102 Z2060 102),Z3327,(R Z4899 u78 78)⟩,⟨(R u65 Z421 65),(R u46 Z2364 46),Z3827,Z5382⟩,⟨(R (R Z969 u87 87) u91 91),(R Z2714 u124 124),(R Z4238 u87 87),Z5717⟩,⟨Z1472,(R u121 Z2930 121),(R (R Z4778 u78 78) u87 87),(R Z5871 u127 127)⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R u121 Z2123 121),Z3446,Z5157⟩,⟨(R u68 Z587 68),(R u79 Z2436 79),Z3875,(R Z5482 u91 91)⟩,⟨Z1076,(R u117 Z2748 117),(R Z4396 u93 93),(R Z5793 u124 124)⟩,⟨(R (R Z1737 u38 38) u42 42),(R u57 Z2951 57),(R (R (R Z4799 u78 78) u91 91) u93 93),(R Z6337 u80 80)⟩⟩,⟨⟨(R u68 Z168 68),Z2194,Z3593,(R (R Z5224 u87 87) u93 93)⟩,⟨(R u46 Z665 46),(R u121 (R u117 Z2538 117) 121),(R (R Z3992 u78 78) u91 91),(R Z5534 u93 93)⟩,⟨(R u57 Z1239 57),(R u117 Z2788 117),(R Z4690 u127 127),Z5828⟩,⟨(R u68 Z1860 68),(R u57 Z3013 57),(R (R Z4822 u78 78) u93 93),(R Z6769 u94 94)⟩⟩,⟨⟨(R Z302 u15 15),Z2295,Z3756,(R Z5292 u87 87)⟩,⟨Z859,Z2648,(R Z4043 u78 78),(R Z5570 u93 93)⟩,⟨(R (R Z1337 u92 92) u94 94),Z2859,(R Z4752 u78 78),(R Z5850 u124 124)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z3180 u64 64),(R Z4878 u78 78),(R (R u102 Z1974 102) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u102 Z2072 102),Z3341,(R (R Z4903 u78 78) u127 127)⟩,⟨(R u106 Z476 106),Z2404,Z3837,Z5406⟩,⟨(R u4 Z990 4),(R u53 Z2725 53),Z4290,Z5728⟩,⟨Z1507,(R u121 Z2936 121),(R (R Z4782 u78 78) u87 87),Z6106⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R u106 Z2171 106),Z3505,Z5181⟩,⟨Z619,Z2454,Z3880,(R Z5488 u91 91)⟩,⟨(R (R Z1123 u88 88) u94 94),(R u53 Z2755 53),(R Z4416 u93 93),(R Z5810 u127 127)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R u121 (R u106 Z2978 106) 121),(R (R Z4806 u78 78) u91 91),(R Z6402 u88 88)⟩⟩,⟨⟨(R u68 Z174 68),Z2221,Z3620,(R (R Z5229 u87 87) u93 93)⟩,⟨(R u46 Z671 46),Z2560,(R Z4017 u78 78),(R (R Z5556 u93 93) u124 124)⟩,⟨(R u121 Z1270 121),(R u53 Z2808 53),(R Z4706 u127 127),(R Z5832 u124 124)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z3072,(R Z4850 u78 78),(R Z7058 u94 94)⟩⟩,⟨⟨(R Z330 u87 87),(R u46 Z2302 46),Z3778,(R Z5305 u87 87)⟩,⟨Z889,Z2667,(R (R Z4048 u78 78) u127 127),(R Z5575 u93 93)⟩,⟨(R Z1364 u31 31),(R Z2884 u64 64),(R Z4761 u78 78),(R Z5856 u127 127)⟩,⟨Z1982,(R (R Z3234 u31 31) u64 64),(R (R Z4882 u78 78) u127 127),Z1982⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2097 57),Z3357,(R Z5074 u93 93)⟩,⟨(R u79 Z526 79),Z2413,Z3858,(R (R Z5423 u91 91) u93 93)⟩,⟨Z1023,(R u53 Z2735 53),(R Z4340 u91 91),(R Z5746 u127 127)⟩,⟨Z1517,(R u121 Z2942 121),(R Z4790 u78 78),(R Z6194 u94 94)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R (R u106 Z2184 106) u110 110),Z3543,(R (R Z5194 u87 87) u93 93)⟩,⟨(R (R Z650 u78 78) u93 93),Z2485,Z3884,(R Z5497 u91 91)⟩,⟨(R (R Z1128 u88 88) u94 94),(R u53 Z2762 53),(R Z4618 u127 127),(R (R Z5815 u124 124) u127 127)⟩,⟨Z1808,(R u121 (R u106 Z2982 106) 121),(R (R Z4811 u78 78) u91 91),Z6442⟩⟩,⟨⟨(R u65 Z202 65),Z2242,Z3719,(R (R (R Z5234 u87 87) u93 93) u127 127)⟩,⟨(R u95 (R u79 Z748 79) 95),Z2607,(R Z4025 u78 78),(R Z5560 u93 93)⟩,⟨Z1299,(R u53 Z2818 53),(R Z4724 u124 124),(R (R Z5836 u124 124) u127 127)⟩,⟨(R u117 Z1911 117),(R u57 (R u53 Z3110 53) 57),(R Z4857 u78 78),(R (R Z7450 u80 80) u94 94)⟩⟩,⟨⟨(R u4 Z353 4),(R Z2342 u110 110),Z3787,(R (R (R Z5311 u87 87) u124 124) u127 127)⟩,⟨Z901,Z2673,Z4166,(R Z5579 u93 93)⟩,⟨Z1403,(R u57 Z2916 57),(R Z4766 u78 78),(R (R Z5861 u124 124) u127 127)⟩,⟨Z2024,(R u128 (R u96 Z3306 96) 128),(R (R Z4888 u78 78) u127 127),Z2024⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u121 (R u106 Z2115 106) 121),Z3412,(R (R Z5112 u93 93) u124 124)⟩,⟨(R u4 Z555 4),Z2429,Z3866,(R Z5473 u91 91)⟩,⟨(R u53 Z1041 53),(R u117 Z2740 117),(R (R Z4366 u91 91) u127 127),(R Z5752 u127 127)⟩,⟨(R u1 Z1677 1),Z2946,(R Z4795 u78 78),(R (R Z6301 u80 80) u88 88)⟩⟩,⟨⟨(R u68 Z164 68),(R (R u106 Z2188 106) u110 110),Z3579,(R (R Z5214 u87 87) u91 91)⟩,⟨(R u46 Z659 46),(R u57 (R u53 Z2512 53) 57),(R Z3980 u78 78),(R Z5504 u91 91)⟩,⟨Z1192,(R u117 Z2784 117),(R Z4670 u127 127),(R Z5822 u127 127)⟩,⟨(R u4 Z1836 4),(R u57 Z3003 57),(R (R Z4818 u78 78) u93 93),(R Z6562 u94 94)⟩⟩,⟨⟨(R Z253 u38 38),(R Z2264 u42 42),Z3738,(R Z5286 u87 87)⟩,⟨(R (R Z781 u15 15) u32 32),Z2611,(R Z4034 u78 78),(R Z5564 u93 93)⟩,⟨Z1311,(R u53 Z2822 53),(R Z4729 u127 127),(R Z5844 u124 124)⟩,⟨(R u102 Z1966 102),(R u121 (R u117 Z3136 117) 121),(R (R Z4873 u78 78) u124 124),(R u102 Z1966 102)⟩⟩,⟨⟨(R u1 Z398 1),Z2347,Z3805,(R Z5335 u93 93)⟩,⟨Z928,Z2681,(R Z4186 u127 127),(R (R Z5583 u93 93) u127 127)⟩,⟨Z1455,(R u57 Z2922 57),(R (R (R Z4770 u78 78) u87 87) u93 93),(R (R Z5867 u124 124) u127 127)⟩,⟨Z2038,Z3319,(R (R Z4893 u78 78) u127 127),Z2038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u102 Z2067 102),Z3331,(R (R Z4900 u78 78) u127 127)⟩,⟨(R u65 Z422 65),(R u46 (R (R Z2370 u38 38) u42 42) 46),Z3829,(R Z5394 u124 124)⟩,⟨(R u4 Z976 4),(R Z2717 u124 124),(R Z4246 u87 87),Z5723⟩,⟨(R Z1473 u31 31),(R u121 Z2932 121),(R (R Z4779 u78 78) u87 87),(R (R Z5872 u124 124) u127 127)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u121 Z2125 121),Z3469,(R Z5169 u124 124)⟩,⟨Z599,Z2438,Z3876,(R Z5484 u91 91)⟩,⟨Z1087,(R u117 Z2751 117),(R Z4398 u93 93),Z5794⟩,⟨(R u106 (R u102 Z1743 102) 106),(R u57 Z2953 57),(R (R Z4802 u78 78) u91 91),(R Z6342 u80 80)⟩⟩,⟨⟨(R u68 Z171 68),Z2210,Z3594,(R (R Z5226 u87 87) u93 93)⟩,⟨(R u46 Z667 46),(R u121 (R u117 Z2544 117) 121),(R (R Z3993 u78 78) u93 93),(R Z5540 u93 93)⟩,⟨(R u57 Z1242 57),(R u117 (R u102 Z2789 102) 117),(R Z4691 u127 127),(R Z5829 u124 124)⟩,⟨(R u68 Z1864 68),(R u57 Z3014 57),(R (R (R Z4823 u78 78) u93 93) u124 124),(R (R Z6783 u80 80) u94 94)⟩⟩,⟨⟨(R Z303 u15 15),(R u46 Z2296 46),Z3762,(R (R Z5295 u87 87) u124 124)⟩,⟨Z864,Z2660,(R (R Z4045 u78 78) u127 127),(R (R Z5571 u93 93) u127 127)⟩,⟨(R Z1339 u94 94),Z2871,(R (R Z4753 u78 78) u91 91),(R (R Z5851 u124 124) u127 127)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z3209 u94 94) u110 110),(R Z4879 u78 78),(R (R u102 Z1975 102) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2081,Z3351,(R (R Z5059 u87 87) u93 93)⟩,⟨(R u106 Z482 106),Z2407,Z3839,Z5413⟩,⟨(R u68 Z999 68),(R u53 Z2726 53),Z4298,(R Z5729 u124 124)⟩,⟨Z1508,(R u121 Z2937 121),(R (R (R Z4783 u78 78) u87 87) u127 127),(R Z6109 u80 80)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u106 Z2177 106),Z3531,(R Z5186 u127 127)⟩,⟨(R Z621 u15 15),(R u46 Z2465 46),Z3881,(R (R Z5491 u91 91) u124 124)⟩,⟨(R (R Z1124 u88 88) u94 94),(R u53 Z2757 53),(R Z4549 u127 127),(R Z5811 u124 124)⟩,⟨Z1771,(R u121 Z2979 121),(R (R Z4807 u78 78) u91 91),(R Z6406 u92 92)⟩⟩,⟨⟨Z175,Z2237,Z3641,(R (R Z5231 u87 87) u93 93)⟩,⟨(R u46 Z672 46),Z2581,(R Z4018 u78 78),(R Z5557 u93 93)⟩,⟨(R u121 Z1271 121),(R u53 Z2809 53),(R Z4707 u127 127),Z5833⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z3073 u64 64),(R Z4851 u78 78),(R (R Z7072 u80 80) u94 94)⟩⟩,⟨⟨(R u4 Z339 4),(R u46 Z2304 46),Z3780,(R (R Z5306 u87 87) u127 127)⟩,⟨Z895,Z2668,Z4126,(R (R Z5576 u93 93) u127 127)⟩,⟨(R Z1367 u31 31),(R Z2885 u64 64),(R Z4762 u78 78),(R Z5857 u124 124)⟩,⟨Z1998,(R (R Z3235 u31 31) u64 64),(R Z4883 u78 78),Z1998⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2099 57),Z3375,Z5086⟩,⟨(R u79 Z532 79),Z2415,Z3859,(R (R Z5429 u91 91) u93 93)⟩,⟨(R u53 Z1027 53),(R u53 Z2736 53),(R Z4354 u91 91),(R Z5747 u124 124)⟩,⟨Z1518,(R u121 Z2943 121),(R Z4791 u78 78),(R Z6254 u94 94)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R (R u106 Z2185 106) u110 110),Z3550,(R Z5206 u87 87)⟩,⟨Z653,(R u128 Z2486 128),Z3885,(R (R Z5498 u91 91) u127 127)⟩,⟨(R Z1153 u31 31),(R u117 Z2780 117),(R Z4619 u127 127),(R Z5816 u127 127)⟩,⟨Z1814,(R u57 Z3000 57),(R (R (R Z4812 u78 78) u91 91) u127 127),(R Z6486 u88 88)⟩⟩,⟨⟨(R u65 Z206 65),Z2248,Z3729,(R Z5266 u87 87)⟩,⟨(R u95 (R u79 Z750 79) 95),Z2608,(R Z4026 u78 78),(R Z5561 u93 93)⟩,⟨Z1300,(R u53 Z2819 53),(R (R Z4725 u124 124) u127 127),(R Z5837 u127 127)⟩,⟨(R u117 Z1914 117),(R u57 (R u53 Z3116 53) 57),(R (R Z4858 u78 78) u127 127),(R (R Z7502 u88 88) u94 94)⟩⟩,⟨⟨(R u68 Z361 68),(R Z2344 u110 110),Z3789,(R (R Z5312 u87 87) u127 127)⟩,⟨Z908,Z2674,(R Z4178 u124 124),(R (R Z5580 u93 93) u127 127)⟩,⟨Z1404,(R u57 Z2917 57),(R (R Z4767 u78 78) u127 127),(R Z5862 u127 127)⟩,⟨Z2027,(R u128 (R u96 Z3310 96) 128),(R Z4890 u78 78),Z2027⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u121 (R u106 Z2117 106) 121),Z3422,(R Z5113 u93 93)⟩,⟨(R u4 Z563 4),(R u79 Z2431 79),Z3868,(R (R Z5478 u91 91) u124 124)⟩,⟨(R u53 Z1043 53),(R u117 Z2741 117),(R Z4390 u93 93),Z5789⟩,⟨(R u65 Z1689 65),(R u57 Z2947 57),(R (R Z4796 u78 78) u124 124),(R (R Z6309 u80 80) u94 94)⟩⟩,⟨⟨(R u68 Z165 68),Z2189,Z3586,(R (R Z5218 u87 87) u91 91)⟩,⟨(R u46 Z661 46),(R u57 (R u53 Z2518 53) 57),(R (R Z3984 u78 78) u87 87),(R (R Z5506 u91 91) u124 124)⟩,⟨Z1198,(R u117 (R u102 Z2785 102) 117),Z4678,Z5824⟩,⟨(R u68 Z1848 68),(R u57 Z3010 57),(R (R Z4819 u78 78) u93 93),(R Z6733 u80 80)⟩⟩,⟨⟨(R u102 Z264 102),(R u106 Z2269 106),Z3741,(R (R Z5289 u87 87) u124 124)⟩,⟨(R (R Z782 u15 15) u32 32),Z2623,(R (R Z4038 u78 78) u124 124),(R (R Z5565 u93 93) u127 127)⟩,⟨Z1312,(R u117 Z2833 117),(R Z4730 u127 127),(R Z5846 u127 127)⟩,⟨(R (R u102 Z1971 102) u110 110),(R u121 (R u117 Z3148 117) 121),(R (R Z4875 u78 78) u127 127),(R (R u102 Z1971 102) u110 110)⟩⟩,⟨⟨(R u1 Z405 1),(R u46 Z2351 46),Z3806,(R Z5336 u93 93)⟩,⟨Z935,Z2684,(R (R Z4194 u87 87) u91 91),(R (R Z5584 u93 93) u124 124)⟩,⟨(R Z1469 u31 31),(R u57 Z2927 57),(R (R Z4775 u78 78) u87 87),(R Z5868 u127 127)⟩,⟨Z2040,Z3321,(R Z4896 u78 78),Z2040⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u102 Z2068 102),Z3337,(R (R Z4901 u78 78) u124 124)⟩,⟨Z440,(R u46 (R (R Z2374 u38 38) u42 42) 46),Z3830,Z5395⟩,⟨(R u4 Z978 4),(R Z2718 u124 124),(R Z4248 u87 87),(R Z5724 u127 127)⟩,⟨Z1505,(R u121 Z2933 121),(R (R Z4780 u78 78) u87 87),(R Z5969 u80 80)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R u121 Z2126 121),Z3470,Z5170⟩,⟨Z609,(R u79 Z2440 79),Z3877,(R Z5486 u91 91)⟩,⟨Z1098,(R u117 Z2752 117),(R Z4406 u93 93),(R Z5795 u127 127)⟩,⟨(R u106 Z1746 106),(R u57 Z2955 57),(R (R Z4804 u78 78) u91 91),Z6350⟩⟩,⟨⟨(R u68 Z172 68),Z2215,Z3596,(R (R Z5227 u87 87) u93 93)⟩,⟨(R u46 Z668 46),(R u121 (R u117 Z2550 117) 121),(R (R Z3995 u78 78) u93 93),(R Z5551 u93 93)⟩,⟨(R u57 Z1248 57),Z2806,(R Z4692 u127 127),Z5830⟩,⟨Z1871,(R u57 Z3015 57),(R (R Z4824 u78 78) u93 93),(R Z6845 u94 94)⟩⟩,⟨⟨(R u79 Z316 79),(R u46 Z2297 46),Z3775,(R Z5296 u87 87)⟩,⟨Z882,Z2665,(R (R Z4046 u78 78) u127 127),(R Z5572 u93 93)⟩,⟨Z1349,(R Z2880 u64 64),(R (R Z4754 u78 78) u93 93),(R Z5852 u127 127)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z3232 u64 64),(R (R Z4880 u78 78) u124 124),(R (R u102 Z1976 102) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2083,Z3353,(R Z5071 u87 87)⟩,⟨(R Z487 u78 78),Z2409,Z3841,(R Z5415 u124 124)⟩,⟨(R u68 Z1006 68),(R u53 Z2729 53),(R Z4302 u124 124),Z5730⟩,⟨Z1509,(R u121 Z2938 121),(R (R Z4784 u78 78) u91 91),Z6114⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u106 Z2178 106),Z3534,(R Z5190 u124 124)⟩,⟨(R u79 Z638 79),(R u46 Z2467 46),Z3882,(R Z5492 u91 91)⟩,⟨(R (R Z1126 u88 88) u94 94),(R u53 Z2758 53),(R Z4551 u127 127),(R Z5813 u127 127)⟩,⟨Z1773,(R u121 (R u106 Z2980 106) 121),(R (R Z4809 u78 78) u91 91),(R Z6410 u94 94)⟩⟩,⟨⟨(R u1 Z186 1),Z2238,Z3684,(R (R (R Z5232 u87 87) u93 93) u124 124)⟩,⟨(R u95 (R u79 Z743 79) 95),Z2582,(R Z4019 u78 78),(R (R Z5558 u93 93) u127 127)⟩,⟨Z1288,(R u53 Z2810 53),(R Z4718 u127 127),(R Z5834 u127 127)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z3074 u64 64),(R Z4855 u78 78),Z7093⟩⟩,⟨⟨(R u4 Z347 4),Z2313,Z3784,(R Z5308 u87 87)⟩,⟨Z897,Z2669,(R Z4130 u91 91),(R Z5577 u93 93)⟩,⟨Z1397,(R Z2908 u88 88),(R Z4764 u78 78),(R Z5859 u127 127)⟩,⟨Z2003,(R Z3237 u31 31),(R (R Z4886 u78 78) u124 124),Z2003⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2105 u42 42),Z3382,(R Z5087 u127 127)⟩,⟨(R u4 Z548 4),Z2418,Z3860,(R Z5460 u91 91)⟩,⟨(R u53 Z1032 53),(R u117 Z2737 117),(R Z4362 u91 91),(R Z5750 u124 124)⟩,⟨Z1519,(R u121 Z2944 121),(R Z4792 u78 78),(R Z6293 u80 80)⟩⟩,⟨⟨(R u4 Z152 4),(R u106 Z2186 106),Z3566,(R (R Z5207 u87 87) u127 127)⟩,⟨Z655,(R u128 Z2497 128),Z3886,(R Z5501 u91 91)⟩,⟨(R Z1155 u31 31),(R u117 (R u102 Z2782 102) 117),(R Z4640 u124 124),(R Z5820 u124 124)⟩,⟨Z1815,(R u57 Z3001 57),(R (R Z4815 u78 78) u93 93),(R (R Z6494 u92 92) u94 94)⟩⟩,⟨⟨(R u65 Z207 65),Z2250,Z3735,(R Z5277 u87 87)⟩,⟨(R (R u79 Z753 79) u80 80),Z2609,(R Z4027 u78 78),(R Z5562 u93 93)⟩,⟨Z1302,(R u53 Z2820 53),(R (R Z4726 u124 124) u127 127),(R Z5840 u124 124)⟩,⟨(R u117 Z1917 117),(R u57 (R u53 Z3122 53) 57),(R Z4868 u78 78),(R (R Z7512 u92 92) u94 94)⟩⟩,⟨⟨(R u68 Z367 68),(R Z2345 u110 110),Z3792,(R Z5325 u91 91)⟩,⟨Z911,Z2677,Z4182,(R (R Z5581 u93 93) u124 124)⟩,⟨Z1410,(R u57 Z2918 57),(R (R Z4768 u78 78) u87 87),(R Z5865 u127 127)⟩,⟨Z2030,(R u128 (R (R Z3311 u124 124) u127 127) 128),(R (R Z4891 u78 78) u124 124),Z2030⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u121 (R u106 Z2119 106) 121),Z3428,(R (R Z5114 u93 93) u127 127)⟩,⟨(R u4 Z566 4),Z2432,Z3873,(R Z5479 u91 91)⟩,⟨(R u117 Z1056 117),(R u117 Z2744 117),(R Z4392 u93 93),Z5791⟩,⟨(R u65 Z1700 65),(R u57 Z2948 57),(R Z4797 u78 78),(R (R Z6310 u80 80) u94 94)⟩⟩,⟨⟨(R u68 Z166 68),Z2191,Z3589,(R (R (R Z5219 u87 87) u91 91) u124 124)⟩,⟨(R u46 Z662 46),(R u57 (R u53 Z2524 53) 57),(R Z3985 u78 78),(R (R (R Z5507 u91 91) u124 124) u127 127)⟩,⟨(R Z1208 u32 32),(R u117 Z2786 117),(R Z4682 u124 124),(R Z5825 u124 124)⟩,⟨(R u68 Z1851 68),(R u57 Z3011 57),(R (R Z4820 u78 78) u93 93),(R Z6738 u94 94)⟩⟩,⟨⟨(R u102 Z270 102),Z2275,Z3742,(R Z5290 u87 87)⟩,⟨(R u1 Z814 1),Z2634,(R (R Z4040 u78 78) u124 124),(R Z5567 u93 93)⟩,⟨Z1322,(R u117 Z2835 117),(R Z4732 u127 127),(R Z5847 u124 124)⟩,⟨(R (R u102 Z1972 102) u110 110),Z3158,(R Z4876 u78 78),(R (R u102 Z1972 102) u110 110)⟩⟩,⟨⟨(R u65 Z415 65),(R u46 Z2352 46),Z3823,(R Z5338 u93 93)⟩,⟨Z940,Z2693,(R (R Z4198 u87 87) u93 93),(R (R (R Z5585 u93 93) u124 124) u127 127)⟩,⟨(R Z1470 u31 31),(R u57 Z2928 57),(R (R Z4776 u78 78) u87 87),(R Z5869 u124 124)⟩,⟨(R u102 Z2058 102),Z3323,(R (R Z4897 u78 78) u127 127),(R u102 Z2058 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u102 Z2070 102),Z3339,(R (R (R Z4902 u78 78) u124 124) u127 127)⟩,⟨(R Z465 u42 42),Z2401,Z3833,(R Z5400 u124 124)⟩,⟨(R u4 Z987 4),(R u53 Z2721 53),(R (R Z4250 u87 87) u127 127),Z5727⟩,⟨Z1506,(R u121 Z2934 121),(R (R (R Z4781 u78 78) u87 87) u124 124),(R Z6062 u94 94)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R u106 Z2166 106),Z3495,(R Z5175 u124 124)⟩,⟨Z618,(R u79 Z2442 79),Z3879,(R (R Z5487 u91 91) u127 127)⟩,⟨Z1100,(R u53 Z2754 53),(R Z4414 u93 93),(R Z5799 u124 124)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R u121 Z2977 121),(R (R Z4805 u78 78) u91 91),(R Z6362 u94 94)⟩⟩,⟨⟨(R u68 Z173 68),Z2216,Z3613,(R (R Z5228 u87 87) u93 93)⟩,⟨(R u46 Z670 46),(R u121 (R u117 Z2551 117) 121),(R (R Z3996 u78 78) u93 93),(R Z5554 u93 93)⟩,⟨(R u57 Z1250 57),(R u53 Z2807 53),(R Z4705 u127 127),(R Z5831 u127 127)⟩,⟨(R u53 Z1885 53),(R u121 Z3039 121),(R (R (R Z4825 u78 78) u93 93) u127 127),(R Z7053 u80 80)⟩⟩,⟨⟨(R u79 Z322 79),(R u46 Z2299 46),Z3776,(R Z5301 u87 87)⟩,⟨Z887,Z2666,(R (R Z4047 u78 78) u127 127),(R Z5573 u93 93)⟩,⟨(R Z1363 u31 31),(R Z2881 u64 64),(R Z4760 u78 78),Z5855⟩,⟨Z1977,(R (R Z3233 u31 31) u64 64),(R Z4881 u78 78),Z1977⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z2095 57),Z3355,(R (R Z5072 u87 87) u127 127)⟩,⟨(R Z515 u15 15),Z2412,Z3854,(R Z5417 u127 127)⟩,⟨(R u68 Z1012 68),(R u53 Z2732 53),(R Z4310 u127 127),(R Z5735 u124 124)⟩,⟨Z1510,(R u121 Z2941 121),(R (R Z4785 u78 78) u93 93),(R Z6130 u94 94)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R (R u106 Z2183 106) u110 110),Z3540,(R Z5192 u127 127)⟩,⟨(R u79 Z640 79),(R Z2479 u64 64),Z3883,(R (R Z5493 u91 91) u127 127)⟩,⟨(R Z1127 u94 94),(R u53 Z2760 53),(R Z4617 u127 127),(R Z5814 u124 124)⟩,⟨Z1782,(R u121 Z2981 121),(R (R (R Z4810 u78 78) u91 91) u124 124),Z6422⟩⟩,⟨⟨(R u1 Z193 1),Z2240,Z3701,(R (R Z5233 u87 87) u93 93)⟩,⟨(R u95 (R u79 Z747 79) 95),Z2585,(R Z4020 u78 78),(R Z5559 u93 93)⟩,⟨Z1289,(R u53 Z2817 53),(R Z4722 u124 124),(R Z5835 u124 124)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z3075 u64 64),(R (R Z4856 u78 78) u124 124),(R (R Z7297 u80 80) u94 94)⟩⟩,⟨⟨(R u4 Z351 4),Z2321,Z3786,(R (R Z5310 u87 87) u124 124)⟩,⟨Z899,Z2671,(R Z4134 u93 93),(R (R Z5578 u93 93) u124 124)⟩,⟨Z1398,(R u57 Z2914 57),(R (R Z4765 u78 78) u124 124),(R Z5860 u124 124)⟩,⟨Z2010,(R u128 (R u96 Z3305 96) 128),(R Z4887 u78 78),Z2010⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u121 (R u106 Z2112 106) 121),Z3385,(R Z5107 u93 93)⟩,⟨(R u4 Z551 4),Z2428,Z3861,(R Z5462 u91 91)⟩,⟨(R u53 Z1038 53),(R u117 Z2738 117),(R Z4364 u91 91),(R (R Z5751 u124 124) u127 127)⟩,⟨Z1520,(R u121 Z2945 121),(R Z4793 u78 78),(R Z6298 u80 80)⟩⟩,⟨⟨(R u4 Z158 4),(R (R u106 Z2187 106) u110 110),Z3575,(R (R Z5213 u87 87) u91 91)⟩,⟨(R u46 Z656 46),(R (R Z2502 u80 80) u110 110),(R Z3978 u78 78),(R (R Z5502 u91 91) u127 127)⟩,⟨Z1186,(R u117 Z2783 117),(R Z4648 u127 127),Z5821⟩,⟨(R u4 Z1833 4),(R u57 Z3002 57),(R (R Z4817 u78 78) u93 93),(R Z6542 u94 94)⟩⟩,⟨⟨(R u65 Z208 65),Z2252,Z3737,(R Z5283 u87 87)⟩,⟨(R (R Z779 u15 15) u32 32),Z2610,(R Z4028 u78 78),(R (R Z5563 u93 93) u124 124)⟩,⟨Z1310,(R u53 Z2821 53),(R (R Z4727 u124 124) u127 127),(R Z5842 u127 127)⟩,⟨(R u102 Z1963 102),(R u57 (R u53 Z3123 53) 57),(R Z4870 u78 78),(R (R Z7578 u92 92) u94 94)⟩⟩,⟨⟨(R u1 Z389 1),(R Z2346 u110 110),Z3803,(R Z5332 u93 93)⟩,⟨Z914,Z2680,Z4184,(R Z5582 u93 93)⟩,⟨(R Z1415 u32 32),(R u57 Z2920 57),(R (R (R Z4769 u78 78) u87 87) u91 91),(R Z5866 u124 124)⟩,⟨Z2036,Z3317,(R Z4892 u78 78),Z2036⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u121 Z2121 121),Z3445,Z5146⟩,⟨(R u68 Z574 68),(R u79 Z2434 79),Z3874,(R Z5481 u91 91)⟩,⟨(R u117 Z1059 117),(R u117 Z2747 117),(R Z4394 u93 93),Z5792⟩,⟨Z1712,(R u57 Z2950 57),(R (R Z4798 u78 78) u127 127),(R Z6317 u80 80)⟩⟩,⟨⟨(R u68 Z167 68),Z2193,Z3591,(R (R Z5220 u87 87) u91 91)⟩,⟨Z664,(R u57 (R u53 Z2525 53) 57),(R Z3987 u78 78),(R (R Z5508 u91 91) u127 127)⟩,⟨Z1235,(R u117 (R u102 Z2787 102) 117),(R Z4689 u127 127),Z5826⟩,⟨(R u68 Z1854 68),(R u57 Z3012 57),(R (R Z4821 u78 78) u93 93),(R Z6764 u80 80)⟩⟩,⟨⟨(R Z275 u78 78),(R Z2293 u124 124),Z3745,(R (R Z5291 u87 87) u127 127)⟩,⟨(R u65 Z851 65),Z2635,(R Z4041 u78 78),(R (R Z5569 u93 93) u124 124)⟩,⟨(R (R Z1336 u92 92) u94 94),(R u117 Z2844 117),(R (R Z4751 u78 78) u87 87),Z5848⟩,⟨(R u102 Z1973 102),(R u46 Z3177 46),(R Z4877 u78 78),(R u102 Z1973 102)⟩⟩,⟨⟨(R u65 Z418 65),(R u46 Z2358 46),Z3826,(R (R Z5339 u93 93) u127 127)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z2713 u124 124),(R Z4230 u87 87),(R (R Z5586 u93 93) u127 127)⟩,⟨(R Z1471 u31 31),(R u57 Z2929 57),(R (R Z4777 u78 78) u87 87),(R (R Z5870 u124 124) u127 127)⟩,⟨(R u102 Z2059 102),Z3325,(R (R Z4898 u78 78) u124 124),(R u102 Z2059 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12706 ok12706)
