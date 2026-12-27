import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s37767 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244369) (lf 5903651740395191353366) (lf 155653)) (node (lf 6641602578041397330052) (lf 1144008871808172060) (lf 140751984590910) (lf 6641602578041397330052)) (node (lf 1017924579749298371) (lf 102262903799866) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 108807751456828358694338600) (lf 6936615359831718608908) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1253521) (lf 139646903238663) (lf 6936696432321592819738) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 1117018059967332380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827885064449117683724) (lf 125351842578528) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 958563) (lf 1153022669072302092) (lf 958563) (lf 958563))) (node (node (lf 14027071633) (lf 1035923580733145134) (lf 7674692299359418548256) (lf 14027071633)) (node (lf 1466419) (lf 1116987273641852972) (lf 1466419) (lf 1466419)) (node (lf 16443449493) (lf 1044913185855660046) (lf 16443449493) (lf 16443449493)) (node (lf 9445854497302812360888) (lf 7969714093854136991758) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537051025421) (lf 117656670568534) (lf 1153024869840420902) (lf 33537051025421)) (node (lf 2039993) (lf 837768495059386420) (lf 2039993) (lf 2039993)) (node (lf 17114587343) (lf 140752723410980) (lf 17114587343) (lf 17114587343)) (node (lf 3490077) (lf 1153003977911222292) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597573) (lf 3375461) (lf 7305631311597431685142) (lf 1597573)) (node (lf 15503515811) (lf 963869282075574300) (lf 1153035867104346182) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 1144031961552699468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133264657432618) (lf 8191020978444014092300) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403045515) (lf 8926265372) (lf 7674674281662374150170) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 8412499018511429255212) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 125352647983204) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121131061) (lf 1153040261258608652) (lf 8121131061) (lf 8121131061))) (node (node (lf 83417800140907063963435012) (lf 1026919677798285319) (lf 8191246169420499304480) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 7896044228741662457902) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 1044959918052671508) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544902398014) (lf 1153012773601722382) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375612431) (lf 8322285575) (lf 140749300023344) (lf 6375612431)) (node (lf 103916399583387) (lf 98963563479092) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859779) (lf 1044959919931719728) (lf 1859779) (lf 1859779)) (node (lf 3260711) (lf 6789122476433113088020) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155205) (lf 3441009) (lf 1153018271696814102) (lf 1155205)) (node (lf 12416524455) (lf 102262903357468) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 8486466157483194499150) (lf 5973286983) (lf 5973286983)) (node (lf 7584194605) (lf 7969687071156861091852) (lf 7584194605) (lf 7584194605))) (node (node (lf 94567664820356) (lf 8321728519) (lf 1153035864151556122) (lf 94567664820356)) (node (lf 91277957943850287122169870) (lf 837764096207568940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781587041621250719886) (lf 1022398488668962828) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800663) (lf 5682272792713718054926) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910037) (lf 1144016568389681157) (lf 8191147092427720228900) (lf 1677910037)) (node (lf 9002857885867424759972) (lf 927837188266770478) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 1022413882771505178) (lf 53332287348761) (lf 53332287348761)) (node (lf 3219847) (lf 7674692289463813898254) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 126452763590758) (lf 7674728341350577111096) (lf 1318945)) (node (lf 68723570745373) (lf 963872580610654266) (lf 68723570745373) (lf 68723570745373)) (node (lf 9003074083391570215076) (lf 124807723647038) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473717) (lf 792714902438805524) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598021) (lf 3219847) (lf 140747555192854) (lf 598021)) (node (lf 11611234443) (lf 113258019799068) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 1117005965608026190) (lf 15638077641) (lf 15638077641)) (node (lf 7449927727) (lf 6493992581253686394892) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 94565516541959) (lf 8191102054232423186464) (lf 3288473615)) (node (lf 1450033) (lf 8412679162496524402732) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 140752723214348) (lf 62128917192777) (lf 62128917192777)) (node (lf 13872496543863466033208) (lf 6936669404126758780942) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563877013) (lf 963883579015348302) (lf 7674728330355460833316) (lf 14563877013)) (node (lf 135252279607446) (lf 1035923579323858990) (lf 135252279607446) (lf 135252279607446)) (node (lf 1663131) (lf 1022425977802244128) (lf 1663131) (lf 1663131)) (node (lf 3244301) (lf 1153030365788028942) (lf 3244301) (lf 3244301))) (node (node (lf 12013887651) (lf 136348368339064) (lf 1153029269363392572) (lf 12013887651)) (node (lf 12416589985) (lf 9150548933142830039098) (lf 12416589985) (lf 12416589985)) (node (lf 9076870067985174806694) (lf 1022435876628267088) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 1153024868632461332) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286727) (lf 3211609) (lf 693636810148102166) (lf 286727)) (node (lf 8412526040113757855876) (lf 927837185984806940) (lf 7674737355146901635140) (lf 8412526040113757855876)) (node (lf 55530505183301) (lf 1144016568390221882) (lf 55530505183301) (lf 55530505183301)) (node (lf 1117020816129425608) (lf 8190993956846249820172) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1646745) (lf 98959536390149) (lf 7969714100451206758426) (lf 1646745)) (node (lf 103915460059301) (lf 1117019159478976540) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 1117019159478976608) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 8191201122429109239820) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 1116988374025961518) (lf 1153024869437767712) (lf 1543675923)) (node (lf 1482931) (lf 9372062976718496792620) (lf 1482931) (lf 1482931)) (node (lf 16443285653) (lf 1022401787740766228) (lf 16443285653) (lf 16443285653)) (node (lf 9445854496202495295672) (lf 6493992582353198022670) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 33537050976269) (lf 1144031962022789206) (lf 8191291208715307974694) (lf 33537050976269)) (node (lf 136901614280873) (lf 98962489573428) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332690018337) (lf 1022424878693253158) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490079) (lf 6789095454835348815892) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1204363) (lf 3359079) (lf 8560009908611962896406) (lf 1204363)) (node (lf 2751782949) (lf 98963563118620) (lf 8191327260602071187536) (lf 2751782949)) (node (lf 118211393151171) (lf 8322285644) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941675) (lf 6936651388628737638412) (lf 1941675) (lf 1941675))) (node (node (lf 13624369291) (lf 125353251864604) (lf 7674692296060883664922) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 810742496027377708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131406606508239) (lf 1144039658134405220) (lf 131406606508239) (lf 131406606508239)) (node (lf 13724936103172250566708) (lf 5903624714399380570126) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12147925139) (lf 1116991671687872517) (lf 1153035864554209312) (lf 12147925139)) (node (lf 93091568025198314593337364) (lf 9150422825756193669166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 1022407285433204758) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358953183) (lf 7674638246268285353998) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 6375563287) (lf 139647037456480) (lf 8560226095687728234544) (lf 6375563287)) (node (lf 846779546229620890) (lf 8486529193584326639668) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076773038304280644) (lf 124806918291512) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 7674566191972782178324) (lf 3457325) (lf 3457325)))) (node (node (node (lf 122887) (lf 3539313) (lf 846759197478977558) (lf 122887)) (node (lf 15637749925) (lf 6443073564) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 9371909873022863589454) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 6051252709085342334988) (lf 8389501005) (lf 8389501005))) (node (node (lf 81605370723237347941498886) (lf 139646432673799) (lf 1153049058291286042) (lf 81605370723237347941498886)) (node (lf 97318524510351) (lf 927836086473424940) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 1022407284762116108) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 6789077437138304417806) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214797333) (lf 117656670355532) (lf 828752495550857252) (lf 2214797333)) (node (lf 9002857885867424645268) (lf 963865984212058158) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297584074776) (lf 1022425977399590938) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3416479) (lf 882783596854099982) (lf 3416479) (lf 3416479))) (node (node (lf 53328528777241) (lf 126452763689062) (lf 1153035866164822072) (lf 53328528777241)) (node (lf 12685058221) (lf 1116994970222952506) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563847118798886) (lf 127558583386174) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227961) (lf 6936804515414115024916) (lf 3227961) (lf 3227961)))) (node (node (node (lf 335897) (lf 3441021) (lf 8560226081394077073430) (lf 335897)) (node (lf 12550758563) (lf 117655261069340) (lf 12550758563) (lf 12550758563)) (node (lf 5302214723) (lf 1144031961552781398) (lf 5302214723) (lf 5302214723)) (node (lf 17114718439) (lf 7674584201973245181964) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 810743599364210734) (lf 792721499508572192) (lf 5435957261)) (node (lf 62125695672361) (lf 1035922479141093420) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027440328) (lf 1022405085873045518) (lf 14027440328) (lf 14027440328)) (node (lf 141303956299993) (lf 8191048001141289992206) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1269787) (lf 113258624057422) (lf 1153035864822644772) (lf 1269787)) (node (lf 66524279119897) (lf 1116988373153480750) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332690001999) (lf 1044959918857977888) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162383) (lf 8191327224318187470862) (lf 3162383) (lf 3162383))) (node (node (lf 29140078370853) (lf 139646433460231) (lf 1153035866433257532) (lf 29140078370853)) (node (lf 103366442483872) (lf 1116994970223116346) (lf 103366442483872) (lf 103366442483872)) (node (lf 57731273498697) (lf 140752723771472) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162439) (lf 1044916484390240276) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3342681) (lf 8191048005539336503318) (lf 548875)) (node (lf 10846892702916925472774) (lf 1035923578652311580) (lf 8191291225207982391364) (lf 10846892702916925472774)) (node (lf 15369543875) (lf 1117005965339246668) (lf 15369543875) (lf 15369543875)) (node (lf 1117020816129196200) (lf 6124985642184786214924) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1006739467) (lf 102263641554972) (lf 6936714446720102334490) (lf 1006739467)) (node (lf 97318390243469) (lf 8322416668) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784527) (lf 8322416736) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007219) (lf 936825693676224524) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 1144009971790233646) (lf 972865486348337184) (lf 12013707411)) (node (lf 1532083) (lf 7896017207143898185774) (lf 1532083) (lf 1532083)) (node (lf 52232775721031) (lf 1022418280415428628) (lf 52232775721031) (lf 52232775721031)) (node (lf 1711436586065756268) (lf 8560027918612425900046) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214813719) (lf 126452763508832) (lf 828759092620623920) (lf 2214813719)) (node (lf 1531963) (lf 927840485727911988) (lf 1531963) (lf 1531963)) (node (lf 1585320401457315872) (lf 140752723427366) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195173) (lf 7674539170375017906196) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3211625) (lf 7674584207470803320854) (lf 1597587)) (node (lf 3288670245) (lf 102259682131996) (lf 1153049061915164752) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 126451354222668) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859787) (lf 5903651734897633214476) (lf 1859787) (lf 1859787))) (node (node (lf 42334217805837) (lf 7516422151) (lf 1153024869035114522) (lf 42334217805837)) (node (lf 34637904994347) (lf 8412526040109193527340) (lf 34637904994347) (lf 34637904994347)) (node (lf 113813078204559) (lf 1117019159747559526) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007269) (lf 6936642382528994508814) (lf 2007269) (lf 2007269))) (node (node (lf 5838675991) (lf 98964972994612) (lf 8560289137286418513952) (lf 5838675991)) (node (lf 103915996995733) (lf 963865983540887598) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108007568621101254) (lf 1022424877619511318) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140754603131118) (lf 6936804512115580141582) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 4228046863) (lf 125351842578439) (lf 7674692312553558081592) (lf 4228046863)) (node (lf 33539064504349) (lf 9150620987438333214772) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307766132901) (lf 1022435875017654328) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440943) (lf 1153009475469443092) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1171591) (lf 3252619) (lf 7969840199041750106134) (lf 1171591)) (node (lf 1400875) (lf 8322121756) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1144027563506270286) (lf 13490512069) (lf 13490512069)) (node (lf 15906668716) (lf 6936696424625011425292) (lf 15906668716) (lf 15906668716))) (node (node (lf 783705509597364358) (lf 94566926090284) (lf 738678303980027936) (lf 783705509597364358)) (node (lf 96218744414351) (lf 1116987273641558060) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434569) (lf 1022420478901846028) (lf 62127843434569) (lf 62127843434569)) (node (lf 2089207) (lf 7674521152677973508110) (lf 2089207) (lf 2089207))) (node (node (lf 5972959257) (lf 126450682920965) (lf 846766894060372004) (lf 5972959257)) (node (lf 16577405095) (lf 9371909855430677545006) (lf 16577405095) (lf 16577405095)) (node (lf 14564384921) (lf 140752723329050) (lf 14564384921) (lf 14564384921)) (node (lf 3383707) (lf 999877188910563342) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 136347495825415) (lf 882808885621538876) (lf 1335331)) (node (lf 8523341883) (lf 8486430117691059191866) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777063) (lf 1022435875822960708) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391803) (lf 8191183112428646236180) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1187975) (lf 3359103) (lf 1153040261929697302) (lf 1187975)) (node (lf 24741897609229) (lf 125351037239324) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 9150621006130030886998) (lf 13893197963) (lf 13893197963)) (node (lf 17114718383) (lf 6936768482219049484300) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956877) (lf 837765197262700590) (lf 1153018272367902752) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 1144008871808598060) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912791167120) (lf 1022420479036063758) (lf 114912791167120) (lf 114912791167120)) (node (lf 141303956283609) (lf 6125039686479826386958) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550627475) (lf 1144027563976278094) (lf 6789194543922755797030) (lf 12550627475)) (node (lf 11511308765289616048152) (lf 9372062977818008420398) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510338127) (lf 1022418281489170468) (lf 6510338127) (lf 6510338127)) (node (lf 3227925) (lf 1153043559927758862) (lf 3227925) (lf 3227925))) (node (node (lf 88255274378863047984037892) (lf 94563100622876) (lf 1153049060572987452) (lf 88255274378863047984037892)) (node (lf 140749837828256) (lf 1026922977138868282) (lf 140749837828256) (lf 140749837828256)) (node (lf 62129454243881) (lf 1044959923018727518) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375437) (lf 7674737328758622568468) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 6789122477532624715798) (lf 77978150488493595035746308)) (node (lf 11745435815) (lf 1144009971319816220) (lf 1153049061109858372) (lf 11745435815)) (node (lf 47834058006599) (lf 1035945568885194828) (lf 47834058006599) (lf 47834058006599)) (node (lf 892971) (lf 666609714825691148) (lf 892971) (lf 892971))) (node (node (lf 9597722763) (lf 113254932381703) (lf 8191147086930162090010) (lf 9597722763)) (node (lf 130304007577741) (lf 139646433460252) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 139646433460320) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 135256306630834) (lf 8191291194421656813580) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 801725406134829203) (lf 927840488210939956) (lf 7674728328156437577760) (lf 801725406134829203)) (node (lf 12550824083) (lf 810743598760230958) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 1022425976996937748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675347516) (lf 7305658328797149446158) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214780943) (lf 136348368306272) (lf 8191201142220318539824) (lf 2214780943)) (node (lf 94905178124558541550600218) (lf 963869282746941492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 827491) (lf 936845486160740400) (lf 827491) (lf 827491)) (node (lf 3326245) (lf 1153006176934510612) (lf 3326245) (lf 3326245)))) (node (node (node (lf 106501) (lf 3457387) (lf 8191102048734865047574) (lf 106501)) (node (lf 7046832169) (lf 1026922976333217820) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 136347764326476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 6936669403027247153164) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136398098436) (lf 136347495137287) (lf 1044919782925123610) (lf 81000834017453136398098436)) (node (lf 34637904994319) (lf 9371756731943835041836) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532684431) (lf 1144050653250650224) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523817079) (lf 7969660050658608447502) (lf 8523817079) (lf 8523817079))) (node (node (lf 14429659287) (lf 963872583764852794) (lf 6789194542823244169252) (lf 14429659287)) (node (lf 101716973625493) (lf 1116988373153185838) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553853078) (lf 1022439171270885398) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249067257) (lf 8191183109130111352846) (lf 17249067257) (lf 17249067257))) (node (node (lf 10551960966120767406094) (lf 125353252061284) (lf 1153024871048380472) (lf 10551960966120767406094)) (node (lf 68723570860061) (lf 1116991671956865076) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003074085041039229124) (lf 1022431477239513148) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211569) (lf 7674584206371291693076) (lf 3211569) (lf 3211569)))) (node (node (node (lf 139271) (lf 3449251) (lf 936831191234363414) (lf 139271)) (node (lf 3959775267) (lf 1026933971449659420) (lf 3959775267) (lf 3959775267)) (node (lf 14027399365) (lf 9371981930616901648462) (lf 14027399365) (lf 14027399365)) (node (lf 7584211023) (lf 7969714092754625363980) (lf 7584211023) (lf 7584211023))) (node (node (lf 927837190347636870) (lf 94566926254124) (lf 6494001599448057430048) (lf 927837190347636870)) (node (lf 8781442908838841073806) (lf 9150512896649229615148) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843418185) (lf 1022431474018287628) (lf 62127843418185) (lf 62127843418185)) (node (lf 2039929) (lf 1153003977508569102) (lf 2039929) (lf 2039929))) (node (node (lf 12416393367) (lf 136348368306252) (lf 1153024869706203172) (lf 12416393367)) (node (lf 101167016493206) (lf 95665833902126) (lf 101167016493206) (lf 101167016493206)) (node (lf 16711884953) (lf 1022418281220735008) (lf 16711884953) (lf 16711884953)) (node (lf 3260681) (lf 7674728318260832927758) (lf 3260681) (lf 3260681))) (node (node (lf 11476967587) (lf 139646903238768) (lf 140750105329724) (lf 11476967587)) (node (lf 17248526521) (lf 9371873833230728282170) (lf 17248526521) (lf 17248526521)) (node (lf 135805189808295) (lf 1022431477910601798) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522875) (lf 7674692292762348781588) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1187973) (lf 3473791) (lf 6051252716781923729434) (lf 1187973)) (node (lf 33538393350157) (lf 8322285596) (lf 33538393350157) (lf 33538393350157)) (node (lf 42336231399437) (lf 1144031961552912470) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510992464) (lf 1153018271025725452) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715085) (lf 95663954444293) (lf 8191183119025716002848) (lf 10805715085)) (node (lf 11879702673) (lf 1026915281362780204) (lf 11879702673) (lf 11879702673)) (node (lf 2007257) (lf 936826794463068174) (lf 2007257) (lf 2007257)) (node (lf 141303956185273) (lf 720654009865863182) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888236557) (lf 1026938371710943318) (lf 1153018272770555942) (lf 18143888236557)) (node (lf 12416622761) (lf 837768493180338228) (lf 12416622761) (lf 12416622761)) (node (lf 8523604055) (lf 936838889090973732) (lf 8523604055) (lf 8523604055)) (node (lf 3162391) (lf 675621312126959636) (lf 3162391) (lf 3162391))) (node (node (lf 125906229436579) (lf 1035922479140667420) (lf 1044949469739221054) (lf 125906229436579)) (node (lf 5033730115) (lf 9150620990736868098106) (lf 5033730115) (lf 5033730115)) (node (lf 62129454227497) (lf 5903597691702104670220) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408207) (lf 8191327227616722354196) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 6493947550754970746902) (lf 548869)) (node (lf 8412490009117514285188) (lf 810743593928343580) (lf 1044957166320730174) (lf 8412490009117514285188)) (node (lf 1613893) (lf 1144016568390123578) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 639588117061419020) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1384593) (lf 94560953008133) (lf 720660606935629850) (lf 1384593)) (node (lf 97318390292645) (lf 125352647884828) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386380) (lf 1117018059967332448) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958547) (lf 846753699920838668) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 95666438012974) (lf 7969840204539308245024) (lf 14027202705)) (node (lf 3959857203) (lf 94566322405420) (lf 3959857203) (lf 3959857203)) (node (lf 2007237) (lf 1044959917650018318) (lf 2007237) (lf 2007237)) (node (lf 9445854497302812229816) (lf 8191075022739054264334) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 18143888187405) (lf 117656804786262) (lf 999890383050096678) (lf 18143888187405)) (node (lf 16711622825) (lf 9371783757939645825076) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579599) (lf 1022413883576811558) (lf 140202699579599) (lf 140202699579599)) (node (lf 3522845) (lf 5903651739295679725588) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138823) (lf 3391845) (lf 7674566193072293806102) (lf 1138823)) (node (lf 15503581351) (lf 98962489376796) (lf 8191327255104513048646) (lf 15503581351)) (node (lf 98531217821732469624815622) (lf 125351037239372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 8559955859918876213260) (lf 1958125) (lf 1958125))) (node (node (lf 11476787339) (lf 6442680327) (lf 8191183115727181119514) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 9150368781461153497132) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609573945543) (lf 1144039658134306916) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389566565) (lf 1153043559793541132) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182728842672787832836) (lf 1035926877187244037) (lf 7969930276531855818784) (lf 10182728842672787832836)) (node (lf 33538661720085) (lf 837765194645454894) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653084887) (lf 140752723279892) (lf 135804653084887) (lf 135804653084887)) (node (lf 14093884496544365527102) (lf 6789194530728616263694) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6375858209) (lf 139646433230853) (lf 7674728336952530599984) (lf 6375858209)) (node (lf 103366643826858) (lf 1116991671688233012) (lf 103366643826858) (lf 103366643826858)) (node (lf 1859747) (lf 140749300326448) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 6936696429023057936404) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1220741) (lf 3457393) (lf 6936804516513626652694) (lf 1220741)) (node (lf 15637749927) (lf 1144016568389681180) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 963883577471844430) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 8191048000041778364428) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 9060712476) (lf 8191327230915257237530) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 9150422824656682041388) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125297806) (lf 1022399588180606988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986798679) (lf 5903633721598635327502) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797335) (lf 1144016568860000314) (lf 8560081973902582349860) (lf 2214797335)) (node (lf 9002857885867424759956) (lf 9150512897748741242926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769417) (lf 1022418280818081818) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 8191201123528620867598) (lf 3227907) (lf 3227907))) (node (node (lf 6509830173) (lf 126452897808486) (lf 1153029269094957112) (lf 6509830173)) (node (lf 12685107381) (lf 102261024456762) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 114355853721662) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 7674638249566820237332) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204817) (lf 3375485) (lf 8191237156723686408214) (lf 204817)) (node (lf 11745452195) (lf 1144027563506122780) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 1144027563506499662) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 6936714439023520940044) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 1116987274514333740) (lf 8560036935707285307424) (lf 5435957263)) (node (lf 62125695688749) (lf 963864885774172204) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192721) (lf 1022398488803180558) (lf 62128917192721) (lf 62128917192721)) (node (lf 113643491687329514818043960) (lf 693632412101591054) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12416458905) (lf 113258623926350) (lf 7674737337554715590692) (lf 12416458905)) (node (lf 135251876954262) (lf 9150620984139798331438) (lf 135251876954262) (lf 135251876954262)) (node (lf 14966939803) (lf 1022431475360464928) (lf 14966939803) (lf 14966939803)) (node (lf 3260685) (lf 7969930266636251168782) (lf 3260685) (lf 3260685))) (node (node (lf 8338730055520019054755) (lf 1144050653720461432) (lf 1153030368875036732) (lf 8338730055520019054755)) (node (lf 17248493745) (lf 963872583160873018) (lf 17248493745) (lf 17248493745)) (node (lf 1908841) (lf 1022439175163199568) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 882786895388983316) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548871) (lf 3227993) (lf 7305604289999667413014) (lf 548871)) (node (lf 1368103) (lf 963865983540641820) (lf 8191246189211708604484) (lf 1368103)) (node (lf 11953832472922519257092) (lf 963883575726948428) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1117020816129425576) (lf 5682263784414951669772) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1646761) (lf 98964972404764) (lf 8191075029336124031002) (lf 1646761)) (node (lf 95119232770189) (lf 126452159528988) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523139655) (lf 126452159529056) (lf 44535523139655) (lf 44535523139655)) (node (lf 111830139851395718072385586) (lf 8560136003903971360780) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 95665833492485) (lf 882793492458749984) (lf 1812111379)) (node (lf 12550840499) (lf 1144008871808827436) (lf 12550840499) (lf 12550840499)) (node (lf 134154915709076) (lf 1022405086275698708) (lf 134154915709076) (lf 134154915709076)) (node (lf 1024123) (lf 7305649321597894688782) (lf 1024123) (lf 1024123))) (node (node (lf 10478020867438799962132) (lf 1144031962157006934) (lf 8560226090190170095654) (lf 10478020867438799962132)) (node (lf 136901614280857) (lf 98963563315252) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332689952801) (lf 1022425978204897318) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211553) (lf 6936669407425293664276) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3424615) (lf 1153009475603660822) (lf 1335435)) (node (lf 3288670247) (lf 1116991671687872540) (lf 8560262142076933308496) (lf 3288670247)) (node (lf 127007486173379) (lf 139646433230924) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958115) (lf 675616914080448524) (lf 1958115) (lf 1958115))) (node (node (lf 7453250302387237781643) (lf 126450682527749) (lf 7969840201240773361690) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 7600869300864496861228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609573945487) (lf 1117019159479058534) (lf 122609573945487) (lf 122609573945487)) (node (lf 16712114405) (lf 6124985643284297842702) (lf 16712114405) (lf 16712114405))) (node (node (lf 12147957909) (lf 1116991672560844852) (lf 8191327234213792120864) (lf 12147957909)) (node (lf 93091568025196665124454420) (lf 837765196524503086) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 1022408384944848918) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358887647) (lf 8191147080333092323342) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4228079631) (lf 1035953265466703877) (lf 1153035865627951152) (lf 4228079631)) (node (lf 102816283967642) (lf 1026919678603984948) (lf 102816283967642) (lf 102816283967642)) (node (lf 107598678076773038304280612) (lf 1022424879901212728) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 7969714097152671875092) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3424627) (lf 7231970436092025864214) (lf 188423)) (node (lf 12416589993) (lf 126450682920988) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 113257214640206) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 6125039685380314759180) (lf 8389500973) (lf 8389500973))) (node (node (lf 96216999387275) (lf 783720902088310828) (lf 6125057710773940551712) (lf 96216999387275)) (node (lf 97318524477583) (lf 963864884029259820) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412365) (lf 1022408384273760268) (lf 53331750412365) (lf 53331750412365)) (node (lf 2040055) (lf 6936651389728249266190) (lf 2040055) (lf 2040055))) (node (node (lf 3825410069) (lf 117656804573260) (lf 7674674287159932289060) (lf 3825410069)) (node (lf 12416606375) (lf 963865985285799982) (lf 12416606375) (lf 12416606375)) (node (lf 12691900407449987383320) (lf 1022431474957811738) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3449251) (lf 891790796243058702) (lf 3449251) (lf 3449251))) (node (node (lf 53328528777233) (lf 1144040758115811430) (lf 1153040264211398712) (lf 53328528777233)) (node (lf 103916332548268) (lf 102262903504954) (lf 103916332548268) (lf 103916332548268)) (node (lf 108202919607636519910162470) (lf 17180680254) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3277113) (lf 828743699457835028) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598041) (lf 3473789) (lf 1153035863883120662) (lf 598041)) (node (lf 12550758539) (lf 1117010363385823260) (lf 12550758539) (lf 12550758539)) (node (lf 5302214667) (lf 9150611998930776129622) (lf 5302214667) (lf 5302214667)) (node (lf 16040911055) (lf 8191093036038052151308) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 837765192095219717) (lf 7674638256163890004000) (lf 3288604689)) (node (lf 62125695672337) (lf 94565516967980) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912791167120) (lf 792711606386950158) (lf 114912791167120) (lf 114912791167120)) (node (lf 136905775456473) (lf 8559982882616152113166) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1946378259) (lf 113258758275150) (lf 1153040262869221412) (lf 1946378259)) (node (lf 1405154423310975000) (lf 95665834033198) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 69825498701911) (lf 140752723378208) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244303) (lf 8560262105793049591822) (lf 3244303) (lf 3244303))) (node (node (lf 55528894308389) (lf 783720896249823260) (lf 1153040264479834172) (lf 55528894308389)) (node (lf 140750106329264) (lf 102262903668794) (lf 140750106329264) (lf 140750106329264)) (node (lf 57731273498665) (lf 1022439175700070488) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211591) (lf 140747420975124) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 8559982887014198624278) (lf 286739)) (node (lf 88859811084653856798556166) (lf 95665028186140) (lf 8560226106682844512324) (lf 88859811084653856798556166)) (node (lf 15369576645) (lf 113258019799116) (lf 15369576645) (lf 15369576645)) (node (lf 1117020815994978472) (lf 6493920523659648335884) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1812045835) (lf 8926101532) (lf 6936768489915630878746) (lf 1812045835)) (node (lf 130304007577765) (lf 139646433361948) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 139646433362016) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023651) (lf 999876089398935564) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 1144009971319816199) (lf 999887084515213344) (lf 10403111059)) (node (lf 1466531) (lf 810743596881182766) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 1022420479438716948) (lf 52232775720983) (lf 52232775720983)) (node (lf 14020088513050675347516) (lf 1153011674090078222) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214813711) (lf 8926396512) (lf 8191183127821809025072) (lf 2214813711)) (node (lf 34638710399003) (lf 927840486801653812) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401457250336) (lf 1022418282294476848) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227941) (lf 7969687075554907602964) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3342697) (lf 8191093041535610290198) (lf 1597603)) (node (lf 3825541157) (lf 927843783054671900) (lf 1153043564893814872) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 136347495825484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859755) (lf 6125012663782550487052) (lf 1859755) (lf 1859755))) (node (node (lf 80999653353768227677749252) (lf 9060614172) (lf 936833390257618970) (lf 80999653353768227677749252)) (node (lf 26941189349391) (lf 810742498443296812) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609439694991) (lf 9372063008604333998182) (lf 122609439694991) (lf 122609439694991)) (node (lf 16443547829) (lf 666610814337318926) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838659603) (lf 1144013270325116980) (lf 1153043561135718432) (lf 5838659603)) (node (lf 99517816152213) (lf 95663954690094) (lf 99517816152213) (lf 99517816152213)) (node (lf 999917878962077846) (lf 1022425977131155478) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 140754603131102) (lf 828740400922951694) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 6375530511) (lf 1117018059967332357) (lf 7969840217733447778360) (lf 6375530511)) (node (lf 68723570860085) (lf 1116991671688364084) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705812644005) (lf 1044959920468590648) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457327) (lf 6493992585651732906004) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1237127) (lf 3375481) (lf 8191201127926667378710) (lf 1237127)) (node (lf 3154485291) (lf 139646433067036) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 1026933972255146062) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 720652910354235404) (lf 1957999) (lf 1957999))) (node (node (lf 927820697673220230) (lf 94563100622855) (lf 7231862355198526914592) (lf 927820697673220230)) (node (lf 131403384938639) (lf 927836087681400876) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 124803965501452) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781975) (lf 7969669057857863204878) (lf 16577781975) (lf 16577781975))) (node (node (lf 5973155865) (lf 126452763508812) (lf 7674692301558441803812) (lf 5973155865)) (node (lf 16577405079) (lf 1035923578652721198) (lf 16577405079) (lf 16577405079)) (node (lf 136903762043081) (lf 1022407286104293408) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178761) (lf 1044913185855356942) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 136348502524016) (lf 936852081955291196) (lf 2617548835)) (node (lf 8523341871) (lf 927843785336537146) (lf 8523341871) (lf 8523341871)) (node (lf 135805324288199) (lf 1022439174357893188) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440955) (lf 1153022669609173012) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253511) (lf 3383707) (lf 8560289131788860375062) (lf 1253511)) (node (lf 33538124898317) (lf 126450683084828) (lf 33538124898317) (lf 33538124898317)) (node (lf 1663171) (lf 9371981935014948159574) (lf 1663171) (lf 1663171)) (node (lf 16040714415) (lf 792710504392294412) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715087) (lf 95666437718062) (lf 828750296527601696) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 8486529189186280128556) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14027391120) (lf 124804099719182) (lf 14027391120) (lf 14027391120)) (node (lf 136905641238745) (lf 6493974567954688507918) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550627467) (lf 1144027564110495822) (lf 6936768496512700645414) (lf 12550627467)) (node (lf 1405189058262794264) (lf 1144009971320455214) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8523620447) (lf 1022420480512458788) (lf 8523620447) (lf 8523620447)) (node (lf 3277077) (lf 1153049057485979662) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414891845003001860) (lf 963864884028997660) (lf 999907975236206654) (lf 88255274414891845003001860)) (node (lf 1153024871049330848) (lf 9150611983537613340730) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 66527500754985) (lf 140752723886174) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391821) (lf 8191291198819703324692) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 6936696430122569564182) (lf 1138821)) (node (lf 15503532199) (lf 837768490630152220) (lf 7969930297422576746566) (lf 15503532199)) (node (lf 56630151028807) (lf 117655261069388) (lf 56630151028807) (lf 56630151028807)) (node (lf 909387) (lf 7231790286609372577804) (lf 909387) (lf 909387))) (node (node (lf 10403029131) (lf 117653515763717) (lf 1153018271965249562) (lf 10403029131)) (node (lf 103915460010125) (lf 6641611587432091074604) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929432590) (lf 9150621013826612281444) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 8560226075896518934540) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 963869285229969460) (lf 8191237162221244547104) (lf 1220629)) (node (lf 1482805) (lf 9371756733043346669614) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1022431474555158548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 7674593210272011567118) (lf 2089087) (lf 2089087))) (node (node (lf 4228128791) (lf 136348502524000) (lf 1153024870511509552) (lf 4228128791)) (node (lf 94905178115550791936065562) (lf 963869283820683316) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 843875) (lf 1022431476434206768) (lf 843875) (lf 843875)) (node (lf 3162407) (lf 6051252713483388846100) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3285391) (lf 6936768487716607623190) (lf 172037)) (node (lf 7046897705) (lf 1035930175722176540) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 139646433460300) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 693631312589963276) (lf 7584194661) (lf 7584194661))) (node (node (lf 774698310208405636) (lf 136348502523932) (lf 140747823628314) (lf 774698310208405636)) (node (lf 34637770711055) (lf 837764095133827116) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491791) (lf 139646433460336) (lf 131406606491791) (lf 131406606491791)) (node (lf 8121147495) (lf 8191020979543525720078) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429642899) (lf 102263507648570) (lf 6936768495413189017636) (lf 14429642899)) (node (lf 103915996881045) (lf 1144009971320061998) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 1044959918186889238) (lf 1777753) (lf 1777753)) (node (lf 17249059064) (lf 8560117990604973473806) (lf 17249059064) (lf 17249059064))) (node (node (lf 10551960982613844508694) (lf 1144039658604183652) (lf 999900278654746680) (lf 10551960982613844508694)) (node (lf 33538661785629) (lf 9372062981116543303732) (lf 33538661785629) (lf 33538661785629)) (node (lf 9003074085041039229092) (lf 1022435875286089788) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244337) (lf 747678906165018644) (lf 3244337) (lf 3244337)))) (node (node (node (lf 204807) (lf 3473785) (lf 972859988790198294) (lf 204807)) (node (lf 11745468587) (lf 1035941170838618140) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 1117005965339525198) (lf 14564270277) (lf 14564270277)) (node (lf 7584210991) (lf 8191075021639542636556) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 1026915281966759980) (lf 6789149504627947126816) (lf 1187857)) (node (lf 1071953480082866318) (lf 927836089560449068) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 62128917192781) (lf 1022435872064864268) (lf 62128917192781) (lf 62128917192781)) (node (lf 66527500640313) (lf 5903651735997144842254) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563877015) (lf 8926494796) (lf 999889283538468900) (lf 14563877015)) (node (lf 135252279705766) (lf 1144009971320225838) (lf 135252279705766) (lf 135252279705766)) (node (lf 1117012018962432152) (lf 1022420480244023328) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3293449) (lf 8191237152325639897102) (lf 3293449) (lf 3293449))) (node (node (lf 12013838499) (lf 139646433361927) (lf 7674728343549600366652) (lf 12013838499)) (node (lf 12685025441) (lf 963872581281824826) (lf 12685025441) (lf 12685025441)) (node (lf 9076870068535266394310) (lf 1022435875957178438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3350935) (lf 7969840197942238478356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253509) (lf 3506559) (lf 6125039693076896153626) (lf 1253509)) (node (lf 33538124849165) (lf 139646433230876) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 1117010363654537302) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992432) (lf 6936804511016068513804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 95666437881902) (lf 8560118000500578123808) (lf 11879456909)) (node (lf 11879686313) (lf 9371972904725949218860) (lf 11879686313) (lf 11879686313)) (node (lf 1777813) (lf 1022431474152505358) (lf 1777813) (lf 1777813)) (node (lf 141303956054201) (lf 7231844330904412749838) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 33537319477275) (lf 1026938371845161046) (lf 8560118003799113007142) (lf 33537319477275)) (node (lf 16711622837) (lf 8486340042399976734772) (lf 16711622837) (lf 16711622837)) (node (lf 8523604047) (lf 1022431475628900388) (lf 8523604047) (lf 8523604047)) (node (lf 3211543) (lf 7674521155976508391444) (lf 3211543) (lf 3211543))) (node (node (lf 99517413531813) (lf 94565516541980) (lf 140751447654462) (lf 99517413531813)) (node (lf 5033746499) (lf 1035930177198932026) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738601) (lf 6124958620587021942796) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440975) (lf 1153040261795479572) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 90119) (lf 3473751) (lf 6789095455934860443670) (lf 90119)) (node (lf 8412526037914533249156) (lf 837765192095219740) (lf 140752387293246) (lf 8412526037914533249156)) (node (lf 42336097181763) (lf 1116994970491748410) (lf 42336097181763) (lf 42336097181763)) (node (lf 128108608659625) (lf 7674485122781442850828) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1646737) (lf 94567060045852) (lf 7305631313796454940698) (lf 1646737)) (node (lf 103915728511147) (lf 1144039658134208540) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124496039062568972) (lf 1144039658134208608) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958515) (lf 7674692288364302270476) (lf 958515) (lf 958515))) (node (node (lf 7674638256168252850316) (lf 95665028186119) (lf 8191201133424225517600) (lf 7674638256168252850316)) (node (lf 3557187619) (lf 1144008871808729132) (lf 3557187619) (lf 3557187619)) (node (lf 1613973) (lf 140752723230734) (lf 1613973) (lf 1613973)) (node (lf 9187586568371679461560) (lf 8560009904213916385294) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 33537319477269) (lf 1117010364392734806) (lf 140748628934694) (lf 33537319477269)) (node (lf 12416622761) (lf 927840484519936052) (lf 12416622761) (lf 12416622761)) (node (lf 139652943757518) (lf 1022418281623388198) (lf 139652943757518) (lf 139652943757518)) (node (lf 3359007) (lf 6125012668180596998164) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1204359) (lf 3424613) (lf 7969714098252183502870) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1026919677798285340) (lf 8560262136579375169606) (lf 8486285992611741450374)) (node (lf 118210990497987) (lf 7516979276) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941731) (lf 1153002877862707212) (lf 1941731) (lf 1941731))) (node (node (lf 13624270987) (lf 9060483100) (lf 1153022670011826202) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 783720901484331052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967751) (lf 1117018060235931748) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389566517) (lf 1153049057351761932) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182836929063844724740) (lf 1035926879268028468) (lf 8191291205416773091360) (lf 10182836929063844724740)) (node (lf 64324987297813) (lf 8412553062806469427246) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881943) (lf 1022401787874983958) (lf 122610110881943) (lf 122610110881943)) (node (lf 115457101795695841518534718) (lf 6936768483318561112078) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1812127759) (lf 139646903238752) (lf 1153029268558086192) (lf 1812127759)) (node (lf 103366643826842) (lf 98964368785460) (lf 103366643826842) (lf 103366643826842)) (node (lf 1876069) (lf 140752723509296) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 720657308400746516) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1351813) (lf 3482023) (lf 828744798969462806) (lf 1351813)) (node (lf 11879653541) (lf 113254932774940) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 9150548944137946316878) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 8559982881516640485388) (lf 7315693645) (lf 7315693645))) (node (node (lf 3154239499) (lf 139646432673797) (lf 1153040262198132762) (lf 3154239499)) (node (lf 91277957943849737030778894) (lf 837764097012875308) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125265038) (lf 1022401787203895308) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114800375) (lf 6124994650483552600078) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825410071) (lf 1144016568389681159) (lf 1153018272636338212) (lf 3825410071)) (node (lf 9002839869819446395028) (lf 927837189072076846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210438467608) (lf 1022420479841370138) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260675) (lf 8560136005003482988558) (lf 3260675) (lf 3260675))) (node (node (lf 6509830169) (lf 1117019159478976517) (lf 7969930289725995352120) (lf 6509830169)) (node (lf 12685107373) (lf 1035930175722324026) (lf 12685107373) (lf 12685107373)) (node (lf 57731273252903) (lf 124808529051710) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178809) (lf 8191147083631627206676) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335889) (lf 3391869) (lf 8191246163922941165590) (lf 335889)) (node (lf 12550791339) (lf 117654187327516) (lf 12550791339) (lf 12550791339)) (node (lf 5302231115) (lf 117655261151318) (lf 5302231115) (lf 5302231115)) (node (lf 8523735087) (lf 738667308863750156) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731789) (lf 94566926483500) (lf 6789194540624220913696) (lf 2214731789)) (node (lf 62125695688745) (lf 9150548925446248644652) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553310987325458780586000) (lf 1022399588314824718) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13872496542763149099064) (lf 7674539167076483022862) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14563942553) (lf 113258758144078) (lf 8191291207615796346916) (lf 14563942553)) (node (lf 1515577) (lf 1035923580129165358) (lf 1515577) (lf 1515577)) (node (lf 14899822746) (lf 1022435873407041568) (lf 14899822746) (lf 14899822746)) (node (lf 3293453) (lf 8191291195521168441358) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 139646433460229) (lf 8191291220809935880252) (lf 1351717)) (node (lf 17248493729) (lf 1035930175722487866) (lf 17248493729) (lf 17248493729)) (node (lf 62129454243941) (lf 1044959922079203408) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260741) (lf 936830091722735636) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 7674539171474529533974) (lf 155659)) (node (lf 56628003282983) (lf 95663954444316) (lf 8560181070686570725444) (lf 56628003282983)) (node (lf 97926681079912863791333380) (lf 1026933971449659468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1049465172316979368) (lf 5903624713299868942348) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7379454317793767374980) (lf 98959536390151) (lf 8560009910810986151962) (lf 7379454317793767374980)) (node (lf 103915460059277) (lf 1144040757645852700) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784583) (lf 1144040757645852768) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023669) (lf 1153024868095590412) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 95666438111278) (lf 891800691847708704) (lf 10134659219)) (node (lf 12148170915) (lf 6862999539014284247086) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1022407285298987028) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 7674584203072756809742) (lf 1040507) (lf 1040507))) (node (node (lf 10478020867438799962124) (lf 125353251864672) (lf 1153049059096592422) (lf 10478020867438799962124)) (node (lf 16711622825) (lf 1116991671688069172) (lf 16711622825) (lf 16711622825)) (node (lf 53332287299617) (lf 1022431475763118118) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244321) (lf 693635710636474388) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3457383) (lf 6789140491931134230550) (lf 1597579)) (node (lf 3825541159) (lf 98964368424988) (lf 1153040265822011472) (lf 3825541159)) (node (lf 127008023044291) (lf 125352647884876) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958091) (lf 7674521151578461880332) (lf 1958091) (lf 1958091))) (node (node (lf 1155085) (lf 126452897726492) (lf 8191201130125690634266) (lf 1155085)) (node (lf 1433647) (lf 7896017206044386557996) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 126452159610982) (lf 131405666967695) (lf 131405666967695)) (node (lf 2040053) (lf 6493920524759159963662) (lf 2040053) (lf 2040053))) (node (node (lf 810731505810817156) (lf 1116991671687872519) (lf 8560262115688654241824) (lf 810731505810817156)) (node (lf 101716973740197) (lf 9371783754641110941742) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 1022418280549646358) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310388959) (lf 8560081961807954444302) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375563279) (lf 1035953267547095140) (lf 1153043562209460272) (lf 6375563279)) (node (lf 1548349) (lf 9150611980239078457396) (lf 1548349) (lf 1548349)) (node (lf 107598678076771388835266596) (lf 1022425979412856888) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359023) (lf 8191075026037589147668) (lf 3359023) (lf 3359023)))) (node (node (node (lf 319495) (lf 3195253) (lf 7305757412386998288406) (lf 319495)) (node (lf 15637815465) (lf 7516815388) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 1117005965339394126) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 6493974566855176880140) (lf 7315497005) (lf 7315497005))) (node (node (lf 113811198713999) (lf 810742499852582956) (lf 6493992592248802672672) (lf 113811198713999)) (node (lf 131403519221927) (lf 94564443062316) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434573) (lf 1022413881831981068) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114783975) (lf 675618013592076302) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893717) (lf 8926265420) (lf 8560118002699601379364) (lf 5972893717)) (node (lf 12416606359) (lf 9150548926545760272430) (lf 12416606359) (lf 12416606359)) (node (lf 14564384969) (lf 1022435873004388378) (lf 14564384969) (lf 14564384969)) (node (lf 3482023) (lf 936826793187852302) (lf 3482023) (lf 3482023))) (node (node (lf 10625756950164750401552) (lf 136347495825413) (lf 8560289150480558047288) (lf 10625756950164750401552)) (node (lf 4228341807) (lf 1144016568389828666) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563297027211302) (lf 1022425980218163268) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309881) (lf 7674674278363839266836) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598057) (lf 3506557) (lf 8191327228716233981974) (lf 598057)) (node (lf 1417261) (lf 117656066375708) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 9371972927815693402198) (lf 13893198019) (lf 13893198019)) (node (lf 16040911023) (lf 1153011673955860492) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 837765197128482862) (lf 8191147090228696973344) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 1116987273641721900) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912791167120) (lf 1022413881966198798) (lf 114912791167120) (lf 114912791167120)) (node (lf 136905775325369) (lf 1153006176531857422) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1946378251) (lf 1117005966212005966) (lf 1153043561404153892) (lf 1946378251)) (node (lf 1405189058262892584) (lf 1144009971320356910) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 6510338135) (lf 1022408385884373028) (lf 6510338135) (lf 6510338135)) (node (lf 3178773) (lf 1153040261392826382) (lf 3178773) (lf 3178773))) (node (node (lf 55528894341157) (lf 810742494416699420) (lf 8560289152679581302844) (lf 55528894341157)) (node (lf 140750106329248) (lf 1144016568389992506) (lf 140750106329248) (lf 140750106329248)) (node (lf 66528037642343) (lf 1044959922616074328) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260743) (lf 7674728321559367811092) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 1153006177068728342) (lf 548883)) (node (lf 10847144904496058220550) (lf 1116988373152940060) (lf 1153035866970128452) (lf 10847144904496058220550)) (node (lf 1026930679425286276) (lf 1144027563506122828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909421) (lf 6789068428839538032652) (lf 909421) (lf 909421))) (node (node (lf 2885787659) (lf 113254932381701) (lf 792718200973688858) (lf 2885787659)) (node (lf 103915728511117) (lf 136347764326428) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 136347764326496) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023603) (lf 1044912086343729164) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 837768495663366196) (lf 1044923081460006944) (lf 12013723795)) (node (lf 1466515) (lf 810743597954924590) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 124804502372372) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065756220) (lf 6789149494732342476814) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 4228128795) (lf 7516979207) (lf 8560118009296671146032) (lf 4228128795)) (node (lf 94905178124558541550665770) (lf 9150512901047276126260) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12986944728738332016672) (lf 1022420481317765168) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3260709) (lf 8191048004439824875540) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 1153011674626949142) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 963872580610506780) (lf 1153049062854688862) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 8322416716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 6493947545257412608012) (lf 1663147) (lf 1663147))) (node (node (lf 81000833945388945089052676) (lf 136347495137285) (lf 972862187813453850) (lf 81000833945388945089052676)) (node (lf 34637904994343) (lf 9150395803058917769260) (lf 34637904994343) (lf 34637904994343)) (node (lf 131406606491847) (lf 1144040757646032998) (lf 131406606491847) (lf 131406606491847)) (node (lf 2007221) (lf 7305577264003856629774) (lf 2007221) (lf 2007221))) (node (node (lf 10256777027746147745798) (lf 102263507484730) (lf 1153049058693939232) (lf 10256777027746147745798)) (node (lf 103916265447589) (lf 1026916379263598638) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568621101206) (lf 1022431474689376278) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 140754603065566) (lf 7305739393590442262542) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 6375858199) (lf 1117018060839911524) (lf 8191201146618365050936) (lf 6375858199)) (node (lf 33539064438813) (lf 98964368916532) (lf 33539064438813) (lf 33539064438813)) (node (lf 128108474179749) (lf 140752723574840) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506479) (lf 6936714443421567451156) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1368199) (lf 3408249) (lf 8560136009401529499670) (lf 1368199)) (node (lf 3959791659) (lf 963883575726948380) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 9371972923417646891086) (lf 14564270279) (lf 14564270279)) (node (lf 7584211047) (lf 7231844329804901122060) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600842263877932630150) (lf 927836090164428844) (lf 8191093047033168429088) (lf 7600842263877932630150)) (node (lf 792729753094504590) (lf 8412643133699505373228) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 53331750412305) (lf 1022424876948422668) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023655) (lf 8191029986742780477454) (lf 2023655) (lf 2023655))) (node (node (lf 10268893333) (lf 8926396492) (lf 7969840206738331500580) (lf 10268893333)) (node (lf 12013854871) (lf 95665028595758) (lf 12013854871) (lf 12013854871)) (node (lf 136903762043033) (lf 1022408385615937568) (lf 136903762043033) (lf 136903762043033)) (node (lf 3211529) (lf 140747018321934) (lf 3211529) (lf 3211529))) (node (node (lf 3422855203) (lf 8926494832) (lf 999902477678002236) (lf 3422855203)) (node (lf 12685090993) (lf 9150512904345811009594) (lf 12685090993) (lf 12685090993)) (node (lf 128108608413863) (lf 1044959921273897028) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473723) (lf 846758097967349780) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384583) (lf 3408255) (lf 1153043560464629782) (lf 1384583)) (node (lf 33538393350181) (lf 7516979228) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663115) (lf 1117010363386036310) (lf 1663115) (lf 1663115)) (node (lf 1144045712428351662) (lf 7674638245168773726220) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 11879456911) (lf 927837189676056622) (lf 7674674284960909033504) (lf 11879456911)) (node (lf 11879702701) (lf 1026915280557473836) (lf 11879702701) (lf 11879702701)) (node (lf 5839151123) (lf 1022424877082640398) (lf 5839151123) (lf 5839151123)) (node (lf 136905641238713) (lf 6789122473134578204686) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102264984453258) (lf 117656670437462) (lf 8191147093527231856678) (lf 102264984453258)) (node (lf 11511308765289616048152) (lf 837768491838160948) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364418639) (lf 124805576114212) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293461) (lf 5903633724897170210836) (lf 3293461) (lf 3293461))) (node (node (lf 88255274414894044227608580) (lf 94564442800156) (lf 972891874627551294) (lf 88255274414894044227608580)) (node (lf 1597507) (lf 9371972912422530613306) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 140753059471464) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457357) (lf 8560226080294565445652) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 720658407912374294) (lf 1204357)) (node (lf 11745419427) (lf 98961147199516) (lf 8191291226307494019142) (lf 11745419427)) (node (lf 56630687948871) (lf 1117010363385823308) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 7674512144379207122956) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 117653515763719) (lf 6936804518712649908250) (lf 11476770955)) (node (lf 130304812884133) (lf 6862972516317008347180) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644899552838074382) (lf 1035953266943115364) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389599349) (lf 1153035863212032012) (lf 8389599349) (lf 8389599349))) (node (node (lf 29139004465171) (lf 98964972765236) (lf 8560172043696106668064) (lf 29139004465171)) (node (lf 33538930286629) (lf 837765193303277614) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215052822) (lf 1022435872601735188) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14093884496544902529118) (lf 8191102044336818536462) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375612439) (lf 8322285573) (lf 999895880608235568) (lf 6375612439)) (node (lf 94905178124557991190806554) (lf 9150548929844295155764) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876195) (lf 936845487771353136) (lf 1876195) (lf 1876195)) (node (lf 3211559) (lf 6125039689778361270292) (lf 3211559) (lf 3211559)))) (node (node (node (lf 303109) (lf 3375473) (lf 792716001950433302) (lf 303109)) (node (lf 11342766245) (lf 102262098051100) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 963883576398102606) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 7305604284502109274124) (lf 8389533805) (lf 8389533805))) (node (node (lf 79174300680324) (lf 8321728517) (lf 8191291202118238208026) (lf 79174300680324)) (node (lf 91277957943850287122169894) (lf 8412553061706957799468) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297862) (lf 1144050653250683000) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147479) (lf 8559955861018387841038) (lf 8121147479) (lf 8121147479))) (node (node (lf 963853893275631750) (lf 102262098051079) (lf 792723698531827748) (lf 963853893275631750)) (node (lf 134702322458773) (lf 927837187193028654) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348809) (lf 140752723296278) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 1153022669206519822) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613844508686) (lf 1144039658738401380) (lf 1044936275599540280) (lf 10551960982613844508686)) (node (lf 68723570810925) (lf 1144013269855338548) (lf 68723570810925) (lf 68723570810925)) (node (lf 8707908163813707907236) (lf 1044959920737026108) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309873) (lf 6789194534027151147028) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335879) (lf 3506553) (lf 999881586957074454) (lf 335879)) (node (lf 11611234467) (lf 113257214492700) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 113258020077646) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 8560009903114404757516) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 1035922479140667397) (lf 747685503234785312) (lf 1140973581)) (node (lf 1071953480082833550) (lf 9371873825534146887724) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 53331750395921) (lf 1022439170599796748) (lf 53331750395921) (lf 53331750395921)) (node (lf 13872496543863466164312) (lf 6493947546356924235790) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805780629) (lf 139646903238732) (lf 1044925280483262500) (lf 10805780629)) (node (lf 135252279705750) (lf 9150611976940543574062) (lf 135252279705750) (lf 135252279705750)) (node (lf 1827019) (lf 124805307678752) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 1153029266276384782) (lf 3326217) (lf 3326217))) (node (node (lf 11476983971) (lf 139647037456496) (lf 8191237177614407335996) (lf 11476983971)) (node (lf 17248526513) (lf 8486466146488078221370) (lf 17248526513) (lf 17248526513)) (node (lf 9076870068535266394278) (lf 1022439174492110918) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 8191201126827155750932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384581) (lf 3539327) (lf 6493974574551758274586) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 1035953265466703900) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531386436) (lf 9372062999808240975958) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510795824) (lf 7674674273965792755724) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940557) (lf 95663954444295) (lf 1153022670414479392) (lf 14026940557)) (node (lf 11879686289) (lf 1035922479812231212) (lf 11879686289) (lf 11879686289)) (node (lf 16443449541) (lf 1022435872199081998) (lf 16443449541) (lf 16443449541)) (node (lf 136904835801273) (lf 7305631307199385174030) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15944730714125) (lf 1035945570965700694) (lf 846767993571999782) (lf 15944730714125)) (node (lf 1515689) (lf 837768494254080052) (lf 1515689) (lf 1515689)) (node (lf 14967038159) (lf 1022435873675477028) (lf 14967038159) (lf 14967038159)) (node (lf 3277079) (lf 7969669061156398088212) (lf 3277079) (lf 3277079))) (node (node (lf 125905692598437) (lf 1116987273641295900) (lf 999917870841004094) (lf 125905692598437)) (node (lf 13356277955) (lf 9371981919621785370682) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642313) (lf 6493893502061884063756) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457359) (lf 1153043560330412052) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155655) (lf 3178841) (lf 6936669408524805292054) (lf 155655)) (node (lf 8412526040113556504708) (lf 95662612267036) (lf 140753058463806) (lf 8412526040113556504708)) (node (lf 55530236715075) (lf 9372062984415078187066) (lf 55530236715075) (lf 55530236715075)) (node (lf 136904835899561) (lf 7969633027961332547596) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1384601) (lf 95666571690012) (lf 7674566195271317061658) (lf 1384601)) (node (lf 97318390292621) (lf 126451354222620) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531337228) (lf 126451354222688) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974947) (lf 7969840193544191967244) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 95666572230702) (lf 8560136014899087638560) (lf 1204243)) (node (lf 3959840803) (lf 1116987273910353964) (lf 3959840803) (lf 3959840803)) (node (lf 2007189) (lf 1022399588717477908) (lf 2007189) (lf 2007189)) (node (lf 9445854497302006923448) (lf 1153009475066789902) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 33537319477261) (lf 117656670666838) (lf 7674728331454972461094) (lf 33537319477261)) (node (lf 16711622837) (lf 963869282075770932) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018385) (lf 124805710331942) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408159) (lf 6493947549655459119124) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335431) (lf 3457381) (lf 8191075027137100775446) (lf 1335431)) (node (lf 1384489) (lf 1035926877187244060) (lf 1153043563685855302) (lf 1384489)) (node (lf 118211393167559) (lf 136347495694412) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941707) (lf 5903633720499123699724) (lf 1941707) (lf 1941707))) (node (node (lf 11476885643) (lf 125351036682245) (lf 846761396502233114) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 6862999537914772619308) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858267791) (lf 9372063007504822370404) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852564533) (lf 5682263785514463297550) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182836931263069331460) (lf 98964972896308) (lf 8560226086891635212320) (lf 10182836931263069331460)) (node (lf 93091568025198314593337380) (lf 837765195719196718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 1022405086409916438) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358953199) (lf 792711603903922190) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 4228079639) (lf 139646433230855) (lf 8191291214212866113584) (lf 4228079639)) (node (lf 103366643761306) (lf 1144013269855109172) (lf 103366643761306) (lf 103366643761306)) (node (lf 57731139018789) (lf 1022420481854636088) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 7231844334202947633172) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1613957) (lf 3506545) (lf 8191183113528157863958) (lf 1613957)) (node (lf 12416524453) (lf 117653516156956) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 963883578277150798) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 1153006176397639692) (lf 7315693613) (lf 7315693613))) (node (node (lf 5301985295) (lf 139646903238684) (lf 1153043560733065242) (lf 5301985295)) (node (lf 97318524510375) (lf 9371783753541599313964) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092016033906830) (lf 1022405085738827788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 6493929531958414721038) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972893719) (lf 113258623778892) (lf 6936804524210208047140) (lf 5972893719)) (node (lf 9002857884217955877012) (lf 9371873826633658515502) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691900403601495359512) (lf 1022424877887946778) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3285391) (lf 1153024868229808142) (lf 3285391) (lf 3285391))) (node (node (lf 6509830161) (lf 126452159528965) (lf 8191291218610912624696) (lf 6509830161)) (node (lf 103916399665325) (lf 102262098198586) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563847118798918) (lf 124809065988158) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211577) (lf 1153018271562596372) (lf 3211577) (lf 3211577)))) (node (node (node (lf 598033) (lf 3416479) (lf 8191291199919214952470) (lf 598033)) (node (lf 11745452171) (lf 1035945568885194780) (lf 11745452171) (lf 11745452171)) (node (lf 5167996995) (lf 1117010363385905238) (lf 5167996995) (lf 5167996995)) (node (lf 7449731119) (lf 7231862344203410636812) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 1144008872278605868) (lf 6936768493214165762080) (lf 3288473613)) (node (lf 62125695688721) (lf 1026915279752134700) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901283135817486237712) (lf 1022401787338113038) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303956300009) (lf 7969687072256372719630) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14564139161) (lf 1026933973664432206) (lf 8560226089090658467876) (lf 14564139161)) (node (lf 66524279119913) (lf 9371981913024715604014) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826911) (lf 1022439171941974048) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 1153035863346249742) (lf 3326221) (lf 3326221))) (node (node (lf 29140078338083) (lf 139646903238780) (lf 8560226102284798001212) (lf 29140078338083)) (node (lf 17248428193) (lf 102262098362426) (lf 17248428193) (lf 17248428193)) (node (lf 66527500755045) (lf 140751447810128) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342661) (lf 999880487445446676) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3293529) (lf 7969687076654419230742) (lf 286731)) (node (lf 56628003266595) (lf 1026916379263352860) (lf 7969930296323065118788) (lf 56628003266595)) (node (lf 11953940559313576148996) (lf 113257214492748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9150634525732254580904) (lf 6051198665889813790732) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1138699) (lf 98965106622492) (lf 1153009475872096282) (lf 1138699)) (node (lf 103915728511141) (lf 136347495825436) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 136347495825504) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007267) (lf 882782497342472204) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 95665833492487) (lf 936836688792502304) (lf 10403094675)) (node (lf 12148170899) (lf 810743595539005486) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 1022408384810631188) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007675) (lf 8191093037137563779086) (lf 1007675) (lf 1007675))) (node (node (lf 10478020867438799912972) (lf 126450683084805) (lf 6936804530807277813808) (lf 10478020867438799912972)) (node (lf 16711622809) (lf 98964368621620) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401457315920) (lf 1044959919260631078) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178789) (lf 7305604288900155785236) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3506535) (lf 6936714444521079078934) (lf 1335443)) (node (lf 7046766631) (lf 1144013269854748700) (lf 1153043564356943952) (lf 7046766631)) (node (lf 127008023109831) (lf 1144039658134208588) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958059) (lf 8191029985643268849676) (lf 1958059) (lf 1958059))) (node (node (lf 24740957921293) (lf 8926396444) (lf 8560136011600552755226) (lf 24740957921293)) (node (lf 26941189349415) (lf 810742497369554988) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439695047) (lf 1144040757645934694) (lf 122609439695047) (lf 122609439695047)) (node (lf 16712114357) (lf 6789068429939049660430) (lf 16712114357) (lf 16712114357))) (node (node (lf 1237015) (lf 1116991672695062580) (lf 1153040262600785952) (lf 1237015)) (node (lf 103915996995749) (lf 927837185985052718) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 1022420479572934678) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061708850118878) (lf 1153018271159943182) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6375858203) (lf 125353251962980) (lf 846777889176649784) (lf 6375858203)) (node (lf 33539064504365) (lf 1035926877858742324) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132933) (lf 1022431476971077688) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408175) (lf 8560009907512451268628) (lf 3408175) (lf 3408175)))) (node (node (node (lf 581639) (lf 3277173) (lf 7674692293861860409366) (lf 581639)) (node (lf 15637881001) (lf 136347495530524) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 113258019946574) (lf 7047159881) (lf 7047159881)) (node (lf 15906676909) (lf 6789122472035066576908) (lf 15906676909) (lf 15906676909))) (node (node (lf 113811198697611) (lf 837764097616855084) (lf 6789140497428692369440) (lf 113811198697611)) (node (lf 131403519221903) (lf 94565516804140) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412361) (lf 1022418279878557708) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783959) (lf 7231799294908138962958) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825475609) (lf 125353251864652) (lf 1153022670682914852) (lf 3825475609)) (node (lf 12416508055) (lf 963865986091106350) (lf 12416508055) (lf 12416508055)) (node (lf 16711885015) (lf 1044959918455324698) (lf 16711885015) (lf 16711885015)) (node (lf 3514795) (lf 972855590743687182) (lf 3514795) (lf 3514795))) (node (node (lf 10805772432) (lf 136348368306288) (lf 1153043562746331192) (lf 10805772432)) (node (lf 69823216705583) (lf 927843784262795322) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777095) (lf 1022431477776384068) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359035) (lf 7969822183543728963604) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869320014184452) (lf 3539325) (lf 8560262110191096102934) (lf 79791760605869320014184452)) (node (lf 26941055131661) (lf 1144031961552699420) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 1035945569556414550) (lf 1695947) (lf 1695947)) (node (lf 17114718415) (lf 747674508118507532) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 837765192095219719) (lf 8560081971703559094304) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 94566322274348) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027440272) (lf 1022418280012775438) (lf 14027440272) (lf 14027440272)) (node (lf 141303956283625) (lf 6051252710184853962766) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3959660571) (lf 113258624155726) (lf 1153049058962374692) (lf 3959660571)) (node (lf 1405189058262892568) (lf 1116988373421981742) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 69825498701903) (lf 1022413883442593828) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195157) (lf 8560289127390813863950) (lf 3195157) (lf 3195157))) (node (node (lf 88253503491431971867082756) (lf 837764092583575580) (lf 1153043563014766652) (lf 88253503491431971867082756)) (node (lf 140750106263712) (lf 8486529196882861523002) (lf 140750106263712) (lf 140750106263712)) (node (lf 62129454243913) (lf 140752723837016) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342663) (lf 1153029266679037972) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 6493974572352735019030) (lf 548899)) (node (lf 10847144907794660253702) (lf 95665833492508) (lf 8560262135479863541828) (lf 10847144907794660253702)) (node (lf 1630279) (lf 117654187327564) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 6936642381429482881036) (lf 893003) (lf 893003))) (node (node (lf 5033271307) (lf 113258623778844) (lf 7674638252865355120666) (lf 5033271307)) (node (lf 130304812916909) (lf 1144050653250650140) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364581849158054887438) (lf 1144050653250650208) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1859763) (lf 140746884104204) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 98964972601396) (lf 140748226281504) (lf 12013756563)) (node (lf 12550824099) (lf 9150395804158429397038) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 1022424877485293588) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711436586065690684) (lf 6936723447322287325198) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 6375612443) (lf 9060614240) (lf 846773491130138672) (lf 6375612443)) (node (lf 94905178124558541550665754) (lf 927840487606960180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401054597152) (lf 1022424879364341808) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309861) (lf 8559982885914686996500) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3391851) (lf 6936723451720333836310) (lf 1089541)) (node (lf 3825606697) (lf 102261024309276) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 139646433361996) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071986468854513834) (lf 6789095450437302304780) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 81000834017446539126980612) (lf 136348368306204) (lf 999883785980330010) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 810742499248603180) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439662223) (lf 136347764326512) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023543) (lf 7674512145478718750734) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 927843786745823290) (lf 7674593222366639472676) (lf 10268893331)) (node (lf 103916265447573) (lf 95665028431918) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270018969750) (lf 1022435872735952918) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 140204243271902) (lf 7674674275065304383502) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6375858191) (lf 1117018059967332359) (lf 8560136028093227171896) (lf 6375858191)) (node (lf 68723570860077) (lf 1144013269855240244) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307497435301) (lf 1022424880169648188) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178801) (lf 738671706910261268) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1630343) (lf 3424633) (lf 1153024868766679062) (lf 1630343)) (node (lf 3959808043) (lf 113256140750876) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 1035941171509903438) (lf 15638012103) (lf 15638012103)) (node (lf 8523751535) (lf 7674566187574735667212) (lf 8523751535) (lf 8523751535))) (node (node (lf 927837190414786694) (lf 963864887183458348) (lf 8560027928508030550048) (lf 927837190414786694)) (node (lf 1071953480082866342) (lf 927836088755142700) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 62127843434513) (lf 1022425976460066828) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023639) (lf 8559964868217642598414) (lf 2023639) (lf 2023639))) (node (node (lf 10805780631) (lf 7516815367) (lf 8191201135623248773156) (lf 10805780631)) (node (lf 16577257623) (lf 1116988373153349678) (lf 16577257623) (lf 16577257623)) (node (lf 16711885001) (lf 1022413883174158368) (lf 16711885001) (lf 16711885001)) (node (lf 3227913) (lf 7305793436785970806798) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 139646433361925) (lf 1044938474622795836) (lf 11208532131)) (node (lf 12685090977) (lf 927843786141843514) (lf 12685090977) (lf 12685090977)) (node (lf 131407143297191) (lf 140752723673156) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506491) (lf 7231970434992514236436) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646727) (lf 3441023) (lf 1153049058022850582) (lf 1646727)) (node (lf 26941055082509) (lf 136347495694364) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 117656066588758) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454063665) (lf 8191147079233580695564) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 963865986695086126) (lf 7969822190140798730272) (lf 14026940559)) (node (lf 11879702697) (lf 9150611975841031946284) (lf 11879702697) (lf 11879702697)) (node (lf 1777861) (lf 1022425976594284558) (lf 1777861) (lf 1777861)) (node (lf 141303956185305) (lf 6936696425724523053070) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 18143888236565) (lf 117656804655190) (lf 8560081975002093977638) (lf 18143888236565)) (node (lf 1515701) (lf 7600896326860307644468) (lf 1515701) (lf 1515701)) (node (lf 6376054863) (lf 1022424878559035428) (lf 6376054863) (lf 6376054863)) (node (lf 3326229) (lf 6936651393026784149524) (lf 3326229) (lf 3326229))) (node (node (lf 125905692565667) (lf 1026915279751708700) (lf 999913472794427454) (lf 125905692565667)) (node (lf 4765294659) (lf 1035930176393625658) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 5682236762817187397644) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359055) (lf 1153035863748902932) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 7231844335302459260950) (lf 1335429)) (node (lf 127005338427555) (lf 927840484519739420) (lf 8560226107782356140102) (lf 127005338427555)) (node (lf 98530627489893313900199942) (lf 117656066375756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 614443) (lf 7969660049559096819724) (lf 614443) (lf 614443))) (node (node (lf 13624254603) (lf 6442680325) (lf 828746997992718362) (lf 13624254603)) (node (lf 130304812884109) (lf 783720898263105580) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300615) (lf 9371981942711529554020) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121131109) (lf 8191327223218675843084) (lf 8121131109) (lf 8121131109))) (node (node (lf 29139004497941) (lf 1026919680013271092) (lf 7674737335355692335136) (lf 29139004497941)) (node (lf 33538930286613) (lf 7600896323561772761134) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038389123694614) (lf 1022439171136667668) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529086) (lf 8560036925811680657422) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228128783) (lf 8926494816) (lf 1044931877553029168) (lf 4228128783)) (node (lf 103916399648923) (lf 1035926877187604532) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892579) (lf 1022435874480783408) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 6493974571253223391252) (lf 3227943) (lf 3227943)))) (node (node (node (lf 565253) (lf 3408241) (lf 8191147084731138834454) (lf 565253)) (node (lf 11879653543) (lf 1116994970222805020) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 8412679181188222074958) (lf 5436416071) (lf 5436416071)) (node (lf 7584194637) (lf 7674539165976971395084) (lf 7584194637) (lf 7584194637))) (node (node (lf 94567463469188) (lf 8926494748) (lf 8560226083593100328986) (lf 94567463469188)) (node (lf 91277957880799342247591950) (lf 8486340038001930223660) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8191291231262545068174) (lf 1022395190134030348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800679) (lf 1153002877996924942) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 102263507877946) (lf 7674638258362913259556) (lf 1253401)) (node (lf 6936804533563976614036) (lf 8486430111093989425198) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 1022405086678351898) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 846754799432466446) (lf 3187075) (lf 3187075))) (node (node (lf 10551960982613844475918) (lf 126451354222597) (lf 140749836894264) (lf 10551960982613844475918)) (node (lf 68723570810909) (lf 927843783054819386) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003056068993060733092) (lf 140752723607612) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424565) (lf 6936768486617095995412) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598023) (lf 3187075) (lf 1044917583901868054) (lf 598023)) (node (lf 12550774955) (lf 1117005965339246620) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 1144027563506401358) (lf 14564335817) (lf 14564335817)) (node (lf 7449927759) (lf 1153009474932572172) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731791) (lf 94566926385196) (lf 7674593220167616217120) (lf 2214731791)) (node (lf 1071952929991475342) (lf 963864884700430380) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843418129) (lf 1044959917515800588) (lf 62127843418129) (lf 62127843418129)) (node (lf 13872496543863466164280) (lf 6789095451536813932558) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393365) (lf 139647037456460) (lf 140748494716964) (lf 12416393365)) (node (lf 1107986675349635222) (lf 1026916380874407982) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1826971) (lf 1022424878290599968) (lf 1826971) (lf 1826971)) (node (lf 3195149) (lf 8191246159524894654478) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 136347764326405) (lf 8560172059089269456956) (lf 12013854883)) (node (lf 17248526497) (lf 963872582355566650) (lf 17248526497) (lf 17248526497)) (node (lf 9076843046387410583718) (lf 1044959921408114758) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178821) (lf 8560136008302017871892) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646725) (lf 8926265351) (lf 6789122479731647971354) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 125351842578460) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12248998395249496195084) (lf 1035953265466703968) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974965) (lf 8191183108030599725068) (lf 974965) (lf 974965))) (node (node (lf 11879587985) (lf 1026916381478387758) (lf 846764695037116448) (lf 11879587985)) (node (lf 797232803100295312) (lf 9371981911925203976236) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564237461) (lf 1022439170734014478) (lf 14564237461) (lf 14564237461)) (node (lf 9445854497302812360920) (lf 7674566188674247294990) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 33537051025429) (lf 1035945571099918422) (lf 8191201136722760400934) (lf 33537051025429)) (node (lf 1515673) (lf 9150422829054728552500) (lf 1515673) (lf 1515673)) (node (lf 17114587351) (lf 1044959919126413348) (lf 17114587351) (lf 17114587351)) (node (lf 3375389) (lf 8191029990041315360788) (lf 3375389) (lf 3375389))) (node (node (lf 125906229502117) (lf 94566321848348) (lf 1044953867785797694) (lf 125906229502117)) (node (lf 13624729795) (lf 1116994970223247418) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642281) (lf 6789041407241773760524) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490127) (lf 1153049057888632852) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p37767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bc756473f8e7e2eb20eac66917622ecc31e8671162e19bc5ca865312524b0496c8b7f03aa1d2c1d68741018e0b123a0c63d0e164b5a0eac70b233e464489e82bd0bca0db43d787c70e921d043e8879103ea07cc1db81d507294b6696086530c5e24ac496892906220b0c3f483ab075a0f148cf9191057a2ad4515928f0bde1eb47e080af8ea2052c3d392b7015e09fa96bc7ad0f5e1d443a488630fa21c4c342839484371afc10d8bb0a5ab216441552d384ae0af2968c25305c60af2921d2430c414b3e20e85cca59b20b442288048e9718bc31182e105c61d2a965c75905790b0e31783a283bf0b0c0ef822117611d1e30c861f0cfa0acc24c41df8586077c0eb8033005618ac311892f0b861d1c35b86bf0d862eec5ce821d0cde15fc58b8b9517661a6496492cb08660214228845701aa16f45d685e5018e3dba965c6bf17761b0c5ce857f0d6e13e429852c98cde2e542b88ba2a58f18f4962c70b0e211d1e2e182c303ae18ac31192c5175a1d1c308845d0d621702962cbb9176618f42cd82c303ae194c10585e50d4617244148751104220f443185ab0c7a1c2c329862f0c461c4c33d83ad04ea0b843a5c2a315691d1e16181d70c56188c39fc6b10b751c76386871c85871d1c5ce86d7258a0d5439f82c30cda2ec43388bbb0d7e1c342cd8bb30ca618ac10586990e3a21dc3a5882b0b9217943588bac8e8f1cfc161866d176219c45dd86bf0e1a166c3398b950ca6082c20e8746a58b1cfc161866d176219c45dd86bf0e1a166c5d98673172a194c1058ba309a61c7443888770ea21d2c40a882b0b9a105c29b853b0b2a4b0e0e18a2a8e8f1734415874b10ee1c7239fc2c30ce22eec339857b17290b0e49782250bae1b543358669172a2eec39f82c30ace15d429c8b9c858719a45dd870d0cd62e545d98b170ca6082c06383d30e8e194c16282c304ae2dfc3f4c62f06221fa2960c62f04ae094c5bf92bf956a3d2e18883c507451fa67a583a28e7f19a45dd866b172a2ecc2eb85d10b862c5c105834f06aa1cfc5ce86c10aea031c3f452bd90e6218a3f4c6530c5e1fa45bf83a31e960f4c38687250eb20b0a3d9c8450f653d2e1718f49878a2ad23f4c70d04ae0f3c16287250eb31ecc42288788e9b036406b8029010204f239fc70d172a2c5c329862f125e24ac49689290272031c1e9857b0e7e036405083ab16fe095c16287478f661d3443c87228e7f14347a58f331ea63d44221823b0a4a3d3c0a983710f8a1f2c39f87470fd21d64211806f07ee036c26b8f49011a11647a652bb8d964ae61c08704a56f0dcc03792b58f964ace41d8758a5630ff421952af80aa174416682248693011411e81d704090cfe19f8691069102ee020829501754ab60888698a5570c2c1d152a98dae04f2953c30906b94a960218309062a04b291cc6d5247144b622984a509d9148e2918698a2474a8c896844d22454a8e227844b224d4a862cf85d70c6d4a7e0eb820304021acc1a1529d83ae080a94dc6b506854a6602a825b04ba089294bc59d0b42105288ed10d0886445288cc23f047a0a8a257c4af223a111489344af889a112488c43ff895e0ffa94ac25f0c6d432e86590e30452435a865c22f046a432a949c239046a4332948c05504820232947c10f02594a3611b836aa517043c0af812ca513015c22b808ca50f44d433b9128a50b167c3668698a507010405d528190c21e4293fc85f0fd149f6362927a8f0f1f444338786a4f719c43985279879a031c0de438d871a0e3c046527788c2023293ac70d07a230c492c8724a4e719cc263527188e610ca937c8730f9d49b6926858e89df21cc40a44e989d20214277526b8996119424152698622499e1d592658c6a1592931c25f078a0e9a929c64d24a5498638683cf0cca095c3919259073116e62ce85b8a4bf1b5c34c4c318e1a0f440b783b504aa0e625b0ccaf18622d84656524f86221a62926d23f10292d865b08bf707a2493492f523d8afa49125b0c573249e2d82637c6a50c9631ba5b0c70d18ae099412f8b6115fa199439188710ea2218c91e4c6f877a1c4a62bc311074530c66188cab195e15cc3868c5707a60f445b08bf706221b2c1328381075632b4543835d02d2070c0978c6f10c621943a887490f0a205c0dc8591018614ec356870307ba0b6c315869898af32bc386926117ee315c3a88863195a31be1d687150e2e1a943258baf078e2bf262bc871195e15cc38687210e461b043318c6f18ae15f4543920503860f7c8895261875a32b492fd25b150d4976386925ca4ab1c3492a525d8e421c8c33f86150e25496e2b9870d02de495692a875110c61c5433f86850e420e5c92cc87524af219c3e852558e1a1f3c43883970d121c82929c0b1050149461818394986330c4656524f87a62d84924c31104ca0e8a618ccaf0d7215cc386924910c621b43a8874f10e21e0438e87210cca0f445b08bf704ca0c441d183ab075a0f140b48afd150e070c0c680b11861492634e8caf0e1a1c4438a864b15fa49245fb924d87722a1a925c45d0c21492612f83ad07460c2c54383bf175d491e18883a4a48b11bc2b2524390ce20da920c69d0c921c4a91fc87310e148f6325871707822a1a91dc0b1031948e62cf866d044617821ffc3ff087148de36887368c1715a4232841d09291826304808b0c15) (ReplayFast.packedGroup 6 0x169c8b446218cb21334310883709291c7e40f87fe8e231f743ec40af8e3e1d240578bbb0e2221ac432884510ce1ff440b8567171a2ecc2c08ba309d22e54265859308ca196424c855f03264302057c71f0ace02bc55a864f175a1a8c5d9870f0c72195c391871d10e221cc431881d0e251c8e0578ab51766195c38f85670e1e20b4391933b10e120b635f8bb10c52188c9a0471f815e2ad43148623262e2eec388886b10c62114439882d10e21c7c34486bf103a2ec49909341879e2c5c111933785ea0b5a38fcbb30cae193c5d685990e1e18a4311871f079e2c5c17a933705ad4cfe17a82daa62f1d243119316a67b2114416533b90e6218c38853398da21cc299bc20b04464b745d847498e921cea057c71110c621cc057533590e21f3c999c70d0e3e1a241ca40af8f9e1d245dd80af16fe30c4515474997724cd45d18581172a4ccc2b3875116fe1d2438853358c4648da990c70f0c4e15940b48711072e4b7e9378862a59319ec961c2e105ad20761dc8a2a8e231c3c31c87110e2e1a8c1db8bad0c9e2ad23a8c6290ea22ee23fbc7f30fd3219c40b4751a6424b7c3f480af177620745d18581172a4ccc31c862317661d445c6474990ca1d2440b92c28ea302bc5dd881d0afe2e742c08b9517464b2423293370ea21fdc24a860b082e2ec43669334a66f2e8c964881525874b0c2c953358bb6178c33c883d0ea21fdc24c80c724722c5a999c4cb17194b7e40e86970abe0eaa3f4d321015e2eec40e857f173a16045ca8ba3259224bc49592df162e031c99986370cd22ecc5d8863d09a6107424d87f70ea220f43f4867ca667157440e52df8ce24b7a990c81d015e2eec2c08b950cb22eca96fc6370ac611d423992df07554c4e43192cf90e61fda7a4c59b259d02be7a4862317724c8458b826514564c4c1e08ab505ea0b5c0578bb2a6274c8458b92c917723d2431c862304ca1c3438b88630ea221c418883a326622ec411186d526260b5a998c6bf0cba1c72997c0f501a53d267a4932ea5bf0c5c96f532fa6422c5c996c2650fe94cae20e85c69e934cac1d68bb926422c5c132870d103a4b24497892b0ac605cc0b892c10c6e194c3368bb10d7e4b8c7a4532ba642492458b53298c9a02c493553278a5a0d8a992c31105854c8e22e808ca6430f4c332870d25921c8c4388751102a2e8c5158b8d0386164c26d8bb2a63f097c18883a8a63b4acc03747c990a21f2298dc2490c2120de41b88670ff14c6640787cd90261f3298bc6d10e5d4c560ee8636a6270f541ad53118cae1c7241cc8390c414c3e367872ea61b1074913530b87564c2618b83190eb31d642b253078e922192982c4cd0cf94c0e3a888630e254c0613283a6a5ff099431b52fd84ca19c41d186950e6d4bee3868722a5f309ac0b983a8a5ef021404481cea5e31fcc3a488170b254bbe21792389253198c391481da5f220745dc870b17464b24496892925f64bdc89992ef07b60f5c43291ad239e1d2440b92f0a5f74b2490252f9a5862e8a277c4ef0fed4bce0638f50903b2e8c5dc8a2b03864bcc3858ba3259224b449492f707be0f741ec92ef21f243b443692f10e9f1d3c40e52f7a4922c5c1e98bbb25eb0c441619236a5e72e8c51581c32592444c1ef91d507821cfc55a52f1846e164c2c880ef0896054c95ac06f256a0dd2977c3ad078a4bba971c64b25c61c72977cab50c961c5a976c6d70a714b2696492eb1776159c91b52c9a5922e749758bbb0cde15dc5ca52c9a5d62eec96492eb17761b3c2b3873688db11c42368034a5d715cc5d152e98e1a1c4410d92e78e1a1afc32e871e8b9b166c2e652e58b3e19ac21786d30bc14b8e10d8716a5c3167c2d18224906b1d4441a86208e331c64310886310e620d23acc4750eb14afe05481710eb311cc01a473f84be315a057c20b015e1cfc12f8265156a2c5c32b870d0af60f4c391875925a11cfe39f92bea5bf0c6401a473f8e7e02ba96ec5e50b914b2e96a88768e7f1cfc5c652c18b42168c01a47f586220eaa3c8c6c10aea1c7239fc6410e1a315c1d68bb914561c5c39f886b0e9721143fa473f8c82133423280b1090502be5ca87911762167c057873f04be099455a92c10e961adc36085db085e2e723a5c20b0e954b0658b82e30cae082c2f183d325951cfe62b92dd0e1a0eb41e28bb9156a1c5c43187510f5a4b04111873ea583195c10592c0a5bb18fc5c652db8cf64b664328867107d4b5e91f883ca5971904968867b0f5a21cc41e52c1a5a2088c58b47d18cae1ebe386871e8f230c4435f820b0e960e8c1d58169075a1afc32b870d078a2ee455a8a2b0c7a1c5c431886d0ea21d3c43887810e3e1c740d1818d01622e323a5c6570e1a094412f8265156a2c5c17183d325961c7a3a0d1171fd6060c74b41df84ca0b6a0eac59d0c9e4a52057c0af177607540ef873f87a62c5a0efc21903bd0756311862b03be090c11e8bb903aa190c39f421ba57a21c20eac6230c56077c121823d177207540578bbb04361c2c11f86530c5e1c7c438875110c61c4c1d682a3156a0f0451541d58d361a8c2dd8bac815f2ee40ef823d0486090411f8227010e020c10581d5176618f43348bb10ce22c5c3378b950ca618bc497892b125a24a496080d7018e0f345bf831105861fa41d583ad078a0afc7918f2d251e2ad451587ad0bde)) (q (ReplayFast.packedGroup 6 0x4f3617c82f701194f2e181839ca477070c91d53c98c924b12305c4cb0c154f1e07b80d6a78b19bc98753c38a7e48ca9e0c101039d4efe290855aa77b1d3c2c753b79e0e066c76c53a7846e4ada9cdc24d0c194e3e17e82fb01194e2e3aa87bd05e54dc6079808ca6c31924974535f8d5618329a3c53f0db94cae12b839ca607093430852e38d8a19bc39752d181ea035a25fc62d097d4a7e8e786db246504ce1fe8434826304c4099925b8e7a1d12928c70b26bd188623286208e8f199c3a348738e164b8a433c051276d21862ce939a8e13008c384485f862a4e2a28cc59b0a31200e425880290b3011494f48578d864caa428c3b924b5182e32f860a909f166c9d3484d830a4c0a422c70f24a1210e2cd93609077092c9a3483986224dc2414c6c9271d1ffe01e87fe9047196c968474d80a61d322e5c59b0b950e6638783988b5316642d44121807604822e3c59b0b8d07c601e81f083e700f40f941ef807a07ba206c03f0819102e01f840a881f00fc20740b7807202da059c039016502d601c80b4817300e405c4135809604d2092c03b0249032602480c8842701341094215809a0852108c04d0421049e01d812683eb00f40fa4217809a085a091c03b0245108602784208847013c211441f809e107a390c70d0e4117262cd85c88fe7219c3f9481f90ce208a3f6c87310511e164398784803320ec00c47e590761f923d0c83b0f411e5641d87948ec720ec3b147e390761fb23a1c8510e851f7642887e28f3f21443cf477190a21dc23e1c7dd0f851eae3ee87aa8f071f743c14789903e1e223c0c81f0f0120ce4228838904b2114421481390b2215a3dfc8590f7d1f9e42c88248fb71f6c3f348118fb620ca3f7c7db10211f863ed87ee8f7b204c3de47a390261e8a3cbc8130f2d1d6e430875a8f3721843f0473d90be1cf23aec85f0f351aa642786a88eb72134354406f8eba01ba3aac75b00dd1d4e3aa806e8e8b1d4c03740198e8a00623a1c74300314eee43e8724a5bb19542cd92dc92531c3449443958e1e0e521cec70f07390e5e387839687371c3c1cd47178e161c5a920c70b24811c9638687248b5716642d545ad8b3216b2938c05724e14e8e02b93a2a73f01449cf53938b424e4a997c051265d4aa602992a8a55f08fc95740bb81f602ea958c05725611e46331879087ff015c1ff529d847a4a72945c04325154a3e021928e844b0154112443580ae10d221cc057087110ce02b84328863015c218443780ae10da101c045040502fe02080be817b010405e41e38b46078a200c5a1080104b6021812c81ab014406a40d980a203622f0c59f0bc104f6029813c81af014406b40d180a20342069c05101a5030602080c08b7716742dd45bf8b3a16fa2efc59f0bbd17762cf85dc8bb7167c2ed4201808a0802104c045041108160228204840f01141034415808e1052637c70b18dd16f62ce85bc8b8316742e053a580a24e92013c045004d4b8602a92e0a52f011c94b527d8e7249f239ec73d00314ee607792b6a76f034405193b5814a18da9d9c4350b421a629d8ce271eea05f480053af8d3204649d453ad8c661a629d5d10923d216348f553a98c6618c405592c0a74f19742e453a581ee12849cf53a3893e49c29d0c68f0d261bfa9cfc0a501a54e7632381ed04f94e6e2d18633040a0a929ccc465099612629cbcf55056e46129cac6c90d5a4d362a787028e1300b4238934c8e0f1c1c3468708a727115422d8400a723056c0ac8702a71f155429b538d8d5a1a629c5c84b005e044c1128362a71343547d6832121f1009e03a802704094e1e76d8df902fa3aa23e7c70b0f9d4e1612b83cf270921962cb87e98fd221929c2c66523a31c2c8e8538382964ada9c0c6a30c861c4e3858712a6ff39447c547a9908a1ea29bed1591fc20c848dc537b82fa34fa99ad07d1f3e05f472647158e161c52928c25724a141ee83d8e4b02fa3e7295ecfb123af397c0be908ea3a31c4c95e93349fc73f8c8eb47fd908a1ff27f1c5a723a13a567f48e9503064452747c0430082011c7f1910b03063a3a728d3031ca205f4840530382ee060c71c47cfa6061f3a413c3270f83209c42287c0a6f3060c45f53638d5e4d8a9bbcef506423aa29b1c043008a0c249b147ad90e61eb29bac1ed1ae54dce1148d8ea6b34d64037537187020d6a9b7c62f05494db602180470a1614ec2c7536b87021b2c380482b905621643fd536986220d6a9b3c54f0a614d964228826a6c70e041a253618cba171a3abc8510eae01ba400c80100dd4d7e35186430b320d141a181e5075a16ac389935d904a2164434480b90a2202c2a5477990be1de29a3c163268d4d6e28a89608edf21843b753598ebe1d529abc80b10a24d563c681cca6a70bc41b993518f921eea9a7c43d256d4d3621a84c69097014c02a83628d172164425868a8ed3217c3b4534b87021c0a28cc6c30a324b342e3475f90c21d7a9a4c165268f03fc046534580a601541af5343876e0ecc466534187021c0299dc10101194c862a592b380de4acc406480190021d5a98bc80b1003214440049bd8ed61e4e428879290e326ec4de808c906f03dc046482d82ce023240ec54f0a69200e1b1835b0226056409e47ff846207ba3ecc1c30b251d4636686690e611d2642c8802815f02bc3a88b7e815f02bc5dc4723a42a) (q (ReplayFast.packedGroup 6 0x53be40986dea9db1ad428554cf8d120e52a4bc0e101be43aa9a5c0ed01c63bca978c22b042d496e36a85e0a49b112c6f247f78d7e4b9c96588428267114409947f1902621da30fc1d303dd13761488202890b34841918d7e88cf0f3412b92790f0e0e620f3d2fb02db49342c9416b8abe1fdca7483ad078a05ac6488c9329de525a0b5c7f70fe253a41e283c3075a1cec356855f02d605b40f3857d08ce21d4983949729e1119e9988b610b3e1b1c92741e7838653b461a8c5d1606063e26592f1265105b6a678863247e52949a5416b9976275c4ed8a93186e2edc582949728ba070c058886b10da1d2c3d487810e9e48ec0c787d90b2205b40b5811b029a112c26e853b0a16100c242861f08ce494c0f481e724b553e61e094f78c961c5aa7ac31124bd535610d8716a6974cb450947f18abe53543f8934b15223244a78cc770d82070c18887f50c6609945b594a710f61d3ca7894f38d964e32a78d417196d4d2e3fb87f129aa157c9a58c650d82491c1e183c517422bac6378863247e529c9968b54a697491c1d683c5292e218c91f94a50fea4d2c13281c314254d2e3fa8265292e218c436923f0e9e4cc4a52859116c22d2c29d853f0daa4d2c5b447f1a9aa157c2be94e907860f143f88c9117422bac63794ef90c648fc3fa8265294a2d523f8c3c5075a53b45488c5d186a2c0c99487f1259e513c9968b6aa9db525c435886310da1ff491f874f294a1fd41328b41285a2cdaa74c55f248d53562af87f719762a4c64981c329aa31e492383c3078a2edc5828c6f10da1d3ca7483110fea53ae3658633271953a6649941719714dc69b882daa9cf03e406054d58fee324c65d855f0afa491c1e183c5176e2c14637886b0e965352a72c0f301ad538e33582210bc153863358636a9bf03c406054dd8cca1c92a6dc1a51df10ca63df8328a9b3132c60d47f78afe16042af94db0e521fdca6c8c9114ea498c575864b07821c5c43587a9184a0c449318aeb07560e9412886330786494c34c86b1298953660e18a9114ba29a439c8a8f0d3a14fca028a4c8fef1fdc6488a7524c62bac32583c10e2e21ac43687a90f023094058818f062229d49318aeb184a02c41d583a504a209ac1ef83c307b2494c05f8ba10642393a571c31106b91fde3fb8c5d18ee2a449318739160632dc29f859110361d2c9948c348fef1fdc931873915c621b43a785910b2614fca6c4ae3a8ba525c96283ad0d4a1a741d2830b17651fde5348c431836498c2658ae30fee1f62a6dc55f2965536661984cb18b5535e3618f48a9ab2a4c61b8c5f26522c12571ca6915c6310c9948c1aa9a7099493d86950755534634e8714a99f2a444fd8c6f145152ce18894b3267153361d283a70d2a532e3178730a9931d8c3b954c784ca0eaaa60d31d298153165d08c8103da2baaa61c6b90e4153064068546a97f1b2ca3054bd8d821c82a5dc22306c552e63248716a96f044c09e54b597a6132c5e354b38c5e0eaaa58c6b928ed52be35a8698a95b19ac369842f0bb552ae2318612a95307b435385aaa94f0f4c390439d87a24bec390861d0d120e72a52c3d32935528e1bb94a186124a6aa4fc6890e4952761d98844a937199497d54998dde176aa4bd45d0e2d5256365934aa9270f14a1754918da249ea345c6bb0d15523e07f81cea91b0c4c112548b8c320e6aa44c3b9076628a2a43c3812729521630c8712a9070c241bd8340a903096c16d547f8d661a62a2ec64928b94d2e356934aa8fb190c3258af4a8f72e2c2658b92a8f30e7c34c53d98d664f62a3bd2c504361c82161c7330e6a1a54161547587722a4aa0fc66b283d51ce35985b8a8e31924612546f8e721b14399546d813200d2a35c6710e6d51a632592c4a8cf14fc37054658d9251829fbc6a527ed518e36294618d5e0e1c381545f83fe16eaa2ec64b159d516e2f185dca8b30994a0d5457877e51563528714a8a7031c33382c0a8a306440ca905aa89f031c3339398a89b1a749e4544b8c6a0a9aa24d449176a0ec46005449877e0ee45be54478106021c0e75445a88a0efc1dd8b02a88b2ed41e08ab2a887021420a5351a6a20bcaa20c08109e550fe0b78396a87b0c2c1a1543b8d9e1cda836d06d03323da2a1cc29d0c6d50b62b986631252132ca169398a86f1dbc3a9543583fe50ce32785c0a86319cc31b485187a22142a17c25f074550b60cf859290030c2c34c44e7889a08ec40084e6a857190c35192c4a853028c06c542784be506aa12c09d2505508e23d942190da1e040c6541f885e12f2a0ed4150b21506e1e192aaa833496439054178a7e1642a0ac817102a4c1c91f92c50c2a1c72a09c5e32823105c2ed540f8a761b72a06c21b0e25502e33685daa813076c100540787fa10c2a02d3c909964ef69de886ca807064428d54018e264b7c1cb53ff8cd21b3422a84630bb54ff633486cd0bc2176c1218612a7f7064483040cb84ce032c16d440d8f3610329fcc11325514fde1df8712a7eb070c89953f388161f6c03753f190ae4fbe36e93ed8fda214a9f5c36506814fa605080d0a7cf1ab42ab8702a7cb4c1c42a53e38d3e179c36f53e18f7a1d529efc15f02594f7605080d8a7b74ab409642f18eaa1ef417853d983fe0d0294fd29f24694f5e09a87790e894f5635885b8a7a7028406953d1822605d29e7c6c50e5d) (ReplayFast.packedGroup 6 0xac0ba554b8306048aaa4c10b02ee048aaa1c06d00d201949abd3570a8955062319540898b117405c44bf897e1312a9fc04f00964192a9dc6690e6d0bbe3aa87bd05dd54e62c692328ecf102c3ed8766aa5f1844a93c0870ab5548e08184f2aa4302042ad551f8da21ccaa8ec457086d545e3ed8776aa2b05942ad55098cee48d2a64c75d04214b6e045808309e1447631e92daa21b110c3ab510b861253fa3a1c6d50cda088c2ee4361846600f4025814526390d661b0869506b113f612784630dfa184a204c14d0212145409a428b8ab61ab43638698842713f434c40198426444400c90e90812040c1454409a992442c222951d221d006610991110812084c88880190517443c2229520817316bc20a40198032394c07e843b09d6006472980b92a3e010407e92890486437410991110912129424f84a71df20adc14584fb1f490a2e05c824f21e6092486880fd00d6019c190828b2a4e049c136876d25061da404780c8851703f46ae9509017a030431b809b053e420c0bf90fe817310ec6ae9115223a1134224910f221603f41fe84150d6213ac252849f0516030200cc0b921a20114a8f843b00320094a9d8249011a1d0c77c80f7221e1114a9747438426444420482132222547c21d8d5d0e864432a89c1170d314436124802f006210d42e9855b0de6180c34c830f0409006610991110032548a747c66b0daa17723b8c10902451d0e10991110a4214a4a8b91128033084c88884f90426444400c8409a21a10f4a90401984264444a8f843b00321bac293855a8033357400c840786121a6200cc0b921a209246ae8019221616d434c840583b6081200cc0b921a20924a8f8045251254e47d28d5d088a443c07b8ef9012200648418405040a08042d8826d080e0624a8990ff051210242b086368813084c888843b094a5452203c09104264444a8f806b00ce02cc3b087712a85101605c90d11aba01860ed8698803301ac033806100be042c0be81230ee61d8c05980b504da101410081d100310cf6124802f255a0cf40fac5b3040904762da8612817302e4a9c8fa48173084c88895212a76084c888843b087a1114a89910d221e02e477c84a72a2902e60fa953b01723a3c86e81d304ee019c030805f00da024415b953f0ffe07c408e840708121d0c3b080b69d1f084c888951f08760154121808d00423a3c21e84452a26443488791130baa10d42198529094e551e80e81b31df11e5e035806700da07bc3cb87750eca5516090800d016502e613b86050172443421e952e8c0b01ac033800f0026181205cc1f52a76547c02b82772a4e4c8c885843b011a0074109911100d602e43b995438246042480e8529027902e6033806d0ec61e5405c840903e1549e035806d0486093c86e90f303a60c84093952703dd07d60fa953ba22a1124a97d4c9221507d604182770426444421d94c9221610f4222910d221e03dc77c95391f4a54bc0fa953f055a0adc86e85d5044a00cca9d843483eb442c21e910d0106084c888806d087607c40fa81d30642437487985d52a831bf4308552fa992442c222910f01ee3be421e910d04ee10ec2d284092a7a170c2ea90dd03a654baa9fc445221e10f488682132222019c21d878f0ed2546424495132a2954f6041860caa77153c3085539842613ec888553786a60d3434c553186aa1a62a64c21309ee4442302c0b32992048a109c44b0882443c8869531203a181407b8ef90426128c0d991128c0b54c4223910b0882443402b844b221e113c88a853b2a3e10ec99183fd082a13b430284a302661b5c29a553188824434225910f087654c477c9535894e54ce07b84ecaa63112c8878213091254c404780912a0e394a109c44f222a111c8858441221a0ff421d84150b6a43442d2844b221e01b421984ed0b86175407e810321ba394c87481d3056e084aa98d5310ed6111c885844f222a110488683fd0876112c88784150b5e140ca949113008e015ca8f80671aba03240d6908302264aa434c83550626437401a82b70152029c8748637020644b2a98c44f222a111c8858441221a0ff421d844b221e10542da90d10b4a011c02b951f00da1dc43c995310baa181486e808d03a603f408181f11ca609dc8745531888e442c21d8441221a0ff4225910f0a0a3e942279115082a16bc281804700ae01ac6ae813325624e8c29784a50c6e1a6408a81e1006a02740538e53210654ae085817d0245084e13b82132a5607c2a97c06700da0adc0488213016e1d7c3ce5529894614b4218551faa524444225951f221d54b604d80bcaa571d743c755298aa2547c8878445221610fc8868133089a44542ea90dd02b640740b08fa50212059c879808700d601b421d85590c2616942da90d10642074c09281f32a4f1e5c3ba55258ef204d2a91d1150892548627b910a8517193c31b828b0b75547e040951d887613caa8dc3150069546604880c8aa2b13c404080f71df2444ca8a85292a2f06cc80e55158ab61bdc88b5513888a443c21e910d094613a2a88c08109d5543e04c80f101a54cce91f926f26650d7e34b869306bd54363d7950ba4b20e52a84c09d2a0f03f405e5505848a081296dd2db2589540e23694e0aa03091c10154ff8d960d6a991c047264553f698e806f0efa1f8409a8015083d53ee04c9282a9e33efc7da82771c2d)))) (q (q (ReplayFast.packedGroup 6 0x580e9f082ecac030d2416b55ff81fa13aaafec57b187957ee1238204abf335646a983211a1557de6ee8deb0a2a34e2afac23f044957be087809b2581579e2ce859f0112021c30655e388c2040c27855318cae1ae43d7545f8d66517a490c04b12423b62959d2b30a894c661b993190a8d26de3aa87cd251924b6311862905b524860268f211a0a013c7b089210bb254c40278f61009a3c8449085d51ee61764af18d050d221ac41a783491e7a3c4c4968f6d042614047ae95e71d7d2486af1804d1e42013c7b080531a0a0d5c1aa834f1e7a2484294852f272a3db435883492bde3c4c4968f7292433cf40268f21009e3d840998f5d136e1ab435883491e2657bc7b9892d0b4e3db449085012bd957be12195ee936f013c7b081331e7a013479093b30116115422b93e71eda26dcaf9c3492bbe57c632785b8936f3dcc7ae8f130b7e26daaf7c4570c1d24b635886ad136e1b6c7ae892d0a1257b61908ebeabd7043409655e38d6a01347908d052bc526de36d85a7136d57a63f2880cabcf0c842d38920abcb11bc261452f8a5e1a62af1c3572a6157869549530abbf075c10055dd81f64a0a8b9c2bb22e5576e18886d506b9576618b82690745575e2e082490b71575626d84d3165d42468488e6302fa3ed2ae9c161251d50463629410a9331b1ca4c8698aba33a248ab82772331573e78190270362444aae6c0f327d156c62bd85731679217642e8a12aaf31ab4ad84853aaf2214aae4c30b295d571ea06871c90af166c42b55c582ae04f2ad4d2c52b4f4f9436e52678b8e1b7420b853b0a612176ad48a1910ba1adc9338a150d761af450895a7141556d62bf8736a4cf217435b95a91432499c50586c3142219a4a08c7390e61499e42e86b70622499c318938ca4cf56a450c857f2b6a159242ec85d0c7a285a42ed5a914322834ae2926710ba571c50585670b02282432c84d32b9219e42f19410ab974b049275411ab5228643628a0d1412134c32c8519140e119450b93c910d61ff4305849528222842ae4c519107e4c1c50393c9142d571e5068a0b142a14fcad48a190b0228242b38519142e501450355c5ab52286442e8581141228349338a0b0a3219a450895c5142a14fc9f855c5ab52286442e872d0c561ab4927485d941a499c50595a91432217450a95bf1412134c2b484e92b871ce491755bf8d8a56da42eca0d24ce282cad48a190a3214fcadf8a090cde11bc2b6953b142219542f686dd10b6217499e874f0b8e163cae0c417099212f2adfca0d24ce282c29f95a9143214649f88a112a771b34a9d53f18cb2166c2f693f0ab7b19bc91b55bb8fda218a933c3112b5228642bf95b524cd56e643588250cf156d6ad48a190d9e15fc50695b509a656e2adad5a914321b3c2bf95b52b732824adbc66f0e6d56d650683112b5228642bf86cf091215c49ee84e9245e3d9439b91f70c5e067c1d183df224956a6ad48a0cab6710bc3698530a6ab1d5c9aa55b18d96493aad7c5f50db956b618e85aaab5356a435f86b90d82284450a8a0b0b3e56ae35694f4ab53195c2b9871d10ea4c1c0958a16ab4f15fca9d55a5844200d2ad1c87710261b727a5c25f1e95568635981ff2b3f0f241a0559d844a0d6a39fc73f0b55566e35a94f4ab33039c17680b32b2f1d7c3dc55958dbe564e40988408a331464506559188ba1052ac4c6030e09518620e87910aea21e43fe84948a33562450c8a170d3a285439c8518a5c7100c23e4519942e1a8c507958914321a7450a86c50d4a280c341869b070e518438093e7272a14ec2f186031416284c508865525c6159c28c841d14124c363378730a5c7284450592e3141210dc2b4930cab1f1b442035589ab12285aac6c6570c7e136c33c558b84aa0e52ac4d58910ea4c1c0958a12ab131a8c507859d0d4a280c34e8a150ae64cc450886c706124e32ac3c5e305c219eaac2c6d50d3155fe0ff956d85460aa417e80bca9df11cc20a53eb90f221dc9b288130b561b7c0f293ea91e318f438b48edaafe21e2095c63d025623b45878717258a0eb41e0869d11e22a8c594830b285d207e40f883ea9d753bc43b4a9f8bea16ac39f86de91e31a743528b1691db04ac31e92c50d3a285239fc81f10a904ae54f93c90c7a1c5c1d686a50d461a6ca758b0f07821cfc47688f1161a2c9454e838703fe193c19f85c1068204ac094841108260c3401a938f04c20a8a39fc3c1075a55b439f8a9aaadb0f04185956d29262a82ab6c30b2add53aeab694eb1405560e2f192baaadb0eb45018a0f2ada07fc32785c1070e5606282833e90931eac4244a9f953e18f458e8a07161f0ee438b4a9f8c7a2a7c96286a5161d55fe412867a953f18f438b863d075a281c1e092c50d460c2c3568387153e0d0259ac6e70d312a7e59a81ff153d55f62ce938caaf71b2c1bd92a6aaf348fc38e55778d4a0ecc3895575a5ae1c72a75c30b075a53ac95555738c7a55c635292c4aadf1674a79556d940a0edc4f5545f8c9e517aab5d2d70cf155a65b08c86aacf13a427980f7098d1bce08a86eb8de61bac34c5565864207baab1c1150d31558604c80f10179557e0aa812d0d6a4aa49528698aabb19b416b555baaa21d12aacc1090249555e090836b2aab1f343ba55538c9e16eaaa8c75d04220ab4068554f81ca00e402581090ea61dbcaa5554d805e) (ReplayFast.packedGroup 6 0x5d5c1fe8057008e10ec69784a52eba02e431b80a7006a09a40ba56cb8206093417f5519820213ca4dec06700da10ec2e996cb08664c0c24484a720763b2c13b82b703e226f4a8c44a58b9e1294219575daeb638a4bab974f205e0ff40358067087634bc20a85a50d62544c2e996cb260640ecb63818320360404b64575baeae5d6604d9506aeaf413c225975589ee4142ba9c6f720ad5d461868034ae9f0ff421d96b92e9713dcba5574d8066080aba5d051089e4152ba4c1831eee13ec82884470a0a412aa99c4ab2a655d1e2b2817100694cee0ab933aae8b03d4433447d88ca11f2ba1d2d90cf9567e184959eae8316842cf86932e7f14c4a90c45308650b76042952085ab0b7431782d4967f19bc3388669167d5cf63018742ae77096c17a892d054d5ce63659722ae6f21f497d5735876e28dab99c86b26ca16b2b97c3112e4506f6b9781bcae6303cc9e9572f8f1221eab96c377254d5c962699724ae571a441ae572981f25c9e04d9282ae4b031c7b3572387020d72b90c63d2aed5c7e34e95c6ae3b098405552239ed248a424792228ee305043b8571b8a5a04f2b8cd31d101a1522b8bc26d040d5c5604880dd01691df63be8134ae27074c1085711807e111498e570f88aa0232b86d6312ad15c2e0ae81ceae13013c9aa570788a6129c2185705896e543aa92d5250ed95c0e25580f701a55c0637886e92ac50a2e22a81650a420a2ab7fc17d012603a49ac96e0adfb0594b7dc0f9039d5be619083748557129c06942a1854218a415556f7809e59aa145c28b08695bd62868134ade70c6c0925585805e089418a95848ba3174430856f18b6a183ab6fc17d2dbd5bbe22b8434addb118c2ad56eb8d620812b74c2012be20812b73c0f901795b9607c9282adc71a341a98342a8ff0c24a3f56e181d211ec05a56df812602d2b6ec6cf0b0656dab6dc24f01195b66ab1813c8f171e2c0e656d7821a04f2b6ac24925114436027910cada70074012808cada3006c011808caa8b1d7caa25555aaaa049ab67d5632d355b3609686ad25595b2e36486c708695b2623084f2ad8f01b413b860503e21e4c3ca87610ee602cc0068122865b0cb410256c5849e183ab61c66b0bb955260a49548ad830cdc94556bf813a027c31b56bd8a4a5ac2b5dc03b039a1e2c3c6876f0eae001c09156b98b6a1052aefc23d2bbd59ae01d966aad6f00ec0a6844b2cd55ad651c8a2507662a0ab59c3f70b8a1082b58c15b296d5abe02080f901195ab625084ad0c6d5aae22f84f2ad531e6c3f553c58b064f12258c4b1097218da164c2c9059e18dab53c10b06420482b52c277016d5a8e04380890baa1842b50c22d06d55a7e22b85d524e1047622e811cad3b16cc1a4569b82b6149409e56998eaa1f341b5569789664e7ab4ac4b708615a4e112802b01a15a4611481d303e55a3e25b93d28fc7153c356850a80071f8c98e8003083d5a3605182c901a95a2e22884b7280d49de0819276ad130b2c112802b01a9382e01f8447263921364268e0b02f6385a6a2cd45030e05ec66256878c6616742d19673017a020c07d820505455a1628a8d3aad0733642c68cdaad03053c1b7567f9b8e16346e25657acf605ecb2b4df19bda16246f8567d81424b02b3dcd4d0b1a352ab3ccdbd02f6353ab39c6332ce559de34986970d1e0d0438295e70259344e6898d711b4e0c8c688567581be33eab39c2a92a0a0a9ab38c6771ac559561bd963697571a3c201850a975316742cf8ba9175a17b45d55373acaa37542228de49adb35b49b98d7eacdf0c8c30f566d82a2052468e566ba63a1dcc091566981e202640684d459a8a05e46685667808a0104154565d8c661a5c2ce85a30d1e0a9c15195ef2cb9596698e86db2cb159966d3817b1a85598e0729661812602caa82c59d0b465412b2fc0ef01c233eab2ec3430409596e34b869306b558ee2ce859f0db658eab1cd6391761344eb2d8d13063a3432b2dc31f064235cab2cc7cb06e1595e6dc858d1b7535b611a822f1ad9595622684491b9d594eb29818502f63422b29cd1302ee3512b27d64f0ea5594607280ed19b155163b79544ac9f1dbc0935645ac8a33440c18d12ac8b0614b22564d804601c405e4339867258dab25cde50b1a37b2b24c3772c6d591e04c80d4ac8b061c66042ef8cee0bba6c1cd831b4208ac6c74d83847208bc6c1488f88aa223ab21cdeb1aca359c2c38d629bd737ac6f085891bc537ae2c6858b1bd5590668e858d1a3558fe6af81771a8d34666b181771a95341e68c85151a0d58866fa96118b3a167cb0896212c7b17b42fa8a7cac772ec45d696398bca2ecaaf5c1552bd558de2ce85a32bf558d62ce859f14e6179c5385633ac6231fc2fa8c86ac63179c2f68c80ac5f36bc6d5847b199d58b62538432ac57169c6af5629809e012c6995627805204b2b12c6930b3e168429b8535094610cab11cdf51bde1b6c6da56218b3a167c543ca870bce29fab0fc59d0b460924102561d8956543a447c59f0b42148421a42ef856e0bba445c88b111e0232b0dcdef1bd216346b5561988b21052b0bc24306b558560ab835ca68b1a4c34b9344abdf010caf756139afe34841908db2ac2316742cf960f95022a3c2f28a88ac1b16742cf8a29144e1794512560b88b25812b04c87524ae0e5ab03cd710b4e36aab02c0fd09e5)) (q (ReplayFast.packedGroup 6 0x17b435d85c8afab1b3c29857d38c9e16f230dc4df01ca19f430d8482afa317b435d86deaf3b0c44bce57cf899a11f2be6d51302e9520e3579482af971aec2e357c98cb2516abe3c67308de18dabe2c22306b55f0e33984bcaf8302240438612af7f18ec2fa8678a8b7133433c481f903e19e215ec7b3104a0af433d820b28b55ef6105836506b55eee33486cd0bb95ee68988f05036640a2bdbc04500820a82bdad53b0c1111de23b867caf6700b40188174af6306847934c2d8c7e18ec61657af875a4922bd6d0ed20fa06a480b57ab8c9a20ca77dcefb0366407aba9d02503663c02764cec921f240640d98ef49d935d4c82381a11d915ea67ba8fad03663aa21d4c25f06160f1c1d457a783224112982c65926095e960d08ec6a61317b433d5265a4ca4c241d457a3996e5e8665085e719595e7e2fa8cb0af3b0eac3179236af37209433e4a9f8c762a7abccd56d01360aa2bcbc0fb01815e5632d867aaf27015c2168034af230904112578f8ce248da65ac5e519695e363f6883caf170b5c16a867327a55e260ad813caabb088caae54bb8daa52eabc3c5ed193d5e16153956129015e0e16b932f05bd5e0601680d2aeff087416a55d7abae18442dc577d844a0d629f6c6bb0caa17b42e493ed0dbd5dee320827eaef316ec92585c0aeef564c36e530ba4ca4c2abbac5c12bae0802bb9c09b017d5dc641a883caedf4d9441285ab04ea19eabb6c2230daa1d0c1ad85e306ca1b7aac3c66d05ae561c2ee576b8bc619eabb4d3dd01b2028c1d441e384c608740f147598c861a8c2d5430f861e1d62bb3d4eb2a6123b632b863b2a6217d447652538c8a16640f68253077620d43d39252aecb4c9499c52c98cda1d0c11185e325915d26431861d2e915d8e637821b294906f6332857b018e06f439257618c461a343985595ab2a19eabafc02b04ba55b2baec3bd04a60b8c637939d0f571eac437540da81a1ebabadd57725be5272babc303076250faac5c303075e562a098c04b02615aee0a496baa633054c98c55038b3e540a000c04b00010a2e447828aa933167ca4c565d8c4a5972aabc14b2aad4fc636193f0a767015c9d946218c7e1882af4c4412bd1000e0a98002ab0b4b84ac2571f8d725c7ab43c6252d0d553e0a1954eaabf0434aaf54618cc65182aa0c24f2a8154be231952e89d7116427548618c4a218242cc23d10b1158e2278562ae97052cba5533b80a64ceaacfc3772b3d5a9e0a596a6ad4b039cb5256b388925acaa3fc59d28fd174612185d0acdf08a4b37568981ea5a22aa5c1492a955596119956482d7159c0b553e38d764f8aa27c571289d53f612494fcaeab12ac9e3505188ae41423cbc2490f2d07d612481f4a9db04a4a76432d848e0cb2b6bc1552dad0476124811cad731174b5c461f8452187ab39c6252ce5598e0bc9662a2170dec88548578cbe215aa94c4532a51538e36a94e289bb091426e549781c6525a9a5c0ef2695517631e945ca8fb18f4a3e54638e72518a427c6bf109d210e35f884290731b2c41c4a0590ba2812490c0491241591e0789646a86b1acca1a540788a2501a958c45125614a76022929caea706640ce8f38aea30c3cba8574f8e2221bc38a5749a4de0e52b78c6150c325432ad0c30906ee5682993d23904464c9a416c24b105957a60a383f70a2a103caf48546ad8f112c0778744ad1b03f406055e38d6216faa7ec45d2de1142628486988efb4f4c33993e880071b6c1b94001a9fa000c000877ca8e70804a398202ab4b08bc2d381f183a607c29dac0f501aa5a349da53a380220322981c26705a64ed293bc0552b4941462ea8432a09b03dc25593d2a097189c26147dd8ce613023cbc5b5040918160a987568ac7054c36d854a881700fc3ee87570016102a27ec0fb2e4d02e607a93e880d702e4825844720a201ac27d8f7680d749dc05c904b087a4134223905108924154222904f087601ac022824909fa156c9448521020203dc829901b03423b2a27ec0b92096111c8288165203602042b19007087a4134222904f08765d7c82984a309d501aeba48e29274602e4825844720a21114827843b205e01ac0b390430642548c81d82770c0a1e5a035d2770172412c2239051087a41342249055088a413c21d855b00d640ecaf1842f260501aeba48e29274602e4825844720a2112482a806b00ce09dcb6386050f2e169419084fd20855d2e1908126ae9302e48258445209e158cbac9006a747158c80380b92096111c8288445209e4e8c0b2901b2e925d6471453a3a746158c803952d1c525d240e7901aa74702e48258445209e040407e901b2e9238a298ac79f042149de05c904b08924154223975320a1158e2b180b920961114827810101ee406c0c98eca8ac702e4825843d209a1114827843b0ac613aa81bc773024934be9fe8608817302e482684412ea926f636485388ba703f40f0d6bf017902e605c90072eae07842b1c4a3094e414c0d68eca894b093493b41e189d25d5a05cd75707fa015c023843b1a5e5d6c714974b1eee043c27f9051089e415425280b903c200d424fc0a9014e18da0f0c3fd087610542d286b12eae4144227905501721294ba7902f1a5e174c34c81e10c6e127ca0385630a69174e0e8843b094a34bc2e989bd27464c5481b574baeba5d2abafc1a11d96129c9e9575d8ac2) (q (ReplayFast.packedGroup 6 0xed4c82591582de0e6a933c6bb24cd644e8d285a7228964463ec87e92855505e0e1941697fb2ff433d58678cca619aa2dc5f528b50a0614080e704f9643e21484bcb21b1ae4c3887f12b5d642e2b994a4b2131b04535590784364beac82c3cd0731640e1e792fab2030ee453b58ff81f654b2a71c2532485507e2179891283e538c09d846ca99f4bec390861d299d63f643c94a49fc73f8c8a8549f8e1a198c23288330faa21e4a4f8394b1f71e543e558f9877205bca068689280163de26f848701ce19f2c7ac37707d563ce32b92fab1e315c426987d8afc35f8433c5485a4ae4c1ca428398af7b21a4409886b267a1aec34d86910d1a1724bde86deb1df115c1248612b1db013c02694a8b1d7506c3178736b1d30f0c1d258e78d7618f42f695a8a9d718f4beb95bb25894ca62269698a5a70f3c96953158d7253acc384bfd81de26da5fdd3150f752fde2f685e519492fbe356870297cb61c426d926c97bb19bc25e4bd181424f425e2c6570af21b0438e4b7b897a2afe22a843494772f9451d81c317ee4ca45e88bc509b62afc436874f0b2615b42b98bdd2dba2ff255fcbc517f62fdc31e8a3b27ee1c5c5bd83ad07822fbc55f532997ca15c45e28be509962fec3248a3b0fb24ca440b58e5821e638e0508174ab031b243824bf98cae55ac9884befa79250ac34e8bef17f20e1cac056db88c25b6ac70c56b31bf1b0498858dd8d961c12c6dc4d30c7a163c3f492c4b1b30e043658702b1af1ae438e45bb8d6216eac6ac40108b2559a994c7f3260e11f499494572856100c55f8bef286a2deac69c6c50e6d63463fe849cb19f0a5427e58cd88b6011c02880f51059632e0ae928ea86f05340859436b19300a4040812cb18f161c8d8543184ca50c29aec75926ba50aa9acd3592cc561b6084966ab07f191cc1f583d8b3a61b2c10c6973041000e11d80028d67167435954a98d7e60f2616c63d18590cb632394a883b7076c196555b809a556a9f5c69f27d5626e17a989ab18b020c30948278c8e52a40f688268bb71b342ed461b81d6186ac61cb6b18ba070cc60c0c70ae23c0ac5fc0b115b94bce2b892f2b17b15c4a0255938c7617d4ad79593317719642698678b173195433c58b78bea2a12982c63f26095efe32c84d32f7d62463699890b16b4d7496258b387fa1052c58c6b12be162be269867cb15b136c31f867cb157195c33c5597ab2e0bb2c54c4d31869629e0b383e8afcb19e4bf28480b14b075c3cb558183fe5604a1a58a38386136c2c955af8d3e56bac50c65d2ad1303626984db18192e1626d8b84b13f1a7c32285aab13b627455983b113f562761d783b51451626e12d82a2b13319cca4054678d42519ac4bc53f0b1d6256958850aa86f50dc09258938bda215ac48c42f0a71623e1d88b18b11b5ecc219588b85060a4c31b58898302397ac43c0c70af63d42c11d823261d6216b78940cb10705bca0058818b024912c3fc7cf072961f6bc985e0a67f19c499f587b81020bfab63c163039d0ca61948868a8271b3c93d426388ca19e4a098494843f098c10f473d8e7a5b1ac3cc57f2a7561de2bf97d4b0eb1c3c12a97ab88ca5eaac39c5ed0b8d61c635c9310b0df0f34422586d8b3e18246fa55878daa561ac35c09b2dcd61a61e795308f8307b4a5487c10655619e1e987aeac13198c0b783d10af65824392586587a2562aa01c5792805618e0bb8ffaaa1b0f3c33282572a19618624f8174b0bf17541ac585d82de0f44b0487aeb0b70b8c33d585986120ddc1ad5857af7a5f42c2ac1a11e7d20d633384651069614e31782a6b0a31994b8f584f843a0d6ac26d51b309711cc2b25849ab4227d2c23c2f50549611643a930718dd610e331857b0e39610617a82a72a1e5202c1fc5e7295160f632e85ccb0770b8c06382beb0734924aec8224b06f217c089837d06b95fae043837d2fd531fe2fa8c7e936f08dc4db5835879a031c7a7574f87665d3ac19c25b05ea5572c18c63b10655a2611f9688b05f0f34bad582d81e6034ac15c23f05fd60a6a3e92c4b0431a3c2ce929d068130a66148c4f099a32425c4d8211711546e189951ab04f47ac8f886db2371609631a847308ea599c01a58238c5a606ac10cba1099a2e42c0fc6cf0d310cbe1978698b03b14e422a9270b03715fc2b255cb86224be492386d12b9560660bb8fdab02f19c4ada58158b0256daadac6cf2b69604e874903d03323c9ac08c6650f5d603e91f9530b01b44bc83881912189602e11e8224abfb15e4afe58098cae18f4a06580794f250ac538574fae9e2112c02c09101ba02da97fc67125fd600e367857f0e6560060b78466a61f15fc98757ffa3de3d1c0d99056affb06247184afd95ea179c57e45db8cd2176abfdc5672a755fe6412881aafef011c02285c0afeb03cc43357f38ace5e3abf8c13b02311a2e2cd868a8f871f0c43753ad8dae4eb2bf7c6310d310c3e186830eafdb14ec35752dd8d864b72ac3c66b0bb5480e33b920283c700ac18981e3043a0764316846f2f05087e10f95868d5f1b2c357837b0e095fae09e835cafd31aacbba55cb82e2572abf3c67309855f962f184030b711d963e68764afc71b1c2ed57e1891a171abefc05500ae1782beed7d311fd5326a6496c6a6131954984480181160892359c6b310015f6e10592dcafb3075c11257d78caa) (ReplayFast.packedGroup 6 0x53d4a0d8f4b0d622e8457592531901197e32f85710aee319232fc73d0cbe15b4621473d8ace56f4625465f8ace56f227ac4f517be5b745e9857117cd13d62b68be689ab0b2443341bd87a606f224ec0572e1d126e18598e888d730cc0e2c49b160207145ff8be913a6273c24e930b02d211acbb98a8f0162070c65b83c11d1250841e18bb2893b07140b58bfe89370714c18446b97d215cc2b68571197231d4b6e8c5a838b071465c8be9196e214454741c5afde0712106d81b0c5a56d20e2c20d0abe56f410681c518b62da45f493dd079a4bca106c49d038a2da45f4857f0b02316c1e680c71dc64f1c06b90b301e60b74841858d2169071610682ad08d2126c580849d0b02316c23584d509d2071226acbe9099630ca0e2cbe921520f741ef83d9212e421c85080eb038a133e11b9352893711a424d849da48a2fa462d849d186613a426590bc893b15c45f4449b8b02316c2bf8c750ace096c4cc933f0416030c24d98331955126e5f4865f0fae20bc38f9399186511ae1da8a8e88d3157cbc7420f8b025e3a106d3a3041a1d44655420d855a2fa4368930d18b6031c107820d100a1ff4993420f97d21b449868c5b0ae215fc987862d186613a4c0d84cb27ba3d92106c6d1261a316c12b83cd323e083410799050f6a514c0638be90cc2166c38789d1139a31d4361841d08d21fe461984652486192465b44698ae2126c24e84cf09aa11ac23481310a3e147427a85410e796416368930d18b664145f4591f8da24c3462d80c717d2198416287b5320b1c7c993d44f18651efe1888223265a52ec993835b064f0564a5b428190ee1efc43c87a926ca191c12a8303075e1a9c0f6832d04fa0c9c140832b0b5a112411c9382a74752445b4476b80de1d5c3f0876b27461082a45c3b704aa0f3c3328c88a7ef522c9fb590184960bfac7ac64b07821c4ac1dc3d102de5dd2c18cf4b17fd5fbe0b78a8ea90b21d43429484aeeb0ee492a550b83063a0a7a4c1931ea1325633784c6984f091417f4be98e4232525d1d2e72596213a5abc453086929de1e498f48faf1b0c7a4472195da1f5c38f8c270e42647c5ab4721974629dc3908be9270b0ee40b786170e2221bc38b5337afde15928e8c6bf0e49325e17193048b331664c184c8f8b065e3a3e7c7cf0735185e12b9904890f03f4b64447f890e185c23f4c838b3e16743074ba38c92309a576cc8f192e2e8c6418aec9913474464486852a15320e3908be9076e095431e8c8310ea495c98387130d0a0f441ca4c838e422fa41db82550cae18f46418c898f5e19fc8e84c838e420f445f44ba3992e18f43908be919062e8cb9083b30d4a218c9c2923f19122d5a641d5a10c7a325c39d872117d2320c3518a7707724e145ab83c906ee0bd41f547d78e422fa464a99010fad31363a882248faf1f5c5768c95191e21b43908be927025c8464195a117451f5ebba872117d21f5c12a8395266e323c64a863d10da1b449c08713189a320abbacc950e422fa4c8097750d0a21b43898c94aeeb1c845f483031746323c320863b15da5684641547f8c7a1c4a99bc3d1192d4bee36085790e493226c198c8907a24b9a633c4110d620804bba95e30c4e184422b8400989b1a94a3f8ba29333096c99b472193321c84923499b8492080a18bc31704d20eaa390c3c3174632547a58aed18de218c91f886b0f5229dc1d68999307631345ab872107ba0f7c647825305c65dec4cd90948e43266439094b3192d1c864cc983b0e42159c9344c4d93324cb24cdc17921d1266697d94d71746313464b8a771332266c0b88173258260ec7a58aed184e5dcc0588e650abe07b47498c830af21ac4a7a8c66a9af0c4435a837707860d0297dd4d707864beaa6bcc4d192e29dc4cc899b02e205cc960983b1e962bb4a6b837d04121ac4a7a8c67184e5dcc2bc80b10abe3a4aa6bcf4b2bbe2e8c1888c4d192e60ec576835b0d6e1b5c36a8c67191215e432e872510ea4c1c6378c94a843508463752fb9e962bb453b8c2701625dccc1d8e8307823252626ca7730763d2c5768c8f25f62d5c64a83c1325a2e8c3689815189a4f74a6b80c707423cfac96c99b13321ad41e195caa5f751646478ba3192a0994a6b978f0b023132494d05703323d1a390c92925f61c849988c4d0cca1b046448b5725de319a7a4c65f1e9160eec1d8ba30d6a0c2ca0d83c328b22d5c1e98c970da20ddc9d6972d2dae50f2c1dd83b192e0f4c5ab8a77265a05a41328c951e962bb41de864b191e195c637886b10c621b4412923f0f024b246449331034606340588c26b07760ec626992b8da26052c1dd92b192a323ca6bcf4b15da0c443fa8c5718de196443587b3267a64b4105983b16ae605c1118c6729ae3222c1dc65904a660eac96c6d106b6200c1ec9802b257122464a8f4b15da0ef4128862f04ca50a45ab8667018e0c443689339191e0b8c637886b0f660afc105835b07b20f8c792592984860d62c93c64927ed649639d9204a66f19c499b5923813600d2c90c2d7279a04e41bf8358ae935bc4c4297490e25647ec0b8c670ce248dc64785670b0231342328659099a125420b841d24723222c8ec6b5008a010c1a258ef8bc263bc2ee51f58b1647d2c8dc23105da1eec3c98757001207bac41c3b931054d1e35e9346a8b71964a2d591988ae10cac8bc25302de))))) (q (q (q (ReplayFast.packedGroup 6 0xf741ef835b04864b8430682db019e1184b6b850d1102195432c8c589103079429d86790cf603bc11893191ab216344404c2f8a764dc4065863d0b3a167c64f8a850caa2fd4642871710d6209433c84db185d2fd6319859d075a0ee462b8bf4a78f14ec347850aa77314ec9b8868f27320e049ba93a38d261a5c1ae53998e7660f29bad5eb0a154dc6065868f0bc64aec4eb5359998634d423d8d30951f2a3c41f534f9b02369413b8ce0a64f36046da83211a454c3e12192e0910335c46d88d591b5e00f40a8844b0a96203498e804f009a22046d68d8504864a22985c59d0b3e4b36042953c9967167c2d09918995f1954653c6a32239275e2cf89d70bea179465949d78b3a167cbc38ca6904f19dc6d246a78d261a5c165835a8cc316742d1828f0c8f091410145e99ad259c46ab451d9abe33546a380e502924d62065c59d1946167c65786330c4a168c35380cb18ae300c28e86470bd20df41bb8661040a4c2a2f4c59d1946275c4ed859f195e4c9c6d38d5b1b2a36f411d814f01d6179c2f492b68c8f191c31980cb18ae300c2ce8ca30b3e32bc34b85a30d1e0bdc17a8203160a19841a08bb7075e4dd2323c6330196315c601859d1946167c65786930d2e168c3238b050cc21b8eafa835a8cc30d941c0837708d62edc34f85e7075e0c0c41346478a3a18cc0658c5718061674651859f195e1a4c34b82fb19764b841ad985907022edc23583b30bce36f228ec6330196315c60186a70d261a5c2ce859f0c120e04323835b07d2090c27fc2f525c10ca62cf859d0c121a4c34783f3023f1c0c231939a8197167c2ce80cb0c120e0436c86a713ae276c349869706b64d4c12186f707ba1834649843b08c2047c6b28d571ab2358c0a981eb846e4ee208fc1c31525032e1d6859d1946275c4ed859f195e1a5c065836507020ddc98783d508d658dc5db86bb0d3e179c6bf81eb1b4207b40758b052926300c5498cbb0606190c389832910d621a408f936510264e2c2d484470dc5032e28e80cb0d4e167465189dd13b2167c65786930d2e0d742ab846b0bce13fc6b4451d8d4e167465189dd13b2167c65786930d2e1a3c382846b0bce35a41ae84ff9b92067c0ca8d031a9e04be089967c819727744ec859f195e1a4c31586330d2e168c2d0853b09fe596c10592e106ba04bc0ad808d279a032c16d8035019a04ec62f8c790aee1b0c3eb841d259a14722e5c529097913fe1d682270a761a9c2ce8ca313ae276c2cf8caf0d261a5c2d0835b0416086411e823f16da19849b88c931976190c351938110d64d9499e85cb0bd213fc9a784152c0d13fe2ce8ca30d2e1a3c6a985a71abe13fc1a295f9176d4d3e0a781c7256d172e6d98d691b4216a42e5814f01d64d3a9b8c6bb0d3e179c9f785c88d4f167465189dd13b2167c65786930c661a5c34781c1261e1a9c1ef83db06ba0d6c0ab93530e0211ac2f38dc925ee4dc4041821916da4bcc9f483ab079a300a9b8c62b0c664dc4970535f81e60b6a9a9c6930b3a167c347860904861c0c3e0c4630c191a9e0e0930f0b3a328c31986970d1e315c9a98c0308d64d7c2f186471976190c35186a7068207942d587e710d251d49c046a78d2618cc2ce86250b3e587c151939b07ce4f9a323c5e30b3a328c2d18b051336191ca418bb70d4e344c18183af02361f029afc1c1261e4d4c235863318ae300c2ce8ca313ba1a4c34b868f0e0a1c041f38cbb06b64464582929d30420edc6b981ed176d44660b286330c4a0a9c88c85572d5d4d4e3198c5718061674651859f195e1b642f386091b7a4c9ea3a8cbaa61f1674651859f195e18cc312838106ee18242359637176e179c6bf8d6903da0f5c1f0930b85462c12979cd031b920ae46d052538b3a494a92fca8d152e17b45494ebf9fd63f1c15c8ebea4a71ac4a7a523b882e489a41bc45f106d45b68b691ad04ee3a8a913d331259652a28d5d1ab22d209dc74e522180660884219504b8c46412a850cce11a46060c6b55097917e0eec498432986521c4a65cc54f0dfd32dea8d925e9957182c4158856992b192434e85ed2b724f2263acf670926488262dc69d31cd314e9179227091e3dc2619c46f19292ffe36789cc97671194a304b698cc6635a580d33115af21d4547d3072855274e33486cd2fbd274622a845f0979273e89885c522411f0e1df947e86571f0c195482f8c96538a32fc0452da913d627a865f197615cc648473d8c9e07dcbaf465f8cbe13d439e882e939b014c02b8538932f4d7c383473d8e7a159c2b9857b189648f453a899702e6264c0b892c12b362e842378c250c92649c4359365139a321ca0f866b085e56cc22f9566939b2e84352899713264b0418894f51e9653cc35894c508d63204b1885aa905f13d432f873d0af215cc632473d905e1cf463c482f93b22774649857118be48f40b4817102e62a4c96081c31e9653d44178b050d6a2edca1080b1186d20be1e083bf160a509c5db473d8ada324a32fc4f50cbe300a359c6d706261a6232fc57317cd13d627a865f2dba1cf42b88c5d0cbe5b7439e857114ba1b3c417942b28ae314c3598b92905f1cf432f820d2dba15c452e95b50c5e05a44368781181e315c7a583ad24762b5a402c3bf24763d2c56b47b58b0e443a39ec65f2b6a18ac329862f2dba605c5aa8c4b14ea3244612870b08ca) (ReplayFast.packedGroup 6 0x1341209281297e08ac2048d5f0292375c15b8cf500a20ab43b785a30b424fa4050807901e200d466a81072a95375e6e78dd72c0e0bc26ebd5f91bad585e1eb8db6aa0316742d1826d04ee54046bb424bac2e092c67a819f1b81585e1f08d5e8497090494093b31b1252fc3b78051049635dc1f08d5f0292585c02080992582041c05d8db7064606140905617a76636241209281297e092c6bb8cd52c2e0f546db424b80a2092c120875f0b3a168c02296370406137419a831b04da33546db81892a8a59840a08d47025e34c2b0bc27b2cdd52fe6e7859d0b4603bc07180e91b2e33d466a80bb09ba52fc6db8d7704da59bab03c43b2c0d4ece1a78d311b82066c6af840987ca375a120c62b0c661dec9d98241069e585c9708d311b82102416d819b1abe58ae07981ceac0f16742cf8dcf08964dcc6e886fd2d8957e62ce859f0cee57e46ea53b39b121e74b038dd5045e4ecc10881d32c9235da9d9cdc11bae0ad41f18d968813050408481350a1a1a4c34b859f0d1e02240b393b31ba210246e656198a1a167c2d085130a2e374455f8dccac2f092c970834f0596370469881b119e9584e026822f0ea5581e2ce859f1bae57e637c8608abeb0f9c6eb55dd86e263ec0f755b38bce37529a9c43b26a6110cacdc5971b9954f634b868f0cc20d0ca8254e38db253162ce859f0c1152fe04c95dc8177026405d54a99b6635fc18e8dbca92718ac31982db261d520e06f80eb19d951d62f385e508d55086a10819103263392a30c05100aa0b7aa29c67b25b251fa6aed67f1ab9047e349859d0b3e1a3c08f8700a843349c0d28ce8a7df010c2d185a10142043c01a53e7830633229f2d3e3177a2e0c1dc8a2ea7c74f8c1df83b118114f8e54c83b314854ee688c8a00a6f74dec6ec5375a6ea3582926d24d089e11346f0524da49a37b29ccc59d0b4258629bdcde50b8a36329bacd550b8a35a29b8c6430d465ccca1553538892113c6e853238b3e168421a857d086549466fa8dd70b4e360210ac2151ad12b1e88c8b0b14020ee45635119a23230241e08a42a2330edc1da8a98987730ec6d4c18302f23422323c59d0b46191a6c8cd5704ea356a65ad3e527c532a66638d5704ee354a64fc203066a0a9a639c2b71aa931b66928ce7033234fa62cc2430449315619687e710d231ba61dd37b1a1530be11f92e097eb055c0e749d7846608dc6b748819aea36a41908d148b974b841af45978b3e1684294843489ff4b841ad43939396179c4f1436d8db64ada10ad62b1aa5032e2ce859f019608541b68cb519510db6617839306da0c6c34986970b3a0d741ad83492bd6584a1c9c36d185e1a4c34b835b063630bc9d1930b2bce167c2ce8609268a1a3c9a982430dee4c8c9ba436d985e1a4c34b859d0b3e1a3c1b686090726165c126939b08c61c0c1ee835b09fe60822cbcc2f2616579c2cf859d268a0854349862b0c661a5c1ad824325c2183499182db1532326423081cf07d20f24a6f81c31876358c6af847b198d0e4e10a8bbc86db0db410a80cb0c5618cc2ce8bbd07922c2c1c98da105c62dcc16b82db253a537c6bf827719bd0e4e10a8c2f0d2e1a3c1ee866126d60d1465e84fb2c450db661782150d261a5c2cf85a30d1e2ef41a0836d03f60e4c17a959c872708543198c57181236f461793452cba353c1c98dc886db30bc34b869330420d6a194c2e316e50856065859f110230bc4eb85970bc64e8c2e5821506521bdc4d38c8d0caa2fd4af5810d0636327c6e88db10db218f4547867b0cf208dc077836d0f965c44a15814f10d635949b283df0eb20794b3b4bf59b62178c34b868f24a23474b0f8ba7064235f2194c215185e165c9d189d726a620e4349868f0e06153c53d8bed2d6205bc6a842158b96165c2f189d70db230bc065863d0b3a167c5fa86f708c64d4c6da860d273636441138249288e36940268d811ad60ca4075803d03a6053c1d692b706e64e0427087c510d61d7441298b904292fd606585cb185e165c98595e70bc6275c36c88810c7a167c6d881cf1aca053c5fa8a8d1192231432a81c7151e19e433d84e1274d2fd60e781c31ac9172e2cb930b2bce275c440859d150a32140e781c31ad61bdc6b24597985e1a4c34b835d019630bc4eb911926e21a3c95d88810c7a18ac318859d0b962fd4642871710da1d3c0e185970b22132426985670ada315425e852918d9172e0658c2f13ae44649b8868f257622042cf85e5191a50ac436874f0c5618c42cf81c30b2e164426484d30ace15b462c85cb18e54dc62ce859f151a179454251198d1e4aec34986970b3a446454293a326e24944517961306920d6a9b8c54f2dad446634792bb268a1a4c34b91191ad20d749b885a30b4205dc0c18d4f19be026c089804100694dc627d8d20a2331a3c9b592bb268a1a4c319869707be0f9c62b8dbd06b60f041dc9119158d275e4eb80ca985f032c1c089d793ae4e62440c53b26e222041c093988b5362d42d44881910214ec64f8c2ea6330f241014c9fa68a1a4c34b868f2576579c9859617264530be29d93712731220629d937111021b649cc48818a764dc4347888125764e62440cc2f0d464ee41bb93450d2e647429d9371019618f4349862b0c6616742cf868f0c12579c98593a3297e49440868a8f25824b1443593650b5616a40f284472906)) (q (ReplayFast.packedGroup 6 0x16742d080132b22030c31586311b9e13046ef859d0b3e29626e7c59d0b42373622884149a6716a406180130c5618c42ce859f082e34cc68b93990982379452cca5b14b2179452e4dc1828261b26dbc59d0b3e4e6a302c4410c09365e9cc8d629a6718c420b862b0186132426085a9148a295c26d8a5c8b53004c2d48c3f1a7e34cc9cc8d6301c601242ce85a109ee14146b28d171a161054951814d1ad200ec0bf80851ab60304136829b052a355c94985e9271534ce6638505187534c6b11846b188f37d44138de898831a4c3158c4082334e64023862b0c621a5c2cf8057256204cc9d484c30a0a14b408c4c4187be1cc261fcd31002516a62af8d970186004c31586310b3e4e6426192b10b52165e2cb8de3091e37722d4c01309ee167c95886930a6236ac28b859d187e31042d485e5188516a600984f70d26167c95885310b3a30fc62386a30c8616a228bd5f70a2e14442898d328a2f376c28b8d369b57055ca5b4d978abe030c00986930c5618c42cf8d672732130c6b192b10922358427b8d652c8614c42888c3c9b1316742d0809b288602f23abc05302261d5a6afc1011a8f05940e74d318b3a168497b84149a2f16742d0959099eb141400945978922124c6ec412188aa165a013c05128d9004e0098d171b12357c0ae80270abe351c0e780f901e6048467a81a51a613626013855f1a8e06546e04d7787ae1a4c34783df0e05335622f855a8f4316742cf96328f2b043496044398f421f2a120c10d2d35009e6e980131a2e009c12084fb1ba216246af82ef82ba4f02125c6930d2e1a3c99b42419ba6009c1208dd10496004c68b86930d2e1a3c99b86a719ea10e40418087039e0bba353c05127dd092e28685110496373221ccdd30b3e16843539741187a10e42498dcc8d4f030c6e980131a2e010c3158631098e114c125962526760bbe0d08d5e8497167c2d08b568483004c27d8d16804f374c0098d170d2618ac318859f0b42009c6af815d25ee073c0798cf5098606b40d984331a8e34c408784fb0a625712090c15d0086014c086962b2751004e3538d5f0026009e6e981a31b81004e12580130d4e58fc3ca8cd51abe5d641778d9701d609046d58121029635dc6e896bd1a62042401381249aef046c9e346a785de090435347958482092c00982ef0306357c353d65b288e1026315863325c24d7c34986972c2a073a177c24b00260bbc66a81830312357c1ed8db685df57d412580131abe58fc0c298cf1b6d092e1208dab023608dc1198d972a7a35da009c24100264e8a090c2411b5616742d1831b06420c7c6bb8db70536081a013c1090096373c1208dab029600ec2cf85a10eda1dcc3bc931d087610fc6e696f50869004e0138dcf048236ac0a5811b00761a5c2cf868f0812092c3e587730f2a1a9c67a80490ea64a041778d77068a0c84090801303e6289c1b894e32b651d5e2d185a10082648a177c0271b9e1e5401d8409048236ac0a586a719ea01243a9875f04961dcc029811b0c5618cc2ce85a30b420114a9e8d9705de0c6c0908107001a042c01a8d4701363354059826d13364a746ea8d8905b219dc15b8a1285df090408d953d1b2e01246d5814b007616742d183492c3e081c6c48dd504da0bba353c0271b9e1e5412587730812014c1208dab029600ec2ce85a30d4e365c9488d77008a04bc6a3810b02420c6c18f83492c3e081c6db8d891baa09b414d961319aa1d7c3ab529184961dcc3538d97004e373c3ca840900a609046d5814b00760c84b5381211a8e001c009812f0ea601049408cd504ee07ba353c2411b56046ca9e8d772d4e351c35380b88f2b03bc0768d972bea357a125c0271b9e1e5412580ef01c652fc6cb8cf51b12375e11f877585964b82125c03b004e373c20482411b56052c98e804d1b12001c1208dab0b3a092c1a48d7706422232204c43b089610fcacd8dd084970c6caab40278496351c08582411b56009c18d84092aad009e1258d47021609046d5814b004e04843ba87cd08120daa3abc09301ce02ca013c24b1a8e09046d584090296046c01d86930d2e16742cf85a30b421a3c190831f1aee36dc022953d040a587c013820706920a6c6cb808b1baa09b46c48cd501ce0134b3087610eae44349a98dcd2c5a4eba125c2411b56375c6af929106360c8418f8d771b6e587c1ef824aa523090408d86970d1e5d6466a92911aee0d149d98db72ce609ec4f653b38482046c34b868f25220d14bac8dd71abe0f6c6bb8cd50c6618946cb82a504ee27b2948d29119ea375c6af9501276634c2a80c10117e94ece0d88dc0a52309040228dab0296014482680a1025e4b046e98d31020e5864a928120881316742cf822704763754230860c84971a4c3478dd50e025842120c24b048210246af8dd79b82068c0cf8dd3209a33d2120cdd71abe09043af8d47252233540be93b307c2365a9d9c0e72a025982948cd4727660f846cb92912c2e042c120876f02fe048418d83232c6e35da948c163049603f40208241250205340a08dd11a62117c948933b1b12091c6bb83d71b6e09d4b3753b39abe375e6a382410a3b1dbcaa4424b84824a0401d93b31b120134a5f824b1b2e08ac2048d5f0292375c15682b719ea59a4afc8409276636241258d9704560134b03803b19aa540428e55f98496365c9d98d890076) (q (ReplayFast.packedGroup 6 0x1e2a006c0130b3a1684ac880c30b3a168c006801519ea01a46f68119047208d46cf84dd193e158a034c015044e0034061862b0c661674312859f0b46147411a8069136608941a785e92c6e080c26e83352f0926ce2ce85a31b0613746b64069802a14741178cf5001a004c9cc80c3136636342c680689367030c67a80150a3a08d4006822704722ebc64f834f1365327eb22866127ce34325d7c6330b3a18942d18d6f193e58da4d9c0c30ac617a66ba819b1a51158eb2a961080d301a4695819b1b0d01a60348065044e16742d1834f1a1e332c6b6963704060c6c13681830bd1147667a801500d20194113800d00264e64061859d0b46592c690851d2c6e080c18d833504da36f40c2856319be17a6aa2878a8ac733d469080c3001a005400993992c961474b1b83351b7a06142ce85a30b42137420a8d8308a2550c1a785e88a3b030c6b6834f1b92066c69d41199bda08d46be40158026141400a8d1d018659b4006851d1a2e004c9cc8de101da49344e28d4d0232362466d4119802a030c0099399249a59b468e8de101da003428e8d17138a3534023954f1a6e014c0978cfd033e371a00ac0132732030c2b180c30232163400680132732493428e8d1702a216742d089b300761d4c037876f0fc210540428baf138a59ec00a952d19b100566ec954b2a9e005469a8423069e4dea4d9c0c30232004c9cc85052c81046600680132732493428e8d170232030c0a883650b3a168420a8505011226cc6718cf12566143468c8d07296e34240ca8d149a33345c0a8836519e24c849598089138a143468c96350306335c28a94b7198534666628da92c69338e0099399249a003428e85a10b3a14144d984150112021468b80c302a23624ab080bd0052338c01d89c5256635242868515027a3492671cd090326338a678c03b007a00e46788cc09a2f30fc1a79628975f1434061815100264e646ec804f0a2a34d40ac94b71a9627142828d1a938b05dc69949b380264e64061856381b61dd4b288099017914766e780128233004c2ce85a11b9a030c0a880132732592c08c8cdf1bca03b49268ddf009e00e43a9876f001a14149598d210a1a17a4aa58159020e04f208ccddf009e030c00993991bca03b4b258151249a1414690803b0ac500360099399249a030c2ce85a1175e0464006851d1bda379466f964b01da14146908415007611446ef804f0ac74acc3a985e90ede1d5caa48d4e8a3b004c08c800d01862ebc9cc924d0b3a1684282851d1b6236bc6678d110b1a03b401d841508a236b402792b30ea614543b78d2d2a921d5c6a1451d80264e6428289b302320034349868f0e0a030c5d7924d0a3a01244e28d170b1a3364ab08cfa8a3b004c2829399018634646f08d1d19b603b46c485630ea61474b3d4d19802614149cc80c303821b6c5f4858d2c8233646c495611a3259ec3ba8d33821659aa4d9c6930d1e1c142ce859f0076347436d89b2938b004c08c800d0d261a3c3828049138a345e66d956119f9158e06180130ea601bc3b787ef0ac6347466d95491b12353208cc119047208ec11a8d931b2e35c208ccdb3046e08cc6d08d971afd003608c80c301ca004c9cc924d001a345c28296bb1a41345e061801303061414690400d8186004c0068d17030614146884d1780264e6400681190186039401c8baf249a373cb848dac801b0464349868f0e0a004c00689c50a0a34724e2c6db17d1003608c80c301ca00e4349868f0e0a2ebc0099399249a060c6e7800d0db622e49aa400d801a376a08cc0c3175e004c9cc924d0b3e37acb258cf52c8204646d8823b001a376c099852d2a9e34da006c23b0186060c07280390b3a168c027910d0ea61d843b7954b024e5d2c006831b1afa5c5c05941198186004c9cc964b19ea59046f58baf249a16346d7823b0abe030c0c18013273237ac07280ad0b3e59ec4e28dd9256212dc08c49c582165bda064c489019126ce4e294751365340e2ce859f0c1933c66648339199d1e56029879489cb112c27293170a8933be07580e5199930fe027804d1b152ebe0a88ba9829e36c23bac0ed2ce917a66f696851bbd0d0e11b9556818717a40618775187e004c1ef83e507ce1a4c27b868f0e0a141434b868f06862ebc68987a1175234825d7c59d0b46511c1024ba99b7a36843198625054635fca6f827519be06244f647a18b3e2ea43d094750bea2eba061c7750bd230fc06180130a0a13dc67e8ce31a061a4c34b868f07be0f94678834319de1c1418f963a8eeb345c00945e98026030c674859d0b4256449cc85051ad2358c2268d0b2ac2331c07485e90eea052c0a68d59319a35923bac7751aa6375c6aa81d3009a35a411a803d0ea61dbc699952b1a7d34ce6eb8d5501ea0284aad45e99ac6558466380e91a1635a422687751aa608d401e8051008e18cc3128d570bd232a415288e11a6604bc6938141271534ce6638c3b13f51dd66b487751ab24e64349868f09ee359438286db1a66365e282953c9a6717a423547759ad24e646b1859d0b46091cb1b833904060c6c19a8d0b09ee35940a695610076356c136844d0c66189466382a701d20624aa296130eea355261fcc3f1ad5296619d961e904f209c6fa47a18b3e58e45d445a98f422fa2061c013018630fc2cf8489256235842478d96818716a469980132732) (ReplayFast.packedGroup 6 0x4444812912b03621ee478049cb89b64db24d8c1ad034a409a4c8cf0303523b0a4b0c07b0086011c03f98170abe156ca6389578d22142a49ed08329b64072482c6ab2865238670b8fa302f23e2a469c14f1f9d22c636785349003190c32588da8f7301e400d85d78b02034a253c813281e142a228c6d7081b1ad4203439385ea5eda05bc0b7011a010c02385672f1e5b44b69840d08de114406589a50ada25742b289e713121b5c97787e3039e05d446389cb13c649241cf92530386513435d869d295e183c4dd886912660e4c9ae88131f5e0c8436f44518ace5e3c05b808d081a010c02280472da25b4c2bc857312ea48f497787e313222fa44a6899f0cba073c0ba869d0c92494c97492c50c1e26340d185e7042a5ef4a7a440d881a15ec2b98962881b25c42b889a4867718f497441dd86120ddcc8e40f187a20c0c1d99884816f159cbc7805100ae077405b80f112e502de2b3978f03ba02da19ac05500a218d431682de83bb0774142c285053b15e42bd8960850b015c029856725d9077602b80510ace03c62379272816f015c02985670aee4bb44c540b381ea60aa003c0491daa54fc0039067016303dc1424007800e41cc05980b0800f03c405b85d71c5e001c0ee80491daa013481c82430b5e16c4831903308f6234c13b903f01ea0bfa058c0b70bae38bc4708957016222c2078c0b70bae38bc02690392a7e4a74005903320e602cc4d889570b4e1144c599062816f175c71781dd009a40e4a9f864f001641cc05b845308a2419c0598956816f077432780491daa54fcc599063120a54fc026903903ba193c00590730bae38bc059847b12ad002e12184570baa1832003c0491daa001c71780f10539001e05b826d094e012476a804d20720b2c81f81dd0016001c02d805f00ba09dc81995df253a0c6c19a833b0b4a16dc8238f7f20c64a34aab87c70162103214ec0b704da0124a7d8ed4816f129c0ee80491daa02dc71780f101320a7c94140b7894e012476a804d20720b2c81f82ad03ba0024002805900b6017417695990f761ee43e487930ebe02dc4008f7f0306409c1eb9047251a559418d9033053a577a400d53f08a2012476a8801120b54d4833480188f61414831445188a61144833847b20c5129e02690390432088c0248ed5059640fc156800500ba414cc1c84a70bae38bcacc818903023dfcc7290108baf012425cd5611da9129e0248ed504da09e4a6f8e2e85a31144c5941dd80923b5402690392a7e34e425c808503ba0b4416980cd094e18da0eec4b90106013481c953f100207742eb85d9044920060248ed50972020c042804d207254fc69c84b12442089495080a501b1175e0248ed5097203d481f905d01ee419c0788e2f0106013481c953f1a7218bc31a81dd246e08942ea9073016624144ed83cf2e5a24f494a88e12bbe09dc81944b980923b5402690392a7e34e42eb88010972219a059c0b30cee40fa400c0d5005a00ac05180a52542200421945d780923b5402690392a7e34e416893030962034a253d69f0e8649c2059c0491daa013481c953f1a7203d411f82cb05fe02cc65f9299009a40e40248ed501ea0b2c69c953f0166175c43340b3809a40e40248ed5059608fc07a82ff0166411c1f19074850b114c25384ec81670a64717829720a6012476a826d000a016402e82850f261d84059818720ea0f9c8134285809a40e4a9f80091a7209b46658cbf050a0a0c6614ccb84da0a5c1498cc3a0a640cc18e81ee997f0b2c25896890bae4ed264fc2b705d90bc633b844d05e12ebe04180872c4e4a0a5d5c23f06b128e628086988eeb28dc65f8a430ae6290451c8cbf14861ab451f86b90eea28d46658a330e3a4cc43328a3b25de281251cc69b193e21d23baca370eea14fc5d54775975632fc52186c1146e15ac34d877514762ebc99847758d6228e46618a37197e290c360856b0d361a444348863102648fc38e86650ee92ebe43b88130dba179c5d74ccb975628dc65f8a430ade198c35c871d10ea1ac49838a39198750ac5204cbf947a28dc34686ad147e32fc502946b0b0215fc5198a350d7a14fcac98bae997f28f451b86ad147e1a6c32d86b11472290432185f5197e19e426d8a30997f20fc64fd307279228c25d7c6b114712eae3568a3e8f1f17d432b86430d724c4443c971f262a4d94ad64775aeda28122f4c5e92422123c90545e9892612449044563801a100c3478d470a1513f6b2f8ced01c6366a20fc4a30ac5009e02085a30b42009a097c4ab25b504665d5800c81870f849d140bb81ca037c05d9651197e030c66181190322331208cd04d033a3372061c0e501760464b28841f19be037c65f8dd7199617a466b85c509fa014409780c289fb00342ce859f008a26b42d38cc88187039405d8cc5032a334a05dc11901da030c3ba80bb00a2375c6dc8d8d0f1e13f46a581951b8913f62d1859d09ba35ecaf78d1b2cde09b427e478f81da030c2d181190b3a13746bd87751bae36340e980990f1e019406d955093674a043e3836a8187037c0618cf313661d5c0ca8ce6936733cc0cd8ce48f171fac3cd840e8bd3129c2b1c59f0b42548228ec693266d107e2308db6824f0fdc20f411981d603b4a418cef1b36030e04c950680d3089c11c823b046a2ebc6c94013ac223792006c01309ee003200ac1270ede)))) (q (q (ReplayFast.packedGroup 6 0x11e402291691bce195c46c863d0e1a00dc41288330cf219f42f185a72bc626d447f82b12a6121fe45084690cae2364c7084db0c7a00dc02180470fc623dc9b1891b0d4a4b1c4358863104a49bc33e887f05c624e47a588d691b3136c31e8037008a011c43c8875104a4c1c33c867d0c1e1c5c2f182e1075a578cbdb88ff05c6236a450c4690c7a1c6c021804711f62bb43f188a1120a21d4983992728561c5c48e898d078250d446c490592ea1b042348579262123ee01b88fb08d21ae434e92c710c622a691f9866894f578c4a7446988d2249c3528037120619944aa89932792218c91f84a713021b0445444a7806e240c02180470fc622dc2354469a6c611ac34e86b90d6a00dc481866512aa1c6c022804713264f2425388630bc648fcaf1871d100226bc2b5846912d1233e2cf94f2919b1b042b595c6918f0edc64448b78d72619a457c69d0d4a24aa454c56b0e39225e49a8f4b11a121fe1e7949c909f4c443dcc21b258d1c8e1c08706874f49bc91f857307a2533a1c9c825315509c632b867a816f01140238904806f00dc1d38043008e1f8c13889870d8202dc43c88250726267c4ea86570c761c8c2f185e50f711c8e33c85c989b6256a1c9c271074e011c01b80430fc6261c36080b710f2209499e86ad008a26e44ea95e30b82180c32b85e30c4618a431c89c90cf6225c42740b780fa01ec03c807f016e0e9c38e865713a909c601b86ad008e010c3f1936304e20e4c391863d0b924b1438b86a5075a233448f825b0c9e599a1c9c271006e011c02187e326c6190c2e49381075a49241c99343119d172603e807b00f201fc05b83a710d6218c412923f2662172443f865731be235c12d92c890ff60cc46f45c98b920e9a138c037008e010c3f1807d00f601e403f80b7074e21fc13893310b9325f4c6f89c084e3011c01b80430fc621fc32586ad26c60e9c022887910ea4cf4412930718de246c49286c10cba09c448f95e30b82178c49386230c52172433d889784164b0a138c64b006e4d8c35193812f5e09c243fc64b006e4d8c03e807b00f201fc05b83a72e7a1d0c2f1887f10f221d49838c6f124e247c32b86a32ede4e0243fc87f18aa249cc6f891a90ff26bcc6f89788e47011402389af0b82193c46f464580963702307c6a327910bae32b863d2b8d09c66378713076e24520e2c9b90bea275201bc07d00fe00dc2d28613038a00dc1d3807b00f201f403f80b70e86254c9988ad712b5071617583a7038a00dc03d807900fa01fc05b827100fa01ec03c807f016e0e9c01b85a50e36184c3a1956916022752175c037038a1a7c1d386b900f601e403e807f133e4f24431923f016e4c444c942e9a65a0c4497782230daa200a138c6450cae17d426d956b30e107161d38be90e3600dc4ac85a500f20114023807d00fe071430984f30e76136c3919230806f225c1d3871b0e1a01e40208045008e01fc01b8be9136a256435885c10e7618e432781c509e609c44714037912e0e9c38d8079008200dc022804700fe1ae4307887f131a253435885c10e76267c327899309e61a7446c8657223a51a417082e905d621a443191ab102648fc26c86dd0dbe61c40a985792565183e1d386b9112e1c6c03c8041008a011c03f860f0d62170439d86390c9e13cc454895b11a2255434e94690cae4474434886305c2204c91f91ab0dba161cc3848a98e1a010402280471152129c4ea82718cae136c74e9169242a379c33c847904e25dc2253c6b90086011c34e944d094e21a2454c8e511be513432b889389b656e2307c89700fa01fc4a788930c1e26e41d3869d289a21a44318813247e4d1c400897925de259a44bc5e31127011c02295e3136a253c4dc944d10c648fc03d807900fa01fc05b83a726621d0c4d648018ade2da23dcc743139111a62f185f50bce2604a569568874f0e9c4ae83a713b211a44f189e70d3a01ec03c807d00fe4b1c436874f0f721ac44d280b713951ee64f189d900f201f403f89bb0c2617d44d284f30e76136c91844698d960e9c4d2801d00f6011c02187e3027a1ab40658079008a231c0e781c308d2157cb968381249e24cc4a1816f20fe3e0c19090788e4309e48a04469874e011c02187e3131226942b6801d00f604f4022972d07024e2449943a78ce20e9c234855f31a511a600d801d074e05d44b0978e874f49f41d389db0ce201ec021801d008e01fcc0b855b027a142c34686910d361ac439b9815298e1ee4338873100f601e40e782ad00fa01fc278861308d20e4c400982910d6209439088b7112622a4457945b112d1c86021804103864e1c9d881a50e4124ee7d58e5902fa4222390c0490086010401b80451f0638c483c9089210e42340c480dd029a08d472882f107ba41f2234c6710e620f741ec9481254e0f2a1d3c67100f601e4021801b008e01fc93e872104ca0e9c23494c729a61a441ee850b05b6156c64780d2874f1c8413283a70abe4bf2390c9db24fa1c8434e88a100f601e40e78041003a006c022807d00fe24ec0ba816f077232fc661891d07960c0c12d933f308e264c06986390c9e323ca00898d0c2604f42fa901303364232661c6b524fa01ec021801d008e01fc285855b0d9e51acb4d972c997f010c020937e93b7267c03d8079003a01fc0e7927d117e27840e198170ab604f44c3853f0ada) (q (ReplayFast.packedGroup 6 0xc9601b81c51206133432c890d0c920074352807900fe235c276801b01aa010c00f8021008a011c03e8225086624042f48325092e124c7f9916508d2462224bc037038a240c2668659121a192400e86a500f201fc46b84ed0036035402180451e1a3adc78d846986461c4c2e295b8864b00dc48686490d4a010c0228ff122c60c8c3898c9510d6242441280b70cf2169c47f41c5838a21c403c803700fa11a417f807f11ae13b400d80d500820c9424b8277106a3812192c64d04a601e401b807d08d20bfc333846500fe235c276801d008601146ce8fc3227e3664192832324865eac41f886b0cfa1c4c4ea41c588d2237c0e288e490e313344384835808239d415c8e9088d311a441a88718996264a41ac01d00f201fc46b84ed003600dc06a8043092e031c7b38eb706460c847a083d91e6d125e03c807f11ae13b400d803701aa011424b446980f201fc46b84ed003600dc06a8045099a07142348497818e3c32234c01b00f200dc46b80d5003a010c020804508d23adc7fb849705423f641f1831d1f99125e1ee8fe505723f0a234c01d06460c8423491c92362010473e83df117e060c87a4469803a0c8c020804508d20a841f191e888d301041ec83d7117e3a740c19128838b18fc00e870b0d4a4b14266863f0cce119403c807f11ae13b403d801b006e035400f807d10d6218c3fe88250cfa19e42f181c5092e33e420b88350bb60abc159c2251e350716266863f05720acc6e1883480f7235c00e81c5006e01ec03c807d00fe24444f389d912e2196c38586a50c7a2694269895d08ca4f244358825317619f446c82e308d2278c4738943016e095c2cc887091b3071401b8911008a011c2f185f5137616f44ae864f260a0b8c47348d7838a00dcc95891111ae250c4f3801d11a2276246bc1c5325627644f3863d003a1a9401b89110cb611a44d2895d2792136cba14469838a00dc48882e105c6239c020804508d1234631e982e915f067c0d8901691530c84866401d924e00dc47481c5126601e400d807f123a034400e84f11232134c0638571115e3d942bf891a803b071449988a9123a1ce4495807b003a01fcb6e891b0ab604f429f88d10d9a6052468c01b006e01e406881c5126622a439c892b124e01f403f89250c2217b48ff8f6b036241ba457c1c5126622a448e89310e7222bc495853f0ad2501448b48a991520714499930d003600dc03c80d1123a249c474807f09e25c9448c48a9838a1b4449948a18da24da243fc18302ee38d22f4c5e91eb23d6c2468f568b931ad4ac742b19f8239cc0c190e8838b077415889311142071401b8079008a01f42e488e505fe451445490972275172615885c913c222844ea887f0cca011402388d1126a54c44dc88790c9e20942de85e3122a19ea468c2b11209172603c803700fa234417f88a10b91234645081c5008601148a28fb3115244ec18f8381227122a602080451cc2010c7d982b107be4de486648a18562275443f8043008e0b8417188e52f6e0eb41e288a8838b0ac44ea887f0086011c0e282e111c5071615888d9056221fc46b88e5038a095c47b41c58562275445088d711ca02dc4dc863b038a010c02388fb11a220f413885a71fde0c8c19091e107aa470a468c1c510fe199415883811e9624fc1e79333063a234247dc2b113aa228446b88e5016e26e431d81c510fe19940218045008e3f1cbdb991306460f1433d893f107a0f3c99948d79142071415889d510fe1994386803700f20104023807d04da094c32081ed05fe26e48d28e791b461aac47d883f12b611e492148a1838a0ac44ea887f0cca010c022804713c21ae449c8fc7123e228447281dd12621a8419081ed2b2a26e42f195e291430ac44f097b71142235a49cc2b113aa21fc01b807900fa0bfc49c8935137124e603c803700fa0bfc35c82b113aa21fc02280470c9e50d42e085bd12621a6c2f18f4b1271071615889d510fe00dc03c8043008a011c03e81c505c20bfc1ee83e3067e24c42e489e10d721a8449a89b90c9e16f4b3385e304be24e649f83cf116e0c74bb34935856223b4482c3cf11ef3d2c49f45c98562275443f8665016e267c4dc88f70c7620f42e441c58562275443f8043008e0714471c2e311ca5edc1e483ad078a24c4454c93f114222dc4f086c10fc6261a0e2c2b110fe238c4f086b9038a22a441e41c5923e0ac44ea887f0cca19ec48281c4923f0ac44ea89158c7e256a482c6b111f5238e15888e3133d23ee02280472fee16fc31c976a91ef21fc91f990a91c70ac44ea887f0cca010c02387e30d5a261cc708879104a238c4dc863b0b93172433e48e3808a011caf197f70bc618e413848db86460c8473d48d983ba24c246bc3c5127d23460218045229e0c8c7e948b786065432450c6b9075a21fc158950d06060f24498487f806e0ac44864469878a0a82158c469006e010c02382b110fe218c91f88f3129a63844a487e3116e256243fc2b108d218f432b92c728561a9443f8879104a00dc022804711e6253c48b95e3286a178cc2d88d090ff011c02182b108d24b1c34e89590fc62414c708948856311a431e871b00f20104022804700fe13cc45084db10fe1cec8b48e9d056221aca2693c90c1e1c5c45789b504f650d447142b180f201fc23484f30082228426d871b10fe1cec74e8047242a) (ReplayFast.packedGroup 6 0x5afcb7349d98012005c03787db081d1d9eb70847b0ecd2756184834085e308e417849cb879e53724e4c6c70c061aac38049c796fa2b041968bf093833a4c13d915a937f19748e849bd82a65a624ddc23d2fb12636b5f9282885f52b49728243044210bc36a866b2fbe263429898910276056c2368837098d26e62c797f90cf126d61719794935f18f4a6a98e0935b1b1438141f983f253ba4d5c09b02e9269696f947e890300e401f84650c7e1334240485790ae4b2c3c8498f81f60bfa4a8c41d0aee3d7a491c6fd07e511fe1dc88e8878f11fc4e343a98c9e097c1e383a903fe5e6246ed44d11574c4ca27479590d64f2223fc9bf08fe22ac3ca447f92a218f401c803f0e2e21ac3a5847f09b6263a455c03d007e0eb44d28a3b04be22ac1df892326e20c2c4d592f90c9e55fa3cac79511b926961dc88aa8f2b0f04455401b80361e5241bc01b106d127600d849c933f006c65b4993803664824c6c01b283d262600d987c930f006c93249818036546a4bec01b309925e600d95ca92eb006cbc9430f80360c3a4b8c01b267525be00d927692db006cba8496980365d1a416c01b1059129600d84a492cf006ca81496380364f32430c01b10c1258600d93a892bb006c9c7483b803620ea236c01b08d9256e00d92be92b3006c960495580364a2201ac01b0069023600d808c871b006c1c64953845608dc78a494f84f209d4734494d854e098412f81748ecb1d941ba494985ba5aaa4a3d90728fd250e3388669044924fea488c4c92734edc0d8819f2055186e31f861a905705944154605809e1812417c70b105d24de31d945a819f1334067493588c2340a359c5a30d651f0e35287c292671a74a7542ab81ee0aaa093c43d024d01ee238807a81670b2c059493184525c4a458c57f116124ae368972c924f16046194925862a5fc248fc6b52879247635a959e86831ad41a043478d6a0d1a003c04b000d246e2bf8bfe83eb1ad40fa49198d6a4faa48bc25b30812456360940292230f4cc43490d8d4a5d3a484c6273049241634f8a9e92071ae4bb3490188c2548a3b0c63f2f9d102e12d933e8023006c231824d2691001623d840b0ec202d40028011008123fe35a969c91f723ec88b9133036e3c1a47dc8fb240a067c7b848fb834606847aa48f787820ef451748f5a49e5f32479d30724ae0c0cabb8619072923a60b7861691cf01cc472c071039d238e0cf81b12045237e11593e1193d23660a8814f0dc1235e02b80531379123e832848f20cd23560cf819b1da9232e02b8051224a3c0c2479120917f0c24a794897897612cc31b43458d6a0d12438d2d109765d1238fc71f108d20d600d96da90574bdc2ad47199d023a9436d8ea08ccf0fdc21e840e8bd311ecb5245bd888a00fc076814f0ea50e0e1c194fe894f5a3405e82992d7d125e364936688f30214041861088d31af432c841d0bda171c4158494864b0d64a46835c8567117ca914263888a113490641dd807600e470641c58d7a14fcad740d58cb220943fe84cd04c5033e2328659092902de36486ad197101fe320825305c609f203ecfe103063a3203dc267019e02aa03cc4db099a2f3a023c11306c5011613282d68087006c046882d049a1c02020c03f08f611149f9401b83ba006a01bc6230c5e0aa2010cef30576436200fcf2d233e0aec8bb401d80863dca00dc02100f600dc0208079003e007400d88f2803f011402385bf2ec216f200dc079003e01f401b804100f61d441128043003501e6020807b0ea2007c023807d00fe183430880b72822188cbf44043a40e0aec8c6401d808201ec3a881c50042254c2f2894e8037006c03c803711ae03547a9801f00fa00dc020807b0ea2089400d807911ae035400e8043008a3c7c7888ebd056a0c8c1908f2d1e8a0f5479d426f818e0f347a94041804201044aa41c580422552020c07b0e7200844ac8021008a011c0e280410bc617d425341c5804218f44ad40418082008400e895b129a62ec41f930718de5c8444b404191ae251c010c07b11ae007401b8045008e00844b788f512d21a94324865b038a1ce44b1896d09b64f24020886b11aa209433c85e30bea5f4c4b341c591ae00844b481c509b6258a05bc045008e01f403f80b70c9e18442de41c591ae00844b78649003a1a9401b88f500f201fc276807b0036035400f807d008223540e282e12f6e0eb41e289370606095cc3f82b9056a1d4415941c58042235c4b7801d038a20fc9838496838b008446b803711ea25a432d896f0c9219f2020c8d7006e008447a89690cb625bc324801d0d4a1c2c03c807f09da0104023807d04da094c1de82e305fe39d48d18d9908f21c62010c1c5006e240c32c801d121a133401088cb0c921c2c232807900fe235c276804518de21ac3a58825090619f413782771af220ca010c037038a240c2668659121a1924232807900fe235c276807b003a007c022807d064a159c010849710d61ff441284950cf2105c2f184690bb6089448085c5226d008603d801d00860114023807d00fe45847f68321064647048ed802107b21d4430680b70c21008603d8047003a01148b080431fda0c848e0832323b6235c909802107b21d42010c037003e0084023807d00fe08942198901230e1714904432580f654ec19244978c9255c2234c037008a011c2f185a72fb9))) (q (ReplayFast.packedGroup 6 0x393407490ea9bfb37f477980dd1c9941be837909720e543368198efea12f03a40718df8a0e7395c06e8efea0df039407680df1c0941a68478f07034a40aa832d0eb21de405c2268644a073408c0d99124a067238c8874ff1833206747954f29a92e4d2c7944c7f8bda31fa606cdcf0bea303200ac14900293fbe7799017036643b26fec0e501be37f27f6c63d0d3a514a7bdc45d07fa0b443018432880325d42004eb79f523dec0cc8eb686eb08dc1ba4fe9a18244a40c8906a9f9f16bc3284f1582923c521bac14b2aaa0dd2683d5d51a0e2cca7e1c0e11dfd3e2e21f92249f03370c772819920193df67bd819b1fc93dae834819b23f13d8613b87b09eb309dc6724f5781c2039c6fc4f45821204d279bc1a1033241ca796c1a103323dfa78fc1991c5d3c6e1c3873a9e2b05340a090248287050c0a88f7c9e23168c312869728e60d12786ce271caa3af622486449d57113cb2c4e7dae0204f2735c2b505723aaa2dec76f0b7939a6b02960b08be142a733cfaf0c8a40a22dcc64f0d5616e2730c3d906b9396622a852902b6156a728cb6d07a22c9a71dc04b01de4f5a71ac4452dfd1d9e22287669bdb024c3b3c3f70ecd37ae72c81812111379e6f38deb047208ac8bd4deb9bce45c411791949bcf08b411d823722ed378e117823b21b53776871822d21f5376e18f832322913766a8b86669bab08ccb7c4dd386224eb26e8d193238e19dc8e6484d91c2061c4264dcf88d6136c2698c109b9b1b4c29b4dc782fe060470648e19ca223826e2d009210606647714dc39b8606ac0ca81a71d85370e49e819303223b326e0c17902ee38924d8c991136206440cb8ed4932337044d889909b833b6c80081b3211512366298491091a3d826dccf6723f606ac8604db1888a00126d6c45909e5368e44883b71185367e20080349b3b03ecc804d998bda499a203c6b50b3e1b542034d978d4a4d8241ac163020220d26c6c25b1b17167432786369b13607429a48c784aa231a197c6b5065d361e325948a8a93051c28a8548906f014441b4d83a5a2161416787309afb07641004d79829a05440a98fa09aeb18c431584c09adb00a40684d558142029c16d45b58b6a5d34b5c4d4981e65a5425b97809a87075c957845d0b6a4a74a77988a93c3558cae24047a65a0c4413286d10ce20d6c1b182d705be011c0ac80f513c24f4a69dc47308ea26024d8c193136134ce043987a9a5b5d5c92c92fa9a573e3484181831c7534a677f90df056e43aa679c4db19e534960be81791f4934767d88f9903223e0268dc5590de604f268cc0f301ea0fc268bc66b09813456029805506b1119e0b7857108cd343e92c98f29a1b0154121808c99a7070cc00494f929e334a676c189030e3eb24e0cfe723aa3a4c0c489c098671f8c16884968e435744390827504f639da390c7211cd527067f391d522b627046764ae195c2394c87f81891f492b86570818518653426a9c922e9a0f2d542668b3c9a07136c2658a5c99eb29d452484cd14ad33ce2668ad299e33a247ee8183220933be025810927ad33b619189ec99cf09ec672c5a70f61338e042808b05fd2076364881c99b301e4a5a8be680f301e45e184d3177d335e84d90c10cee4322669d15304ee3a12665c4d3245d330e0d781b5202932fe2c58589245932e6314862328c1327e01f803d0072399a647c8d9147531562b8856d18912bee2b995fc95f343cc86883211f492bde0a581531ff12bd680881991dd12bce7f4832123792b9e1e98b0c95ab0f3458d416d89b605b255ec3b1116d2ac62b998f293ef45448d783211fa91ec63d88afb15622af44fb8af902de0f4464f977495632ac4431923f15cd2ac64fb8af915aa2bdc41c929d29ae515c5584ae78f62315457d4ae1aa163f5256acaf90f62323c57d430d861a080a3d8cae70f622be439c8af70d3a60a4435882528fa2bd465c8ae12dba2b54c5d85ed30f22bca65cc7b115f21ce457b869d15ea14fc62d8af30d9a54ec2b398db302a2b52550d29d06891ec6a488aa10da21d443988af515e618bc329862b0cde2b543d88abd264a506ca59831115f20eb4558947d0d4a51fc435933d104a32e457b83812e4620e4aaf929d27ba031c79e95ed1e2532e636c85ed2fae182490382b50cf51ec63a88af315ea52443d88af70c1217b455083cd240d1ec636887310c56547c1c087b104160d6c1ac86912d9e1c0a3d8c3810da21cc43378ad50ca61d4457994911542095c1e680c7058a1ec496a87d7272a2b8265bc5930fd21c5a647cc8f15cd327e2b98ae698ab31545734c8f98aa21ec3a78875260e15cc34e83110e2a0eb44fb81c3077e1644558853f18ae1ad49d68ae098ab15cca52933115420ba4579468b8bca0cb2287c6bd25aa204c34585c70a1e1b72626c69f0fce204c2d586df03ca0d941a049dd9fba0c848ab49a989b6294a4afc95f13ba136c4d44c339f4a061c70c4bff9f3a061c7084bfbaf3621e2174c66d04ca088c99682e92f06028416f4b0181125102576c63f09b662e23dcc7b931c12b5e32e887282671b5c36a8132953f09dcb31400f856a0394115959905da003c5fd49e78072039c98e49e381e65a3a23bc63f104a11dc41946218b36107431048f3876623ca46cc57d085d139e07686e10dba236427349b98cb2134c4dc49e1adba04f24edc6270c5a) (q (ReplayFast.packedGroup 6 0x35d62af884c91c3018400293ff0e724452426c84d11c2371cbfe8f8280c3001439c86690b3e13dc27c953b00c212bc32785c10aba0a22660c87f1f0d076e71b81831f1101869ff855b02b6545416e85db2a761b34c0a855f086200b4069893c800b001427d94a3000a076c0308037246d018600296730e7213dc61d8cc105ea457416e84f900c2399c393988b0ac211bc662c0d71279330600281db19ea48da159c185030e38720edc4f7187662c400284f909f61ce416e81db07c60bd41f3872b0e520acc2ae855f0b02035c660833f2a7a622a660d31f2ce609bcb678de298771bdca974c238116549a0edc00521be172400282a10ed613dcc5884f90e52437c34c81db226e5b3c1ac400587ba0012432cbf718fe18f443287168bdf05dc0bc8e22800b0f2427c80050e7213dca9798b11846156c04585ee984713e400287392a5e13dcc5880870bdf1b4439b84051ddd001627b84f909f61ca42f780890116118c22f84550aae447c1ef83c907b20f7443084050dca157cc0a96cf000917be2c085ee95e7056c8a445ef8bde13c439c82dc938b30ec4e28cc68bdf0f242f749c59b5233040bb8cc48bdf0f7c2af903d0e5213dc27c84fb0e7254bc8b8855b07b20f74043815b0dca1014002c5ef148a00148328f6a8bdf17bc6119003138a17e46ba8af298473c347e685f91c9222a41908c2294733df451c51718c9e575a7bec3311ef9459e5118a79076628da8b2ca95147e0ecc5154fcd9f9a3c326bac1950336404a447c88f1ae9458e9558204a2c30ad415c8ef0a2bb1ce44155153829e4ad28a5c02b040944ee31286330551447e74d855b08b662c288ad515314e156a872c287053218da86fc6250c660a9a86cc13d0da2558a865cfd902ee42a2839c627289533d63119852948b33d468184d3148939767d78e5d02fa4232832d63d2c1d40f622a843685130a24a1c5003838631fa7e6d0871f7305f472b4f7d82c24f6a78cc6d12a7651ac1924105820a5b42777c62326dd1cfe31d869f0e7e56ba257c4af2f69148629085da989f1ac4aa94c2da276463c1908fbe9827206c2ca45218a4254ea579caf322b9303682791e503663d02137cc2d181a17e466c8d0704de60bc62784db1825373e6e78be89d371bdcb764e6782b65bb42ad808b08b634a4017813c9a535bacb74476b8dee2e12249cd2f1e1a449c69490f5223e3bfc24990fb21be00ec0a584430b8a1daa6e2ce671b8a3f64190915291533e7c45490e48927449477f8493223d399e6e2831f063a3ee2726c1a303423d3270dc63d2b72383264ecaf9271206dc9bb8eee97ef2fdcbcf8c9c9c1b1a94a3f4dc5a2963f3419191b09a5f013c02680491e31326ea828245051e502434c4b8588c64c6a564c03b007e00e470d4405add21014832494f82ce578c6e2834b19351b9672690728bdf17bc131921f087a484a271c19b03323d32002d5e3000a383487a90d909c519163228195032240f2322d0950336400a2fccb8909a62e12257c4630c2634bc0438644801f13e427d953b2a82578c1b2853b0da25e3c91b95b70c5613a434c834b095e3934372800f0bde3df49ee85f88dcb30b41508c0d00f2341c37284d30b16136c3908ac8895f432c257400fa3f246a474d918b129e003a372cbe917121a84372885b10aa209498389b52e422bba257d073095e399c78650cf886a2f7285fd0d7219d39360758e4ca0e7393407780e71cad383e01d803d0072383a7fac19b1fcd35be87490ed036a405a654c21519521ec2666c00d054233346ca8da119ce35ba75ed53b0d62578c2e0952f0c4650ea6eecf051bba40a2322c455277d17e60a48c0d0bf241cc3228ebd0646413a6eec1b1222937162ce86b12bc6148cb764c9b82ce5504b7685210bc1098e21f82628bdf17dc2fe85ef193527168d4921f1fea42fc89380eb21ae013c6ee89c4927b371449e515b8c1201e46838c0d079a445479b8f52a07340e477f51498da20c9286dc2370456436a8a2c4310bb5450e6718d330ab544fe0d39080a26f577cc5883489e5306847604e679cce138a471ced111c641626e1c0eb1e5124f649e8dc31db606c48004f0d9e1a3ea287dcfc31e5143be8018197207d43ae0c8819b033a42da871ced10cee3b5a7e1c0ef1f85435e11c8231046e40c48a650d389f63ea2867d031203d41962d18698a063089caf98de6a03f08cc11d91429d7b40c48b38ebd22c13c367cf86771f5d399e2648e670cee4192724d0e50cee43ea611c67721ad138e25786452045001600290d921f608d48674005899212bc002806309c6308a002c4c9095e399c7068ddd1e1a1914002901e9847392486980e90009138e07484e309be397472a85a718454366119823b21ad0186a82824500c25ba2816d0d9205a0c8c82150d9863e0c848175097a12e42540d89002a12f06ac0d2903c9a1343c40c89040927324e47aa91170332418265fccbf1a1141ce3228fa700923b42819c14b029a472a7d3c03b2c9d3aae11d8eaa91a735e44694f81a01e066c85a4c0d981a31fe63f8be89ceb18ac3984de39f02370c8198eda9bbb052c0a48141203136966f18ddc8ec7369434c45ff8ee61d8cb6f45f98bfe17e42f88c9a9c1b3ea42578fa11eea38347d78fa7028a39d26e2cdc31b8a067c0cd8ec09ceb08ec0024e4d9c9a03940768e749c9b) (ReplayFast.packedGroup 6 0xbc2078c6a501e11e3e350878ea1b308ccaee4c958caa32524c4c6d31311435e62884cd18553b1e7938ec7034e3b72457d813115e3b1c0cd8ef29a1f0f446874e239c4647ea869d0d32339343e6878396a1a75ec487450c1820213c2818c6310c56130a7abc53908aa10ca030d03100c13c8e90c8f57234939be15b8e6e9e131ab43804ead9d5a3c8c1908f088bff03a42ff50bfa45e54248d65077889a180240fc81f0b5541ae3e892d704e12dee2d0859f0c6218ac5bd5069a3ee480c8ce50398c4618a416b5021a04203b407591a6a04343b407791249c93392487a4ff79eca3cac33b8f6e9fe303b406f8f649fdf46648f6867723c93bbe1228eee8de31bc439d4fe580764e0a7e6d5750cf93ee6952835c9ddf0c341044ed181ee4fa263ac4632bae1822629c4f9286512362468c7518a513565f583b11749003e00797b8800b001426a951e9ceb3cbc8d681b7234101f603e91089b834af46e08e751f313ade31e863f14a138b67168fee9bfb3b446fe4e3f830e06147124e2d9fe25e9481f41db83b605e40bb8e149c3b38747c88e3f210d38767168e3f02f23872716cfb91f51381675b903903063812187c30f2f5924a64949108985b3bbc6164e059c5a066470244d58abe13527dec64f22953ece3a899291f8d116e22d910e9eaf19dc90a4e9b82ee0614858487f90fe4cd272bce1319ae395c0bb8e9a9ddf3bbc7de831d1f6531b6a108c6c98e731cc6744ed181d63d5a68ecd1d1da2475a78cc17d02fe3a32772c7511f8d3b4668e81771ceb060c7234e45a0ee410433b906a9c4719dc9034dc39b8643ea6d4cda9201a3b940d890b29b5336a47228ed09b5306ac0d290589b070e047e349499e4a424c0d2903a89ab620426a8e231b06252427c8a45000a3fa43688da889ab388c6c182dd09f61354002884d2ac202f401497891b71388e4158d8389f213ec26a80050d8a15642c08e231cea360c6d4893c9c4713a400281cf288e03fc07c80f31e3243647118a451ed73d9c86081a520d5388e93e80051c4539e68278f41034a42a2711c4e90ea253341f58e232a82335c51c818102fa3f6273ac00507020fca6d4ce751b5134267098cd703223fa4684867720ed31060bd81771fbd14067b5908f2056069c88b44d589aa31040b0855b27fe308cb6b8501000a0f547e34a399cf23a9433b8e9c8a0313540028c411292308c78c85010da228e27e3d49122913dae7b590bb033640527b5c19527f5135662082dd09aa00142c0949101ad135662084d507b6308c00283d5127a5a6c01781150da224fc1ad4f1180ee01cc2ad494f9ed63f1a26acc4109f2308c16e8949000a16044158f111b72543c26a8e13129e29147f444d58ea254ba259c4b309a93dae7ff86771fed3d360c98f549e6f0a54bcb4db9a0d236e47768199202938d61198e349e33167c2ce87c1188d3c46002969b02b636a4b698463188d3b5e12494089b73064c0c88ed8808703d40214c41b102001462086c50d5a49ec1ea87510e02047c1268da92291310600284e90d8a31046dc927b0b3e167462392cd01ad36e63568da91b72001449594b307953106620862b2821310662086ad1b5224f2620c0050d5a1b14a238c4124f60f5c6d4875122913a6e7e386771ffd3426684909a9d2344a47fb8177218136e636280050e6219bc3388db901ae0e0468c4db9800a36e272bccd71c2605dc7fb4db9878a1b14398866f09d219c47118db89c8b069c7a64e23948a341c03c816f079a42ea709d28721e1001600295bd0b020012660d10f2046069c8434c3ba1d2069c83e445b9d22060c7f2400f9e6e388c76b4005801e001439c82dd0181003e22d96d71256003a22dc00f0d6a2a84007845b294530369cf856488b7116c61d87391846003c00283d91e22172222dc00f08b64a5c2e44aa186124a124a7c87f1cae19dc15945ef95426162007c4fb001d0ace2f782b31f2d21fe660887f02f2384a159c1831c89004e8578fdf02fa3a2a007d15d129e004c39c8c2305ba2524002953b18763a6c0b383e30ab65e3c97a923708b6188c316862b27aa082427c95370aca4f4c007915b181a0acc81c4e9b802645744a78739000a0fa4bc79142929f1ce40098c23000a0f641e58f192d625e72009c73918460b744a480050e521cac7e684f909ee157c415884d148a004c49e80d701a600ac100902102ce253c74d874320ca3dac8935021a0420fa2009c15b2d9e3a6c0095021927a02cc1ac4fcd8e5200141e583d909f2157c7e68ae29caf395c71f8e1d02f23e4271fc177030638fa72bd0871cae05f48694fcdad9e18cc3fa430da5360c3419f4f7dabbe50241ad4f0d92da4a6a777cc2d06460c7c89c4e67850e0a649504e23833a3dba6f1c04f00964082470c1d712850c3e877819d03224262030d0bf21ae44e411a9194800b1ce416e80052a5a238439c82dd09f2001427b9561017a00a46f1859f0b3a1a4c61d806122ba0c3a6f1c0050e720b7405e809f0aca0014ab084f90e5245746e3d6cf1279238639c82dd000a54b44704da982b64362470c73907be001416e9561017a00a423a8565061f5a6c49e4061ac9a159499b86270c6a027c187956d017a020c2024005800a54ec2af8739000a23844a4806127fe156c0ad95150d9a0bd4c0a8a4525a2378a030c06109f600149ff87392a2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41fc0d590f29dfb013c0248efca01b40340ca819120b14036859819b201948260ca819120b9439607d90e513193e06a288f80a407480c85a81931e9d480e0ca819f1dcd47fe902819b20e93cb67968eba959b47fc56692029e3f396c78f8e08a2cf3d4482e8199222533ce57d8c690aee314248cc5f512312b368ff83bf07822aba55dd209159a0f041dc8aba959b2bbc1da8bea89ab459c26a916707720efc5bc46af959a33cc57546038c061aba904ca792e6a27d28e3c3e9238e0fba901ca23077a27d28ffcaef14f20eec5d251f98d965cba8f2c6a506061f3a777c2911ddd476e0a391da93e727f429f89f2a3b7054c80c51d7a116069c81351d1879e4caa8e6ca41145a0ebc4ff4d03948a340a8e3c3810e75470e346972a9583627456083bb16f9470631e864113fd46f654c88f7140146c623784e8a35f0ec45eb51aba7c62e0c1dc8bbca35319cc6c64b358dde2cd28d3d44914522a441d98a3c9cdf0214c6242f785ee39ba8d2c3d11589468e2f68a3a95eb088c1ac496395ea258a16ccd7d05b1025e221921a812b025c04a88329d57054c755519f99c6548a8c7c3d107a628128c6d3e3145d462e1bf837d01192a9e1e08aa6a3130edc1de8a1a90a70f44429517b8d3a52c2429c3d316551b7e35c88530dbd45de50b988f1655435e96696c887170bdc649438987160e2284bc0892a2141a612e8034a02b54dcc6e5003821e61827fbcf030362409a7fac5a930793eee7fe8ea3030644ca7ced0c71d4605f47fe4d039a0629327a2cf451f5a396c0be908a9cdf30dc2658c5e95eb0f4457a4dfb9cde0ad415c8dfa9cdf39bc7014e6b9cd63eec15b8eb29e8b3d147ca81791c413d160c181771c852aa6190827715513ca632582550f9d3c86833819b23ed3b667fa8f7e9cef03ac0728e769d8f08e411b91cc9bbf3e7415a8fa4887b0034224843d1bbd3af61e6890c9cb31c44b9b4de780a2015c25f4d3d844200d268ecd090b2134662b88649099632da684c7e928ad0e261c4808c98eb49644e5478386061afcb04477f8606062c3bf878324de21bc9fb4af587a62c9a326c6630c9a0954ac5949f0e221a1c9dd496398060f345b64865a73e0b22021c05100850b3e16792d085ef2bd486b84d3182901a603483d507ba0f6c17b854d0aa221942be88fa90cb014468c896327d248f217bc06907ba0f5463a8d19265e4b4417b886498eb01a41ed83dd11f6149449c48658a9a1544b684827832a48122f0c6cf0e6509be31e974311e10486348835a820b06b477c406980d20f6408286930d2e0d7408280690d2618ac29287370a9e1cea034c1050d2609bc623845f09f65814413800d0b3a167c34783ad0a7604846fa8ce100d211242f0886522ee35aa2f0cd3d2a9e348a090cc4708be18ac31885250242559a249c59d0b3e4194c1e426f820a13dc34786250b3e153c63a4105820a0f7c2f0854f09f204140b2826f08c60f5ca8c8d4701e611e436995130926157c46c80a71a12617c29c4d09abc255746848d07136239d2684cf6723f606dc91745e18a9e13e4082816504de351c07984790a421b4c2928e592ac657842b2862d0bc12bd626d90d693634e5c15a82b91e4126460da81b71db11dae7f58e9702fa42ea290c5210ed6069c0d58ed88ed73bb40d890148a433d5483081a5217512be84b8ec6820b09bc2a78521020a1cec25784f713221dac2af8ebc9323157ca9d410584de13e42a881052a820fc2082c52104de118c36988d909d2041412783f08a4314842a7820d0e75148629095611a1236e2290d23d0a42264427d8fe91a3a29124c8d23d09d125f607b96aa8d670fdc21e84228a4f159423a897c8a4726c44c88af5033a3ca2082c4930136124c05081048927544ca3c817484df09bc2a893c10926153c13784c9075a14ecb5584e901ee148ca5686b30afa44d47b981a12469148e27484f709f2117c9ea95e30a46188c313832f0afa149a291c4e9295a5aac041845f27aa578c8b886230c4e502429186990a4f149cab34d098a4a23ea359d00320c9124e2a7826f0e765b74274426f8926153c6848e590a4a14ac27b855109f20eb429d8de70382351ca2380f3097e558c34c95e10622114435985df05aa5ba4af1826f10ca48c26f3c4931a12148627c953707e1124e2a78d091cb2149427d84f70a9a13e439d83d907be5b74ada9817303e1484106862327ba0c441aa95d708a209bc6f384931c9a41a40cf8ff69a13153c8c48e451e8a42fc2af8cd71a1206940d38d4701e63d527a2d17b1a8e03cc7a251898a9a13e439d86cf2dba15fc290820d0a7210cca3c97b2a30f05f466b517b833a384a8bbc3d70e0144e611a823b1bce0d2489c4f45836606d47aa47718ee21db63b687798ef23d12684ce1319ae34240cb8525217d45764c0835ca007400c432511d8d3a44726d8c0e91b61251e32b894691a7052446949b182d226c26eac14b1ba931562b98c548a9311042a449b58c8226d28adc1572c55452e31e98ba97570df45d5514382825562447c88f20613d160a08f44a24f1b44571501f846e407a7e1c0eb1f8516d60ae96fa828705240a14229849216d20f8c22903e1238611e88e0a23f18fcbf242bd8cb60af246fc04d11bd445612d9846a21f00f4c8d50fb87a263e287ac03b286d43be31f98f6808303a402042f181de) (ReplayFast.packedGroup 6 0x3a6c0bf908e9c7f01f471f8e5f03123ec27c7c17b1f3138f62698b769c3f38f47c78183210924ee70f893a98e731cc6ab4e5d8b1a618c86242b385663972160c66505813f5e4d891a122f20aec7974e9f83063a7a7e0c3bb23653e267e09191064244f271bc0fb03c1385670a818103123e2270ace1502fe38da7dac5d518b137ee6fd8ef09f3757ac40e44e588f6139273fce7f1fa133968f6915723ba1c846724f17856a3c5a7c9d17d232e0adc79f4f858dae0c927bac15302963f6a7a0c0e101de3d025cbc14b172d37fe01f8fd68287050c6ff4f1583063de25cbc1451eed2dde5bb91af172d3846708907a9deb0a3414f86369c77113471d4e33807600f47cd4dff9e2a42240a38f748aab37fc2aa922b0892483a686cd0d0baa11e270fce331c3e05e47c94e33830605dc7204e119c6638440bc8f849c67060c0bb8e3287170e2c83e4eaf9c3242a26ffc44b220135e66ff8eaf03063bd2469c8d31af243da553cfd92205135e01d803d1f690eee26b83bb154d3fee0a891da9f3f440c7cf90aa9fbb02240964fa99f52406a6e2cdc513ba161c7ee8ffaa1ef3ae487b4fab9de619dc7824eb98296053c7d54e079c0e3ae47805101888a113490b4f3b846608d479d4f0baaca3c2a2aac447089e484a2a9c5550aa60232865c04b00923b2a7ead0ff214e05dc7ea4eb983063ae2743d0ab1d0e05f47ed4fa3a1963e8c0a69102a19705440a48fdaa153432c8804fd9b03242aa7e5cf77200e05f47144fb79a8a356a7d4cf77030638a27cfc1791d0d3a1674290a902f244026edcddb1f6e0c747e54f1785723c5a7c8d0a91fb205f474248db91b609dc848438b82fe3e7a131c26301de580a17bc2f70715386670c817b030a3e4270cd08702fe3ea2620ce19188149dec4a97d49cff43e40c18e7ea4e757ac938c4fb0a693cd602780491e6945ce22592b297133ac40bb8ee08bf317e45c44b9796ee2e5a8aac7e32562125a46fc0e111bd3f767ed832122a93c968b98f249d1342b47ee817d1d1117e62fc947aa4cb141c92c4fd39fa642940be8e80a36746cc858525982ba4f6a738cfbf1ce205f4849524d82ba5b320ecc2a705420764921c7970a1546ce78c8fe09ff7631c8d9416d8ad605b4c704c439ff6302c26d8c429ff7134ca6c4ea1a4663fec750855f02fa431291ac6690d9a0352918c5ed258e4b648a55193a80e176a8bbc53f27e109be171826ea283132cc544fc58d721a744274ab597720f0455a4aa787722a9a5c0d19322820c847e248738cca21ca562d177077e0ee458644d78776135c5c043bb87760ec41df8ac4977b14ec95d48f7977a23dc1df8ab8903f18ec40f40c1817e6324060522d806610d269ec69d0d4a2e72215c6d52b0e5b0c2158d3ca3cf19642f697e08f7f1b543df4bbd977a0eec58551df972e0eec56d51d184ca4b228dbc66d05b509fe32082e304a609fa39fc5f50e7d3fb68848e8d02f242c255bd6ef097d1e8e5fb97a289af0ec41da8ab689171a7436e441b8d721b045f04259ab76624a108c59b0e1618f434e85ed0d7651fc7f6886b10d24cf441288132fae171c33c97d10dba08ac20d84d70916054c3aa88330f46095c12c8210a32b21d4983812aa2eb178cc58514d876221125bbc3bf07722dda5eec417099211bc5ee5107883a033a857d78d0cf1423693e8be8a0ab1ce4a4a4ff3992a28ea7d7c6950e050cb62fa832c88e711d4239833500693e868f590570a2647ba7cbc6c70cda035631f80d49d3317b47f645118c7a1a7432b947f2b8e21ac434933d102617b442185110db933c636386ab2b11076e0ed8cf09c9f1a74ad394d09c4356141ac4e199c3205ec0bf8fae9c333e5c0c2908c988342bc62091069c27594c6ad4c759fc244240bb90b0908b0f3c63a88449a5749648e846ed8dd21bb41f84d1f8e2221bc4784cdd9ace347c0c18cdc93bb27748da4d259a56349472981771c3133c67d08e4f02fa41fa676ce991fe6060c8924cd799e233b472d81851c4128e666b8e1302f228e280fc55712b937ee73581831bf5027ea9680bd013e15927efc2b9057645d27e4c6950e0134ee2b28d3b266d3d867b091969d17429c7ea817d1d0539ee73d8fc902fa427271ad1b723ce415485791df1d163f7c0a28e34a01b407c806914d04624652912cbe918fe5c32711ce232341461e4a79187147148861d583caa437189c31681e0a41342040d4901aa3af475c9049112a407482c84181b52001474e77b81ad210144e636895b7212d42d668a915ca113050c78a8faaa09f416c7d24d0d88ae5a8c686500d847244e2731d0a923a6069c8274e17807600e470b48db9c2e236c7314cc1a01a330282dcea903563e0a7c0cf81211244440d390249e9f167435895129dcf3b9c85a905b034a3d3a85ac1a703563b4a65fccbf216944be90d9219034e3b52894cd8d04b6580265fccbf225142d665f912e9fc71a3c34987049ec33f8c8a88f611d05416682c8ef4a01f480c8079110904f209c899500fa40642240d58f009dcf3b9c85a81b1201d486e0d5921885b3577c16c51d7a412475a90ccf51216e069482e5215855600b4b834343863e0d0a908c2b50456580a7a4d211032a3d22908d0b7033e3ba2904d20921d640440d19008a41b18f4a385129a266161c894520b835206bc80e4f07a11e3c1c0d59116a0b3)) (q (ReplayFast.packedGroup 6 0x51220f0c01302bf157c017409d8026157c39d802f98ea397c7c78fb0802700241e583dd052a004a004c02f0012440c04e928b01fb5584af5893c813b157c017800906fa0dfc0af857f0b021b44a8780fd013a0f6439582f307765a347ea8e132152076402482b9051a3e8c19e82d9125a0b540f084d7044611e41788c40813b027407ec02f02be1604a87857f0abe002420580fd07b20bcc2748eaf067a001468b94491c250cf61a8833c8c0b38f426a435199b217e46e383b11fa90cf623594491faa076455382b916aa14fc5a540fd82be00bc2c0950f08161b442bf800906fe0df42af83ef0ea21cc414d829f0c5603f419e8e57051a172c7488cd91e0e0f3472e428d89f25b6449e415f8e76057c04e41d997123bda0afc73b00120df42af802f07de0a6c146829f01fa172c0af8e5712c607641a7956112790766ab082d482bf178c0af983d03b25584be382d50b0a0d3c1a88d0d0a6d172e88b8feb02ee42ea0ecd66901fa3a442f1983d03b20cf630486b12ef107662ae86370ca6178c1b285672322173c2ec95370d360bdc36f8dce82bf13dc62994aa81fb03f427496ab095204642e9402f801200bc1f283d903b24a2c9ef815f0a0e14142e5872927b60cf42ce96371a8a437c1278ca88b971cec01745b3833606548034509a1fe41240c890a6867b0cf49ed83bb1f6d07661ec83e51ae900be0ec80090a124f7c088802f2bd60df4368893e8a1307642c080090abe3704a2392f707ae43043a886d10c223fb439841d98012157c0ec96c707ae03cc27f95eb0a4113fe7e091b30ed65cec144d1ab10a62b120ecc1d90abe00246e08e47079614142ae850727be00a4012803102be57ac1be8861133e4f6c2c286d5051228e47cf98b12ad248943d19475194621445f842898c1211e48d480d11b7107662af8dc1023b57ac27484ab127902761e583ee8027157c6e04009823a160400480132a1e0a24394872b1cf6539c07c8bf50b0215fc07c85b525ee5454a2385cb06ba452490d8691013a4ff4a03850a813b02746c54013823a1604004855f0afe157414483df0e521cac0ec83bb0a124bdc8609515288e38547438e711f223dd422580ef002618447388e8b1efa13fc573982d29ca099caae401380262b0227fce15046e385c02482b9136e236cb0141d9a88e218493282a122520762110c0131f21076615092f72a2a511c0ec82212b8a098c0189144844345241ac835d0442176c34894072dd1076615086130b6216cc0ec4289823a00242bf94470ea24ce4338872d1f8e098e0ab90fc801304742c0857f0aba0024a8783f107d21ca439583cb1dea102c2cf82632bd643da131c1190d2e308c27f40098aba157c08e858107e21ca439583e9079609b427480092bd613ec14482ad0816096c6c69129054a14142838cc11f02189464f8cd91ff64f6c0b7808901025f0406980612aba00b4219860504c6191483e4605809e012c8054289abd6313c49e4009823a15fc2c0855f07e21cac1f483cb09d21b94136855d1c3a271443f81db051208dc7078009055a266412d8d8d05da373c66c85f90f760da40b7899512761b6c30282b31a1a387a4cac87f046e308ca5582b32aba443481e8e1e801334944e285810afe345c469893b0896383c0ed82371b9e336436d82b31b8e4e2c004804b132a1d342c693b09b8f0f3468340099c1e076c11b8009271634340268e109a2f1ca42c0857f05ba13e406b8dc6989f0364c6480d6802739c433b8012958311ac5608e870db6004a4f0c1572ac62784af08988823b047439d83ea813b0274b7345d99b9a345c2c2411d8bb246bc2af83df25ee0f2c785811d01f20a6c5fa87a124363bd405e802d1e6a313c2e883589e6b10548e1850a823b0f2c8d7944710c2157c1ef85d91fa63ad478592f70ace3a8475286110c26193c358850b0822047415291150c5e0984bfa852100a6055c36a899f2db13a968c3846b0db63a94864817d1ffd3c2e97b95151a8e149407985209d6b4bdca8c4eb18642443a700cf3f209206948534ae79d6238040be8ee090a70f3c42983bf15cd1e4e84b93c087171cec6e042f39f320e2c0bd81851f0d0026179938b0f761e4c027804900123cd47858eb49f33439c7df817721253e2e2928f848fbb11342258f8a8bb357ac8d7944725ee0574b85812d278203cc7cc85071c4211bc2be815d025a00c43ee9323086a49942ec82d49f3346bc2c2815d025a00a4018970b00e257ac7cc51af8e760fc272ac03f007239528a3c2370462451a8c8c59f08de53828bec50d0b0945e60348004a26b03fcb854f9f9d4a44d40bc90c89c830a541e54deb9f3e37ac0c3817b1c813fb667a9178927f24fc1b14e479c8e3fb28bcd187158246ca8aecd651a9a05e466d510381f25b1a72ece5d16a93ef6b3982a1225203447de88668a130574af58fb8867b044401796730542142419e8d28a2030a6471b50f7a1ee452287ec13d005e0454ace50f7810e3ee2855d1292bbd39ee20582db04ce5b9270ace151cf53c966a28ca89e2f3c5c7924dfb85720ad46fd4e4b8fc63dec24b4bff97fe062472550899fce060c8895085b07a586c2d44e3b847238ea83dc233047645ba7edc5872391391e7239889211d391e0bd81871c8d3f6687e90a502f23a027ccc6d722b93a6ebac8e3e8f4360f499387a09cbf) (q (ReplayFast.packedGroup 6 0x92a16dc0b7003618ac9e7851d019502de00d836f0a9e006c05b87390b0a558444740b785b602dc1b7801b2ac2223c349862b0e62161216dc01b0dee18ac16d93cf0196153c28ecb7b15f637ca16dc01b09f60b6a27ec4fb00350b6e16d836f8abe271216dc01b2ac24c2ca9680bd005204beb4d8c6c8037006c349868f025e1cb4382412f8dbe006e08c859d0b3e006c1b782db0d4e04bc7f190d7001a100c3499643206232cc29896d70a2e30f460b859726b233a40ce8cfe825f046409782da86f7354c6ad8cc719ce35a21b7c01b02321a4c315863105b61a9caf7875700ee015c4e68517098e25dcaff964285b71a5c347851d0037157c00d412f86f64a2a013c00d007e53040a886008037046436c800d0d261a3c1c087031fc6009c8ae85d9088e296409680532bd6006c08689610636023cb6b850d0d5e151c40788090f9a1d7c09783dd06de364c6d78ccf0bd235c2097cfe3025e24d2096c3812745009e16d83811fc6579c985848702321b6434b859d0b3e168c096834109ba266c124865f04da183421d8129004e13f4a498c3f102218146b28c731aae35640a987a08c0b003401f86052cca05ec9d38d409023003401f8d5b1b4e365430293a68f43003401f960321b608dcb32412dabce4c2c31986252c3e04b4014956d25050b6e31986970d1e1a4c1c0870307ba3f8c31587a10792537c16d47a182321e66af593a285b70b6c98794fe8e5b0f949d046df8b3a167c97b94470c191abe0a981511ab119864eb8d928c8b18c42d185a102e625a2302c1511a9a05ec6dd4601828e349a2f7ce132ca634fc0bf8d0a8bb335147db8cc7030234fa2e0c07700e213ca284c1131355112695389d506b21b54c0542f39d5206246fc421b8782086ca7b422986ee27520f9c0090452168c2ce81f305e62fd4a2380f90792080c2ce859f0c12003420183c907b60f7c198d251269e1ec218cc07700ea320a0f9c229001a00fc20186930c561a5c2ce859f075a002418d85670792182418c83d507ba19843988345019635acc1e8db51b02494405d87a3089241ec0a789d928fa1c5c0f988630f3213ec91f88112c464cc4300431980120c6439d83d90a1208a42bf8330863308a4349862b0e6200241e48229075a159c2e0968d0abe0c622e0c59d0b3e1824065873b188e60f423595690f462bf435c8ad68a1308a434986971cc208a46b5983d038616a2198d6d707921a4c34b859d0bdd0bce11486932e5a0022114c00908a20cc41ef82290ea20f5c0049447292224ac368826284530cc41ef83d707b60024179855f045203cca6f92f7288e16144158bf52e1612ac2848fd31d4a101c30845b39d2e457c13b91a08453157c19883df04525b5c2904509a18a41c40d3920084530cc400483db07ae0f7c2af82f3061220ac97b80090d6a159c1a2850b29ce08a4a8c8ea11d4a3f4a0bcd0bb222e05e474b4507a3f61634900438b8d3a48c2198c50700120e2c19880090d6a1a64394873a8a0f157c1c5955f0a01135e25584e88717135c1c58f3700120ddc8d7438b8012157c2e4838a89ff18bc314900289af172400442d9829e0b621b6c55f12790bce1e4800985e6002219ecf07033e06547764009867a491c00442f380120bcc1e2833d06d90dfe03482dc86db02fc13587f486a3433433b8ddc867b0bcc0048f4b2ee50bce17986970abe002431983aa863333846b581791aa10bce17995eb0abe002419e815d2e1604b40798319074a0f7c290433d8abe002492382f32bd6157c004833d29660f64893433dabd6157c39d850085e7157c00482f3248d0c5e67a82a120e6075410242f38abe0024179831707be0f5c1ed944725ee4cb43fa80c10c5e09ac4b88bf502d6461c73786110daa1ac44f042f38abe0024426838b1b820f741ec887f03b6349442683c5265a1fd4450826b2bbe0bcc2c080d885e70bcc0cf81951bee060c75342f3a0b64e1c0d582b91c6241e413b832115350b660a2815320490a5e14b81a7033641fa14bd019032a4012146c6451876405a0f0d645198e356c0c48d0a823b477c1df83c1155503061ac95db0449027615886771d29004e28485b3227e406a004c0090026027408e855f03c244d406084fb1bd61cec2bf8581077613a47428dcf0bf23364146853f18850a363578c2904aa48340b791e483c3002417e82f50026157c08e91352bd61cec2c08cc4823b004c2af809d023a030400491351c8d047600995eb00120bf4b8582f5023a59a42af8db8823b004c04e800905fa5c2c2af8e46813b0f2c00483dd00260f54af582fb1dca002400983dd07b60bd414b84fb013a04748428870823b027400483dd002639041ed855f0a0a0a5c14785070b8215741ea95eb09f660347ec82fd05f62484837811d0c125f044aa85d8823b327c0a985551f3e41ec1b6409d8012004c1ed855f0239004e004809d2f2e004c00480ff17ea0f9c1f094471dca002417a809d0522004c07f8bf52ac2351c1ed83e707c2511c97b87a113b6581414c829106b20784baf822483c3399c2ec409d8abe004c00483db07ce3f04004801307c203fc5fa83e7288e3b94004801307b659cc17a83e10abe03fc5fa83e7288e4bdc27f887129ca034432784b70056184cac3977c80270024009855f03c202746ba85810e5613a4757828d1c264404bcb428d8c0a) (ReplayFast.packedGroup 6 0x58446b48d4f032a3722123c01b29890586123929a825b00346f28db119bd047e28692b280c335ac6df817b1aa1010e00d9620804f18cc34b8625004e0ce419b96c1054a4882013c01b0b3a167c3048d308037009c03081652782018427d804300c204b437b811f0d2e4a6c00d859d0b460924689820506920e0a096c027023e0594349868f0e024c2c0e7411f804e0f8412540618702009c36f8fe28087009c349868f00c2010c1ef870080c301849858d47004d01866bb802680870f5c013c381268a01841c08697008604b41a08647004e047c0b0901e825b047caf5812c845f0dc411d822f1b090dc66d9822d1b1d0dbe2ce859f144a289c516960d195e28a208fc38100c254f40218d130d2e0d1408f82e100361ce4065859d0b3e28945138a2d2c1a28a432e8ca6823f01841c0811e86bf08cc7d34331801a16746df8df519c2339c6c0424b80361bec37e8c472caa0034201859d0293494453f4061804e052427d86fb00861a5c94d833108be16742d18061040e581486f4061801a100c01381490dee1a3c37d80430d2e13ec94d80610b3e16843f18abf0662009c37d80431a261bdc21e845f00361b64006803f2d5625f4b0280db04960dec8a981291f4e3442198c02709f6009c0a4800d0806010c37d86970b3a168c94d87e30ab20cc4103820521be020ca96869725365a1cab08029027a31b2198c02702921bdc37d80430d2e4a6c00d8d13049328745148a232c1a136c6f2424384ea09e4664414982921a4c34793408293010c49180268087009c27d80270b3e1684021854f157e117c26483ad0c5618c40a485672acd052629d801b0b3a0524065800514ea29fc548858f0fd24e020a4c59d0292167c9988a7d14e6299c545858f0d821a8ca0a414990ea21ec983874f0b1e601a021c3810d261a3c021870107ba090a094c1490251090e12180430d2e092411e83828493003420186930b3a168c34793190809090e02186930d1e0e04380873904860e0434b834500861894013854f0c66032c2af8b7b04920f2c15287572ac21472124c24900a21912124c697068a18ac00d81df10ba4bccb0683d31101090e1c080430d261a3c38087390d2e0e043198345244218c42b280270c661894152854f2ac2009c44785848253053c6884043804e118c37b8249048604a401386930d1e157c2ac8043066104a601383810dee04a4124c59d0b3e09243e0424380360e0401386f70486167c2d0854f157e11140068d6b1bd236046918d511b6a08cc2de96a6866335ac6f981a11a09090e1c080270dee04a600d86d90d261a5c34787631a4636d49938374816f18cc31282a5001a100c2ce8330811f1a3c734402787023f8c2ce859f21ae0e0408c80270d4e043c7f185e305b6006c00684030b3a165c837855f2c860e245248129011d009e08c8027016e0e0434b8fe3126a09241a082432bd60d7a05bc3811fc6006c1b78db708ae0dc420484fd001a02dc2f78d631a7e37b46b045efacf606546ae44458496375c61f440987020dbc01381190d2e16742d184dd071b0d043cc437187020dc41b7438994e24d7453c43719fc60b842f1801b0b3a167c5388a7314ea18ec32a867b151e29e21b7c02707020fa2013c3811fc616742cf90d70d1e1a4c1c0870307ba009a094c2332c5d009e1c081191fc6296416d801b0db20034319869708120dbc013922106360dc4094808f09fa36c46b18d7b1b5e352c6cd8765153d023e00d88a3114a0e24047895886e31a5c1c086330232009c910831b1fc629641b78409016e0b6c36c800d007e537c1c6844500924c743e58371032659ea1c6c697070218cc08c802724420c6c7f18a5906de102405b82db00361b64006803f11464c743e58371114602dc2f7437186e23562013c3c9016e102408c83811fc629641b7838d0db2167c2d095eb0c023594693804b004e143428a96ef1ac11806af5967b032234d42c68d36871b04641e4800d007e0e0416d801b11464c74406859f1fc61b642d095eb0bde35941c697190a1a5bba2f7c00d007e4d522f4cd53042a36443d84597abde157cb2188a486f744ec006859d06f51526006859d19a235cc7ac8dbc89fb5a0c663444599d233ec2c68cfc848f003420186250b46091ca3944098176358c0778d56871b359469385491ac10e2605b801b0db2003401f875326421d7c6f096e119b50dbe33089d7046235c216dc6af17523592125c04f009233da05bc00d088a111c6f0401b803602dc12583e70df61a5ca23840929fd092e05b801b0b3a167c34794470f824daa05bc01b09f602da097c7530f36199a05bc0b7025e0784bac85ee825f006c16d86fb025e092c66e89c5016e1a5c1b783452a7a1ce42cf85a10036153c55f862b0c6218cc2ce80cb15f6131c76883c9253a0b5a1b7c59f0b42006c2a78abf0c5618c4312873901962bec26380511da219141e583dd2252445216dc12f049633744e280b70c564f3c065859f0b42006c2a78abf08be18c4b588afb098e014476880f70c8a0b6c1c493a285b71a4c312868f07960e3488a961f0e01092e1b7812f8b3e006c2a780b708be18acbac95072bfe00a404c812f0e1102de27e801b0a9e02dc00d862b16f6092c66e8afb31a6032a125c01b016e2deca8782db04961d5c28e87390195147657d8d6719fe066469c424b816e)))) (q (q (ReplayFast.packedGroup 6 0x1fa6bd9984a8f9708dc9a883728f8311943a592e28f6320942cb47a18dbe3702202cae1080a335a3ccc0f727a5174e1e183ee801b00342e944ff801a13fa3b2c00d1c6d1d8e006924c8eaf003492c4731801a55e2397c00d21c91cb60068b34881b00342064709801a6182381c00d2db112ce00684b2865f00341974701801a39f237dc00d1a851be60068d1a8deb00344ed46f3801a2632375c00d10e1129e00684a68dbf0034aaf46af801a225a353c00d28611a66006988a8d2f0034a9b4693801a607a347c00d11e9114600684508cc30034a79449f801a127a32fc00d25fd191e00697448c8b00349da4637801a5722319c00d2d7d18c600696ac85930034164462b801a5b32312c00d2a2512c600684b08a5f00342974605801a52ba300c00d2ac517be00695e08bd3003492745c9801a17222ecc00d0de516f600686ea8427003410945a9801a219a2d1c00d2719168600692ac8b3f003431b459d801a1a622cbc63d3155158e00695aa8a93095c9e5451d8d76479a28bd00f0e9a3e02242c69d090913f60c18e0889bf04ec29a44dd84161b5c9b444938abe423a211c3f708451216c2b893288bf195c32e8cac88b71c7499886c114cd111638e867f258d10f627a9330883f0ee41e08ac28813003445f433fa8be07fc37c833e880b06d47d44215842a2b821dac11327f214c409e438d88de5f0a1c4c3b921f619fc342985c87070f0c48f41d9909a55840ec437ba31227bc1d989ec86eb508ca5c4371b1a221aa1b7c3d107a62ca21a8cc05076a2c1a115c69d258e21a4409886b104a18f462d8933192a4c24be8804d0456137c1a8435f8d760ce21a8c15322e50d1e79697a886834b4400680f510c90ce632a9872866f0cdcba981a1033a3b4a19bd06d2255085610a8cd6801f003c71683510cee3934790433196e20f3460342b38472580a124c84d1c3a0acc1ee8248863311bcbf3409d95c2116c1ee809c85e7003480a42db885a25ba151c20b25b9092633b887e848f48240cb819d200d02de8eb80b7240643ac8044243aa760834b6e988c842b068c0db8214845f1ae4c84421585e63bda103ced91f59080e0d19202820b041410181af034606dc76d4203820a3d2484581ab1e0504161018207020a420a103c19703423b8a101cf4922250466825811883c30034a7a4161a1123a4a0a4c00d28f104b63488fae82530a64bcb4119a3222ada081c00d0dea54da065c3b323c9030e2b593c2817705a489740b7832e482a047c1531d7101860198c6680871ce46c140278c96231a00dc3d11a590036006807311ca0034013801b0632015c02a80530d2616742cf89cd1e22145c4c2897712f625fc2f38df126e9009e006805100a6157c636400d801a018489a80ba801b018405d815d2782030c03080bb016e003431886970b3a168c27d8565288e632c0658203004e0d041f28042804f023c01340cb8792437a061c06101764c2cb8540bb848e00340478061001a006c6b584fb1be637d46f785890b5102de03086970d1e003434995ef266d018603080b701fe032a05bc0c30c66167431280b7054e040c0b08ccd0a92090c34b8161068e18cc05d83a30775040e98580cb8ac60182021c01b0b3a167c623804308d637cc6fa8dbf2f420ee427a40b780c203e405b40c380c2003412383df00361a4c315872f019637cc6fa85730b5102ee2ce87b10036167c4f689fd13f2179c242406180c20034047c01b0d2618ac39b873a80c3091c0068061011e428402140b7801a027a030c01b1fea37cc6f4858b1ad5003605b800d01fe2fd4061400d80c202dc08c81030492091c09681290c8e006c27d841f088a04a4a82831b05b610f4006803f2c220bd46b48db3185e02ec117969882530b84094412d80c2091c05b810307c60ce400d800d080616742498148823301840818249048e02dc00d800d080616742d1855f023213ec16d81e12a0a1374a7689611bae08bcb08812c83c31a5c1c641298d2e0d0400d961129520dba08cc24700c2010c1f180b680c3006c0048249016e1a5c2ce85a30abe176426e834107c60182081c0b704920784170869702060f8c94d953d1a260dba081c129016e09241238697011e040c94d953d2ce60cc2081c0b7025204640818206825302dc12481e1048e010c09483e32a7904a6006840326e6078400d86970b3a167c1a382a31a2622345158a25144e08542f380bb025234846bf835f1b650a8e0f083e30085078600d86970b3a168c00481e109ba0d1a124c0b707b60922103c45f105902de05b82070546006c2af873b07ca0574349863130365b5c7dc40b7840e0a8c0ae93c1048e081c15184fb0036311c2359623067216d405b42a3840e13ec12483e9048e0924103801b0c661674312859f06ca0ce41518371066e5a34666854904861ec41ba89ff13fa27e465a942a86eb18cc31282a30b3a0034201855f1e490cde00d86330d2e0e8c2af83372c2236f4b258aba86e318cc31282a3001a100c2ce85e8866f006cb3c96570b51092e51d89f9076e2a2a103c20702320cdc00d859d0b3e182412581612dfa437a103c337003607cc00d859d0b3e18241ef804282c31a5c2ce85a302c2081a19bc24907d2092412396490497006c31986970c4a0d1c15180092c2236846de8d7f090a09d44f642498abe091c00d81f30036) (q (ReplayFast.packedGroup 6 0x1d416fc5c11bcd01d6029805111ce148c46b8025004605d414289d304ce01d44e18983120e0b7c4b5428580ee01c4276805300a2008c00e80bd09f638141a3828512bd0a7614e89730aee262a459c1b1202122b602b80532242409c89588cb26b50d1e00e805100a63c7c1a381832b9d22468958e9f1ff1223e0ce8ef89117195c7e648878ad61c6cc70888e910b2feca98465fa4da1c7219ac05700a647cc82e851523f90b7e063805700a2254203ac3351972197a02ac53f24010076461807300e20094011805100a600740ba81cf127900760398071039e00740288053127247e439d404390160b544d88518803b22cc02188bb13a622b432a805500a2007444389990ce20b5416f888505c209946d18e98803b01d44e980770086184445d884b112222b42f6863d00e601c402a805100a624ac68a801d11160f8c1ec83b31e2e5d6a425c3110da2212a021c9d300a601d4021471fa77a1c5a067d14b0e3e033a4ebc57f0a9e1ab4179c2f31039273632c98ae938b3bec0d0819d1d9d267e35c95a32a61261e88b90bb032e48124adc6b512da1672497c255076e347c1ca45c7a15e171a1c2c3c928be50d49ec83852495245e1e0826e899b196423284cd093122fe2bd8663018e22fa39ed3c910d6218c43686af8ffa48fc1cec74f2859097e24480d9122107f63ea8879299d0756338840b04b6245c357978e815f07f45dd81d510c602ba0fec1fd10da02be0578bb883fb1d3c5158be9171a11ac26d87d90ae215b45ca96dd1739075651592eb073902be515942b175a1ac4057892f00122e3432494b9161e0eb455a8b7f0e7a261c12f817302e25e644ad803503fa07542088d291b3e173c22b9170873b48fc937899f16fe05bc1ce499fa94a4cc458b82e91761066688d8f5b0332418a471c1af03524122271d0cd09c6238a4cac67303bd263611b823b0cf526260b78d0e930b417c0d28f528a0f141c88b4633a22e3d3485d407b8c6601ea4bfc0f32e1521868748f2703264252406c6d70b3919b682981912209107e29186df10c1061e84590ad030a061c7ca8e430dbe558429141d9901a420485686df03420762134d41b06ee51641e1838304d21b7c20f442d8b920022133c54f0009088e3988be8843f1b5c9648223247219b410f8267085a26244c0813b297525f66ec81229297112c0a987549017252c878880b208225f484d81a7234125f64a590f1101641042af91ad036a46824bdd5072c0a25e60148fdc896b173c25a951c92df115c7da85d52459202e0ab81cf2342202c84d80f303563cba405cbf501e6202a4b4ca230ae628ba49fc44b127d202e2af8e748f1b0a8467a907322510d9e3c6836710152586251940692b31454913494b929646b40d191a09297252c2af909a929706548d0436182120d841909036927f0c844de493582721b5c2a88534891f123c76a49238b1616248e2491f81ca037478148f58ce619b4958455d8c5a15749e748e5992214fc235437b87760dea3b2c1290ec91eae9c8870284fb192c43287ab04f90bce17986df1c9522fe24c87fd31f9229691a886a8f0f095c1e692790f0e4f2a41dc63f2f91177633682230bba496c57a824f08ae20ec0b1895501e60b52215d58700ae10aa408c69d0d72602234aca47182e307c45f8b87077e1a54565881110d6218c99e923f24de228c5e088e518422294c85933116620ba460c48e5983e291c5c383bf182e239460e80092a76306c60c85ed0d760e2c32a83391c362f7460548e5982e307c362927d302a2cc460d8c4304dd228e181825532291a5660f8a47170e0efc4518c210d2a2f045c38a47183e3af4598927d00125e3a34aca47182e307c1e2942f18361a54478981510da302c621874f0ae21f62451cc1f148e228c60b48bf948e305c60f88bf1596236c61088a390a2228a46dc3c9118f528c36f892a917f305c5238c1f117e0f0c46348bf948e305c60f88bf118f2f0442885c9184122fea2c8b31148e307c1e086370d6e22fc61088a510e522fe35a894b12f122962b98c1691473d2c5e048978ae60f441d983a711e6218c43a925c901f50a440780d8911f4cc4ab448818d92168a438c3cd07a6290a433c66f267114664338a05142e0edc4f583b31406112450c8a0d0a32463c2b995a108a2283c50586430d8251da433c8670892286450683a71409219e4318a170a321c52224c4490da2283428c8a1710ce21c439c8a15142654ecc0a863d1422282435d85ed2eee62ea438c867142e283428c8581141262f45034867889228344338a0b0a7e1ce450a4867942e11245068a0508a215fc50183b30e72285450996dd246e54ec50486531422134c2f68e1a8893284c50686d1261a282426985710a3211245058005292a1d4450a9177142111269e2857f09d248ba0c0ce97030242ea20fc37708910d4620f835086571a941d9972106060caa432c64b0e2508be1178a6f0d7a2a5a130c26120d100868b0802086f70dec8e6486190c23eb475481ad1f0521864308ebb03263e52430c1a1032e3a9a42ec69d2b51209e41390c690a7579425f866b157d20b69029117033a418211ac3bb06f5080e11a9158816f475c10180b688db11b4c8780348c9b0ebc3264811959631bc5c341bf91be06fa137c65b04dd203e052859e805f3a6c017480d848e42b2404d80f1079) (ReplayFast.packedGroup 6 0x9cc2b380eb018e133453c92cf107a03ac32c8a450c7e5efc33c8c971506178c2f689ff31622a2c20984110bb615fc2184273aa7609cc36780eb148a0ce454a8be928d6146422880af115655ca19cc50d067229e444f822b14e50ce631f83390a76182c2f686bb2f922104409848b0dba1a6c3508693061228b2305ca8b0d3a62f219cc4650cb25f5420b83391516513443587fd0ae2125219cc6bb067109ce27480eb08ca291400282732a76182c40b8a648c1715dc23492290a7e29ca139c4e917d254ec54a80eb14d615a43858465148a18fc5448cab0c16107431085e320ca1fe490e86b10fe64c1ca0395f109061c5c13989fc867318fc2f683392f1a5f223a1c743144d2056ac086970a6d1d1e3a3851881d703ac53042f3879e0b8c442416d87a254c2075c0eb14be291452b944d10da1d3c0b68567312e20520b6c0eb14be291464a8a5b02da54ec531416d81d6297c52b944d10c648fc2b9987081d7260c531865712e6226444a8a450c7e13a452b82f314aa1b04c70856b0f7205b443c922f1116197c35281c101d62094170853b143e165c78d85e31d56230a179c6ad12e6153c179498393ae29544b98a4509d2295c2b695c292e725cc27488150a1a00143628a450d5a157c4c189ad0f563fa40b1962b1ed5260e39c8973a2fa20562b38899112a29542bf8a5714c6205491f98f3266252941e88a5b0a320ba4519496d8e862a2a477c743149523ae32a9594914b178c3a1925e8ecb1d94254c4a909d114ae29586cb19a9226e5348a6514da229444e8a6f113611241078a550ce229ac1c588eb2ff6299a475ca6b0d3a0e2c9638a6710d61b3406a8694914b29b444e8a6f000a28d4452851928c6234451048a5a4fa29ba44ec84714d1226e5368a35108e29bc46885c91441211e532845b94da116c34a481987a2009a22dc5730cae226c44e8815247e116cc7994a507a214641748a34902b3f1426d863f0cae205441e858f0b2619f433c844f02a203ac11c94c0873b20f4423923f259e0e7240bca6914da134c2b8922f0e7229ac1c5944d114a299a400c35927f20d6a3cac6d50bd11ca6c3283d11cb1072e26986bf0ade2fe202bd78f00ae30040e5805724fa30120e5c5810afe524439481cb09b6159c02b867117c62f5c520853f0dc2070c60941d5881a286a0e5cbeb00af015c0e5981717b5072e02b81cb09b6605c93e8be1289a32544368a3b0e9e54ec2b387d91469072e02b981717bd015e02b908d00ae49f423584db0c9215b451f81c3322232dc5f983ad06a2193c0ea4057afe619c43ca81cb00ae28dc51e853f0b02316c35ed53b1475015e35e869d0c924f24435886d267a20943a7941717ce1604237953b00ae28ea3cac69d0ce2122423285c719b22f9c2348a3b09df1b3406a87948997132c30584ef0b1d072e0e58bce8b8f1a7429f85c68dc318fc41280d523465f220e5d44d10da1d3c29f81ca8b8f15a4a0241cb8ada33642c741c98a32072c0e48b2a83972c8c400856d1641072640b8b230b8e1a744c0831b10022c8429f86bd11de23ac2c8858f0392072c40c886910261b849a3823b265120664b685c6902f2c8c2e3869d130220045908819102e204c9839347285663d42f18973164926064008b210b8e2c8c29f8b0d0a3215b40e18d1d165525de8ca8bc49003200459545838b0610ba400cb1d1646171c593944d09b621ac4318c95247e28ec36988d9163e200459686690ae203524b9d45f153925b6a268b1c92d74654c7045c796522c9c59585c7165a2c8c2b9896b0256218c91f98e12662323c590496b8b8e2cb41c086cb165618f432b8b230ae62c7c26985a306122c34352896b14761afcae38ac50a3125ae58f8b2b0b8e2cb4591857312d62c94c88851892d72cac6788b1d0a7662f22e3c6c5302a275c39c8b27000a2c8459186c5302a2c7c26986590ea228ec20e86c30d5a2cac37f863d0bc6171a4b3c303131125960bf9104906b34ac41a495f827201d24aed08302fe3e924adc57327e925461e88ab085534a644dd82a886f30c2435a96d72dc61c0a0fdc37903f62752491cf010b0e3c0a48dcf6729ca1d349ee8fe892130ddcc2c83590dae5b5a3f8c56b268e1fc499849078da26162473ca53146227c46c38a5091af044c01a48cb9cee43b40738e5a918739244918dd09177112c227921e81ef18bc31480f70b5122b61da92688b7b0e043658f09062216f4a4a47018a9e056c380484baac21e3241ac6653205177630085ee803b00744ad421f803a087a2e0c01d0bb9098600e826088db00742364553803a34ea293c01d0a4d148e00e883489e300742a944ed803a462a252c01d1e19123e00e8d9e802300740084347803a264a19ac01d13010b7e00e8908853b00744b64285803a5aba046c01d094901de00e896680eb00744ae4035803a00d2039c01d011901c603891fd0b1a47da038c58923e9015e32a85ed0672570433c405389a632da028cf1b07860fa2012c659042100760398071039e0144029893d0abe0072011c4a90019007616f805700a601d4299807300e200940118051039e148c0ba828500e201dc2788073003a073c02b805300ea14cc45681c312ee259403a805700a2014c911848f0a2a3d7c0d88334850b212c14e407591ce014403a807300e2015c03b84f30ab612fc48d828480eb))) (q (ReplayFast.packedGroup 6 0x60fc575408bb0060f74367857f0e6e18bc311820d2a7608443f4954d08a20f2c045987722f232445d08ebd17cd022e21992b1010a022c22b809f1a520a92108c21124fa0ce4bc7821196aa1b3c108833f03fe0abc5ac8beb070b51aca2c8008867f1b3c286857f28d623e4a37953b17d22d4c1158b3284231b3c10882af16b251ac19cc42d03fd0abe93e8b58842307fc10882af17d20c2e39c9486855f07fc36c842c842354ec367946b16a60844a378be884231954367946b11fa23e41dc82112dba2cf20ffc1ff04e729ec078845104e61b04532427394ea29ec32b80f1008e28dc53c845114ca2f1440c887513ea4c1c1578a7127020eb413942af94f629e453a8657008e28dc0788819309109ce0788a7914ea18f4ad0830914e224642048be881e3011c51b80f1055e1462078ca2314f229d402384d501e238344358825267a0c2c30e827313ea096c31e927d13322fa410597d7259229ca078c30b0c3a09cc4fa8a791446011c51b8a7b306629cc35f80f0861729e402384d5146e29d431e81ff14f6195c1e88c8884e709cc0ff8a7a855f288c53c88d114e909ce0238a3714f229d432b881883ff1b4453a9815019e2922023ca7514f23d2c4fa80470a32196c17181ff17d209a45118acd2eba3a645388a73046b1ac43ca41ff83f63d2c4fa8a75008e14641718a7b07a620e42de838123f209a4aef86df14462b344fb83dd1f1107ee39c85bc808f3d2c4fa831114f229d431e8265008e29ec32b9459144631bc4359365104a4b24539868b14e255bc0238a791e9627d453a8a7b28b2288c637886b26ca099431e8657104a4b24539868b14e21afc92483ad17d2494c2888a64808f49241d68f4b13ea29d453c978f008e1efc1058a7324fa2fa434e97d72b762192097c0a50ac903ae03f88491369033e06a812f1532033c54a86b901d61194522863f117e610c28c88790726178c2f6896c825f09cc06780eb025e07ec05786a50e7a2fa20fdc273025e033c0758a4508a229ac5d98407151104be13980eb08ca29140fd812f055e0eb41858234825f07ec13980eb148a04bc20381fe825f03ac0978b6883ff119443c8875104a4c1c2cb92410bda0eb4185824a83f709cc35c80cf01d6291431f83390d6a0cfc1d68451080e07ec18488470f222ecc48c8a7d0c9e07fcbbc433f8d6a196431f92412e3e0c2443585750b3a209442386d30b2e0e14832433981d609cc34e873d14460abc1d680eb04e61ae42328659148a18fc1d9812f16d21e3c445887905c21d2c41285970bda0c2cb5a87751476193c36a911f0dc202b467a430ba49222fc28c42af84e603ac32c863f0af65c7a139c0d5019e03ac5228a9706160abc54b85e30bea2a1492f83391402325c1394339907e4c1c920833928be3d2c8c64339880e46f2185c0d5019e2a5c07584650cb2291431f97c9108220fc9839241075a0ce450091bd2232516418585192ed2031c171882f1a0233acb658cf8867318fc1d68a971e96463422895a1061208bc6268a84855f1a7432c863f258e21ac3a5882508fa24dc33c840322ea2a12139c8a50a31099e35598d8825f15ec07540cf81aa03ac2328659148a099c097853b0a9e033c1398a650aea1e445d988bf10f229cc7cb851884e715bc32f867f2809033e38584650cb218fc53d8a6f0ad2132c06794050b1e26e454684170d02206c2f186c7281620cc3fe88250e8d04be13386ad01aa03ac522812f14f609cc2b3856914de220440e8309067109ce53d86ad0cb218fc0678417055e29bc3648537067218dc139886b0c1e1c5c54283ad2232519450086df067d09ce36486ad0c7e20941398678867318fc51795eb2ae6142c3e0886a819f119432c863f092a033c3fc92cf0bc61fcc983883d0ec2120c30787170cfa100c54282790b722802157c41d151a0abc435860f2ae62a143018a2e855f1b1c35686590c7e1d2c41287610cf2100c2f1850b0dfe1c142d08f1b27bd04be13380eb08ca196452282af0aea1e445d988790ffa209424a8597082e178c0978a73117e1b1ca058518825f18fc2ba86c111161e4443c88250b2e08e423286590ffa126407084950832013c3a5848110ea4c1c32f860f0ec2150409742af908e099c35680eb08ca29142bd8659055e21ac43c8444855f1b2432c87fd104a12542cb841704e7178c40a426781aa03ac5228a9914f215bc32c82670a76153c32f86c114d9099e54c8a790d5a0e74ac1958c81ab0354133905481ab0ce445c88b5152a09cc2b380eb08ca1964522863f01aa11242bf8a6b055e1fe43fe92cf0fe64c1c40d883d0cf219f45f4858f0b261c5c241861b0a8214f413c82b2855f159c2328659092a105c20e92391511035606a857f14d50356385856708ca196431f80d51512188420e84950ff64b3c96a883d0fae0abc33e40d58ace1b3433480d510d64f24ab9869b154202ba19cc27301d6291419c84490716159c2328411151611a42bf8a6c882319c42b386cd01aa29e440d85670afe625c536438b8ace03ac2328659148a18fc34e84110b8e5134a02838b10d6150c3a587fd104a11f424a97bf08465aa43334411948a03ac34e86710ace11942bf8a6508d213bc539433984e603ac19c88dd0ace03ac32c8a450c7e031c26692cf107a24dc33c8c9714e2178c2f689f50afe62c48c98a728673) (q (ReplayFast.packedGroup 6 0x14347d0851523c6048c3b9806d2d6e382c08591e880db004482b80df1fc204240a081230eee1fbc00a91eb0a2a478c7d0850d00da152c36c8191221209048dc9827045a34348c04241848247c411cc23907c2466a120c01120ae115c6a48f470407069421c41918022415c0cd91d8802b06448f7801120ae00540ce9108802b005402781918022415c0c881650abe42c40d2962b1e8d064600890572212064421c407daac201f20e6c03b2cd64c7400487732de5023685880df011a3f820a4c01120ae41348f781b523b1051e008905701be1dc47f0406f88c201ba06fc0df028e0bbc8f4414781be004482b8147029242c20afc20323e1051e27d8011028e157c7d0414781be14148f085b51d1a11ec34a80df02ba057c28284fb278247a4c358e8d0022415c8f5814723c214340e780f31e8e07342af91ee839b03742c3849109c9057e85880df0022415c0a4c1a52e1603cc7a340df8022415c88480df022b064485840df8abe037a085c96123c1037e0089057221206748f7405d81ca0e2c746401180ba442400891ef03464762049cf192161013e02791ee811b581478c405d802247bc5fa80f3009f3d1c0db91d8802b03cc6a34011802a055c06f91b90abe052402e82412d363f840188107022a052c14591e3009e02348f4843f0022024c0788e8c802346e41168237047608cc0a89181233647c48ac801123c1024e074966a811b149466a852b0bb23c2202ec05d011a3a3406e80e91e8e135c8f4408d81e2005202ed1eb00ba3a3436f855f21623f8408580df2372054c0a4808d23c6013c220966b046e08cc0a8919b22b2478477785a512f902362af90b10216005407c80df2372054c0a481572e0a1044490966b044e08ec4aa91f080bb037c8dc91eb02a6157c0a490b1002a055c02e91e30a5a1044b8d96d70062041c7f0952923d20c3423d91e106720544b35405d81be46e48f58153088200e4027805d263a1dcc2af90b12a561b7c7f0405d8abe42c4049814901be46e400a8157046e08ec0a8919b23e2017404691e881bf037c2af8149802a1b7c7f090b11e3203c607c8bf481bf037c7a3801523b20d3c8c082bb0a320f8416a40dfa2b6005202ec76723c100562af9109002a0d9c9d590b10326135c7a34015a21203c40e6833f23c603c488480df02be46e40a7814923d6104420c84b72d164854a8796d723c247a4746801500ba36c220cc33f23c605248f58411221203c406f815f12425b5c00a4149867e478cb5e90b108aa03c488481932d3605247a3433f867e0d9eb5e8422867f03c4b6b91eb0882442402780f101be057c00a81cd864e42c40ca91d8802b3f8400a91ea82a346e4119833e802b442401d815126aa46e48848151039a0d9c00a40f1a212037c0af850d0a4a14b48f591e302a2013c22086df1fc200ec07884431d1a111420c433f867e4562222d1eb0882013c88481512756111488491eb275646e47f0815110160e7411b89e7209a1dcca9590b0888b46e47f0803b23d624048f8982704765302221c5250a5a478c88480df02be110c9d5961d1e8e5d640c990b0888747ac220910902a214349ab44398abe42c2078c52501e24eac21c84238846476221cd109209a47640cf8f4681e3057c34b86b501e1108e884819521611066aa192b281bf03b407280df23d23a34b0e8f4682bf1b7c0af44138db20c6c004441188960434a9491e8873b3d1c884819f23b101be0a3851523c247c4221803900960e748cd84130cce57a43ef87db24fe1acc09385c30b8a17cc2449181082201ba209c04b23e2478428a8147073a466c29d84430072104c93f88070a8e609c2fd874501ca0f848844413873a466c22180390d66049c2e185c50bce17ac244918129821046b4480dd1e8d0e76221803901ce08e43a9874529821e6c93f86670bce1aca1c9c4ab035247ba1c5c0df2ac23d1a1afd6a1087224c219fd1b9045a08dc11d918123361bec8f84339809e2484b4591e2848b0a4c2d8899a821b110422391e307fa4782008c10d00220f848dc410d91fe0914086810f2b0a0b2c2904011802247ac0a98365005200c40eb92af094a577c1488699067224048f443399d1a3f8423d830d0ac242c2186c5ff2a550c2e3af8830855f41440198fb484871e5c01996b884233f9c7bc81b31d6508268ea904903663cfa0c2c185041206740d08e2b2ac23b32104d1672ac23a4a0c2d113203a394c0d995611df105ee8dd81b31e6505260189694817f486404fc09f035a06a4766409f9dc606cc804409b92ba05ec0c28f8c810741640ca819f1dbd007eb6e857f04220ab436787372a76083400f80bf013e026c041932510be05d205fc01f04220ab410693dd0d9e15fc39b862f011607fc10a92f7017e1a4427c83a3048661da05fc30b0d9e15fca9d808b03fe007c10882ad041a4f7410a92f7288e184439b86230c5e600c1f382a707ca1a4c93b84f727aa0c341048acd19ca3d840db81b51e2e0d54765408b8dbe49c200fc211055a08349ee98030afe54ec18586cf09d22fa40ff83ad07be0f741ec808b0c6e05cc1e2814924e602fc35884f930ee105c19f801f17422e942fc8917155d007e3048be906720abcaef809d18fe37ec00f433f90421f9c3f6886929a232441af8c8a867318245f48c9d055e027463f81a3033e3dba157cc81190e) (ReplayFast.packedGroup 6 0x4841508cf520e63d2c261954d2f6610c421982050da6193c7a7894c82430f5c1f2812107ae0f94161944500210b0e1eb83db07ca0b0c0e781012c564c9462b86350986004408ecacd11ee04742b98cca87b70e0400443bba88a469c18bd5d9062d060688183d707ca00441f283d7248e0eec01783db19ea4ce4144818087b70f5c923837a877700bc3c6837a873b4a7c85f846a8727472c7ed91ce87174194543846a86df4fa49ee8ed1010a433a088d28b27be04441d24187abb255320bbc187083e05dc4b2407180e244443da911286cf03d492493e886c3039c15c9597300905ee0bd9044867f1b5c26f433981de039c74e43318e760042197c40905dd0c3651f83b715290bbe19f81ff067228b434e830d145e1ae41978489111222341988a210a7e15aca0a858f0b220d84998871d0c2a217433285e305dd0d8634e887710ea204c983944d09cd0cc619788d9144e28b419c830d145e2874a268863247e0cc219fc1ff067228b434e830d145e1ae4197833f11b2289c42792c718b617b443585870f610cfe0ff8339145a1a741868a2f0f72288219cc0af145207fc3568a1d067221e443d88250e9e0c34517958d0bc6136c0578573177a163a19cc1ff061a28bc19798e114422364513833192d24cc2186c331144207fc2b6830d03fe0cc45108739015e28b434e8a29258e21b43a7989709b62872186ca2910ce0c32198d6dd065f28a4186c0cf14390bbe3a1851885a329440678a90858f0f2c090428ba306467415b8f50848b1a447e4424191ee46f204dc09b1fa903fe25d80fe84770cbc64d40fb81f6129a03dc49f00f508e61d788a2829b1b542e04125829a0492113c4411175080e18a983683af0fac01783ec839b00f471a41a9a0e63ef20c8c2a119c9052636890f682470134908411587621dfa07fc0f50965030e2a786f88147155c2ac8072805f0f9c01780ff07c2073ca2381571dc900be1f383db005e03fc1f082e1029204545d591c306b203046a3970b31b2528406185210596035cb4980d10a3219ac23880a306f621c434c8d8b0322048a061c3e107b603fcb8583e70292470c6a398d9022a073c5d580c1005e52840ff855f22ca463449a80c3113506468df831d22bd04561f380ff1a8e0f840a491c331b20f6cb8594a10012511c0608359005e0eec8d584d505ea0a2408a920501ca55342b78287053208948c88b768183576492480c082ff054456a8b8282fb11cc2b2415fb16e2a5a0a8c3d107a626020a4c0ff17e9051e8df92010db6481a08ac289022904d68e18e20824f376c4fb4123945202bc51788ed144904861bd8010822b42ec0bf8fea821b1a34090410b86de0cc2072ce9703123faa06fc209042206247498e03036638aa06ec09320a642b40d391d48127238c85381b5200d02360da81b71d9501f616592d080df1b249a6406d8c62591a02ec22d03a60c744d987fe809f44cc0728ea280230044017805d221100be008802f1e8e038c06e80e123d23a348cd8765009e00beab080111d1a03a475a91e8802300548f5802f00da47a42c391ef0896004482b80df1fc204240a0804b00de143428a853f23c601f409181250636002404991b9011a3f92049c02f002a01b49d5801120ae037c7f08109028201f409191eb23d2161c8f791031e3210e2046c01501be0d94116823726fa04b438391812336216417a896e80fb00548f5801120ae01bc28a91e30a1a00bc03691e90b0e47bc22580df1fc2050401d804b0ee64c7403e91b906c208b411b823b22b246048cd91f103ae17547da84b5048a0ffc163859e80fb004482b804b01be3f8401d8141002a47ac03691e908961dcc98e806f0a2a478c286802f0b0e47bc12093aa80df004482b80df1fc21db4008905701be3f840a08109002a47ac017806d23d2112c2c391ef0246049418d80090db2042c2a3406d80de01b43c9839c80df01b4008801523d6415c03e91e30a2a122406f8fe1011a24a408097ff02120504025809300de478409387eb24fe1dbc4038123024a104c2a340938076530436c81cc80fb01b4008807c811b01b400a91eb002211048f1807d89465ffa036c01523d600bc03691ef0b0e47a42c491090022415c03e8393029242c203ec01120ae5cc40d490b080df1164046406d802a47ac036843b089654cc8f4406d805e005403691e300de47a49d5855f01e600548f5801120ae145406f8fe1028200ec85895611d1a01f4049845d23e233bc11c8150812701f406f8fe10022415c04681090282012c0be966a811b089c0a8816300e501be00a91eb0022415c255950f2a663a3422c806e80db00bc00a801120ae01b488493ab209a0452036c02f00da12dc079970513c660b4b4b8e8d29ca42c4051808d08a654ca046c01120ae037c7f081090282012c8f4807d11ea167c16885af0b6e057cb35407d8022415c06f8fe10282478423d830c80db00540468093275500be00a91eb01be004482b806d005e3e8428a91e3021a01f4049c0df1fc25c144f18092811b4134229808c821b00bc00a80111f423d1c1019056805f01b4017801523d6004482b80df1fc205042a2810b8ef2201a017c01523d6004482b80df1fc204240a0844b088e113c08691e923c247c40178523026a1dec3b796b926fa450a036c147002a47ac008905701be3f8408481410096))))) (q (q (q (ReplayFast.packedGroup 6 0x362c34c96b5024e23b41c09164865b0dec8d393e505de0fa43c682a7054233d41b2838106a60d3c1ed864f31de45941c586a11205098e314862f0c6a096c07b8647097a0fa429783530e0505260a491d48477471c08280f51819052685681952209021ea8f86d12a76098cadb923728de10ec082820302925b5ca5b83270112021c09f9139193a10dc308832d11c23df46978da51142043413689ab06d208ec0ee86e500ca580c9c5802101390526a9d86d1020a080ca8f8149087e0c4473092f4887f041491b862f0c46547c4d5836907960f741ec82a511c20d620a4d3df029110ee3a693dd016d0da608289ab04290cb6a9d946f0da243f4044913902b618448914263a88e0f941318324860b195c1968369169e2c6436098e1003621dc0e48813060a1cc4a338b6e86d30cb432b863d12d62c442b983890d4a0efcb8f81c90e6209ea196cb5912ee2d22182c311060a19845b7430584d215e4c38887910ee4d9499e88251e962a943208657131a204c360890f12161c3458c86a106d20cb45af823516ca17b4beb93090a1e62ac36e8305299110e6338866916c510c600482ee84f71c4c431923f178a21ac41294a526622d348e88c7084f3495cbab4275886209e473982751cc909e613d8279227910c68a8919704ee3a0a210c6012f111056004979c80af015c5e1440190f221ec412874f3156163c2f197ec87ef31546794397850e1c242b2433582b60a4a18ecba70af22e6217fc09b31fe2b82061c3810d96525478480c31f650b3636586b508a21eacabd42c98012649215dc2530f5211dc13f42ab866a198214cc30307a20e5a145c6bb05150a5e1bb81d685271b2c38142918cae202433c428b8bda23aa143c6250ac90a0e1bb83090daa5f12126c0d5149d07c6200803483df03ccb988c0c833b06740e9d1ff226507460c1819f033612e4717419d836a04a60d1902a81f7067478a407388c2040403940e9886216342c58f6880af015c0e440e38772269423f40bf9e2e3e4a05ec2ab051502ee05d80bf11663ba204cc67103bd020e82c8083213e064c799406d852e427cbd390f280cf067c0ca8edc80cb434c03281b703463bca032cf2b033e43b2031d6d72945013e01d81412c05005e02780172ac2038a00bc0bd00ce018c870804f002e036c03286230c5e01b478180e121da08fc14882952ebe44b4112958709d1019e03190e1009e019c78180e121da08fc04c898e80cf537c027406380c63c0c03382bb2225019e05e80631e060384876804f01b6019c1488c2680cf02f40318f0301c243b402780172262036c86a89310f3a4a04033911b0b4e5694b48826d06360bfc6ce8baf2711019e86a89310f4a1f843ce928100c63c0c07090ed009e04a406d804f09d6122422c90d500c63c0c07090ed002e019c074912d2242273c21083f50b761052074c6f30e5e09b4a7785a503e102f60318f0301c243b402780fb0ce613a2032c0631e06038487680fb009d018eab0804f809e074472d80e9224a56f4274404f9cb603a4892804f2b7e13a2027c0171cb6247c0749125016202f403186d9009d018e36385de809f019446582f51cb6247c0749125017a43841368063009e0f7488281d321aa0a0c14986310cea19120e9c1d307c643e418e90d8817b396c48f80e9224a02c4465801701b607bc0e886d9017907be165823f0bb65a4a0e8c73b009d02f646580db1cb6247c1658065047e03a489280b104da005c03180bd07c60f7487c910509d2128425686992fc64354112831d03a2436205ed6ab0e45019672d891f00ca03a49d2912480cb019472d80e9224a467c46540659cb603a4892891f1196005c898806701b60b2c16490e1016244842748dad0912446c32896b307ee16943c54017802e019448f84871cb5026616680fa80cb0194465809901b602f2032c901002f018c892902101c603a472d8017055a0b2c870806505220a5486a9105087243e418e835e80cb038c89280e929be396a00bd021049a036c17f9021087644940748e5b01c6591c8108287053212c48908295220a0a4486a826d0912018c03290f9063a0dac03380650f8a1f1c93f928103de187c0e8801721c210842e18c5888770f8c89940e39fe244940718f02887340841f1843920420f8c917443981da44ca0b3c1670dfa5bb2218cf650b123d8a211c3df218d107e2f185ed11dd1066af28b57124d104e85c90b30cee4252208cd0303fd0ffe1c081d687db453c8b586db22dd0fae1f582b917010fae79c8ebb06423c3a03dc67300f50f9e017880a87c315ac29f8be485573f7c78e82b51e55058e82680a1055614ca088c3e506fa058c017836502220f5c1bb8f4b00220bbc35091a725ee13b414281010f1a054471185e31205044608883d700210446017880b06fa0eb41bb82ef06f60f8462b9247022249246be95cd0a323afc15c83231e250f86008837d06ee3d2c62b81111afa3fac191915e87b7146462b8870867b0cf4319408582c6021208ec0e1046e04721ddce25064239b2161c67300f611b20c0c313309d0486c5f8c14823b0ae4b01409f813e06d40db81af1d81039691b8943114102160c0986b070200241be83e52a3e0214b15818131960f5c01793c1097e0394008811d077503963c68f4b06620a24072408586fa58ac0c083d7005e073c042810107b6) (ReplayFast.packedGroup 6 0xb8c320826d0cb64ee454c869d10ca21ac412867d14a604ae26d8272821723cc43a83b3299e4b7c92e40c59e9604aa029c1ed02563d2c06288db0da202bc5f48009038656dc0298c0518c20ec42334053838618f41df982f17aa15c402940c583da04ac085873b0189042e7a5863d0c7632f46028ca502de56840578abd0d7e089c65840c5825607b47a5810b041e004406283bf077202bc60395a117e61a8c22881d3083615e4a3b40c5825607b47a5810b041e004417382e505c232f4602816f076202bcad08377123a0fcc0e080c519622fdc3048ba321920adcae68f72818b079465282570e1a277c32d86d5044e60440de887910ea21ec63093650f66166492b87890cd64cacc778685060e082c2d585ad058a178c2fb83f9018a52b40e98579026206ea113c6890d8220d411381d2841f3d2c32d83ad079202bc1078cbd180a22dc00d816f0d7e074c9308cb1044f159c2bd842f18c1083e3e1982f10c6301c91f8ab117d107b60958f4b16de18f40e481ed088a2dc20f6cb6f11b61b4405787c317d2002443695b70e9e63c45a1412b80fe04ac58489fd17d22a8c32d83d30386086c26d8ad082572fa403f89fd160e04ac3688637015e0024a2b95b710da2b640f4c74f31e104ae03f89fd160e18f45519385158503ae1ef83e680ff03ac03f81e9197a0f0409582e304da2fa439d8331101607cc137802f19c634cc2648cbf00d2156a0f4c0eb04da07a41a8812b05c601fc5f4873b0662202c0f9802f12b507a6075812b00fe09a41e98be90ae60b22075c12b00fe2a5c07581d30af22a546c39763015e09a451f40eb952a0f4c22880af077a1c34129865b05c6190463786a52eba21aca06827d0f521ecc41286870d7e07a413f82c1136a19f415d80ea8257146403f81ed039204ac431923f16e22dbc1e08269060a2fa45b7857303864cc40298b6311b22d0a0f6c07f16e2195c40c8b6e825704ac5b7407f80fe17240f680090a3107b603f8b6f0b9202bc1de8e0d10d61b44adb8b4326ca48dc21c868b16ba166c32986b10bd22ce4c3a81c880ff1b4413682e300fe07b431b8351061907b605783af077a089a03fc20f080e02bc03f81e903da54ec00482e317d209ec4da883f24ae4c1c637986f044d09ee05785c304a6196c17186410bc65eec1058a951c1a21ac3d487b3104a09fc15f867d315a03aeb8a830b20ed01fe1078407015e0b8c075807f0bc61e9c3d497bb0f5a21ac105882318de0f34113420f8b92083c32d82e317d2190405782271c1a21ac41289cd315a1b44c0a8c10844f301454a80092a3e5e74ade92f507be0f749ee8064841f196c171870f0b9202bc4688cb10b360f34ac587d5057630e20e9ca6b17d231ec0e18227169a083c622857103a62f841dc805388d618f402941d3844e2d341078c450ae209ec21f88750886074a113cc7b044e218c937847f17c221b43a7923f321631f436886370da2002423595b731e23112113c3a9044e2f821d4cc7b0752515c05743a9875231ea1c2c6d131d5086e2b981e6841f083c2b3978f18fa15cc5f4420f841e086c63e827b8da20e1210dcc7b041e1c6c13d843f04362b9213dcc7b284e1a540578d3d0c920efc235865704f5083e5f08449041e31f2224cc7b10a22fa2222c6570711110ea2c8c7b015e0efc53541d3a60e074c63d443f98fa4cc4a52843f18e10ea6a1594f918d60ea4572443f85d22d32113cc7b0772074ea5c8694812f1f7404b82272455019e430806720fa218403381ab1de504a6830812903a510ee0f9923307be44aa21bd3c918de27c2154c2a927ba0eaa023c1f3008d104e2ce95f1281216fa1edc5e507b5057e204815e87b72bb496c860e82bf057c228822e82bf2a4c20985190b4a057c54b83c906362a6432186a311922314141891d06122a340f28c4d0caa0f6a209c5a502be2a5c1e4831b1532190c35188c9118a196c48e830903ca31341edc73f120a207c420815308962ff2196cbc702770f6c5e58a3108122dd41df8bc3065a2f342b98bcb16ea1a9432b863d0e262334ae3894710d61a5435f8151104a04ea1edcbc917961a741968bcd0d722f0c2b9884e865b2f0cc95832d17920f6c34a853f0b92104c0048a30865b1ce41968bc687b72f1c21b83db179110de5e58bc70d3a4b1c434881310d64cf42bf86cf302e072432d8d990d79104e34a8bbf178615a45e38cd909d2001491443db8e720cb65e186c5261a2efc26984e924fa07240638f6712364f74c11413b843e28ea018d5610f4100a60188029027642d2167c1b3111d0aa6132942884c738bc0d88e08824315c42b9812084bb36a4257867704ba098c77581a721c5098e0d881ab202509762578da90cee26142094199938a06620f1c2470cda42b204bc44d089e025a0a4c987104e068c0d7908e814b02dc36f8149294602920a4c14903c6068c0d7908083c743fc0cb90a682fb04ec2b281e302f904be09780d8814b0414ab080a50da248dc97a95b7059e33d41bd40a5a48e029211dd30106f60bd43c640a586f60414ab080b704760294314862f04b609742d4864701020fa4150834d2bf61ac413140a5a7ca0dec0829561016e1b7c426823b234e0cb407a82f505f603441ed80a5086e188c33584ad055210ec0eb810d0e7609cc365807109e2108221dc3e3130d10de170837b05de)) (q (ReplayFast.packedGroup 6 0xd2c29095d3030e3afc1098d29064610448b4424da95a010cc1c89bb05420b1a125c3d707ca0594a4783772492440c3c682c682cf374c62b411187ca093c23186fd02ce550430987510d620f5c0088377010a0bbc0f093e30222459211fc27515b5089e1db8f28819b0be40668994841f50440af419d8da21cdca08849b0011057e21692368257209410f407d833a20b2002c0051135017603e80f5059608fc2179692804f0014228889a800b00140138a99025603540ff8a93041e017417788d10a3211bc8d48a53150a0f6cc198a8c80bb009c095800502be0172107c027000a2a4c051c0cf14a5009e36080d50146009c180830905de1a941d981c587a25d22013c661004d028e013812b01aa0714113866105a20f44548865725f621e40ff8691104a0bbc05192bb0bc6563452840a387020f442bc8a910cae4bec43c87b30416083c43d874f06061b0412583e9075a543428c821931320334051424b8a7607fc0e0859509b62942113c0d5038a04ac0138381000a1434113851905ea096c16b82d529fe0d643398bd10b0a149a113c3d105de1b0445b83ad05de0e0428694ff06b2043418983352dae4aec9218126841f0b8417a92d30a3107162048026832b03541778845234e01548b2402783fe1b0406a81950a320f3c33287af10ea4c1c43c93650256009c2358a952e420bbcad0891d080e2a040f2838b0eb1009e2b586c101aa065428c83cf0cca1ebc43b88130256009c1778897108a015454840278a7e1b04ad080271522122c203838a804f07145418407004d06560958195306604c20cac1950256001406a81ff05ea15ac08582ef0e7629da0cac3d101a904c6548800180022a52095c0050a1a07fc1078195045e1cec163812b15324ee454b8a930a7e04c472785190506497a095c195041e07fc06a812b076e092c34e89af08d504ae00281950e760b1c1078a9515220004141812a832b07fc002819515322a4410780d531c221d492b9865065d065611380d5041e00141db864b04962a4c126826f03fe15b45498195135232da126c0d5049a24ba137cf29049b0c04330424b876e219443183a703fd089e11380d5041e092c0028a99152222f436c81ff31c223045418281065d092e34280d5041e09540ff8005044e2a6454898e110ea495c125839b08120dea125c1ff000a089c54c8a9131c221d492b91c101aa1c3c340820f04aa195c43c883304966194177424bb1c221dc3a48879104a1d2c32b856b118222f42d2867f0d061b6418d83870496146c28f875b0d5214ec2a0853d07f61f94678840f15162944ac690ef0be21d4a125c38731c221e499e86830d36092c29d851519e22a2cac188428497638443d874f10ee1d242b589150b21083e0ff800513fe27ec500863d31c215ac4f884db1f8a26bc4fe840106f506fe34f85e70fe10016286824b000a41540ff81bf041e092c06a86d1302a172417783b30d4a38344348813019e093420f9346841f092c06a851911a2083a125ca91049614640ff927d08d61b44c0a825394ba171c526424b83fe092cc958a5c8497035412580c709120f34156850d1eaa1d349ee94e50a01092e39c846b03ab237452641cb89120ab4c1a874d27ba53947c0413b8d4a10da06ac1ff0396290cc958a3d0396290c06a813a839728f40e581d5147d072e09d8a410396136c7f941d58cae290431e87751462092c44d854f0d924ae40ea85e30d4a07b2125ca410f72089e352832e841f172417741ed91264f2202ed5a11509015602e8055076628ec0f693e31462072e06781cb11b222720f6c6a1065a033c2c181ff11364f2429f84db0ada4ef20e5c3e103fd015602e8a8b00aa05b646c82d080ab290418d837b00ba2a2c36c83ad02da60cc28c8a9930d221e41e782570daa29b41688eb70cd60af417081ff0e76471c415805482db1b340b6405d8b86017400093e3037f1b440b6d81505a10176350863d00ba5f4442a9307258901761d9805d0eea0c6c1bd83ad06ca0c7c368816d05c20fa43ab81bf041624ca0dfc99906b214640ab962b1cd505b62f68655223901761d9863d06360dec35093e302da06fc9f6828b056a0b8428c825b00b906fe1d686d906ca06f639d81d682db1a8419d405d8bda4fb4be893150416216c16b933d104a19cc28e8a3280032a2c2f686b900ba0004520816d0a3206f4530984310ae15ec43c8a6d262a4cf41b284dd2fad05b6c338879104a05b20dec001148211bc38d86730d4e18e40dd887930e215cc13941bba67a2094beb930904160b84022416d936a3d2c4ff405d8d420bbc134805d07a2290202ec6b90fa221d492b8a8b0bda2e8c105869f15061a8417786852b4209a44ff8a4104aa0e541d689092945000675b81ff118222f42f681cb0fe21ae41e8857312a241ac3fb89030522267c5d1887510f608dc22080ef0b1a054c92b8789137a0004c3281be804f1ae431e869d004e01740b683d1301105b61c886d9075a0ecc12582ef2b420c241c58c4d14f9009e013805d90ee05b2013c5ed0c7a195c35c869d0fce4b5440997d72f9663b424597d1045a11040a9836503760f44408802705220eb41d9805d01de0bbc3ac89bd0612220c9ec88a6837717b431e86b907a241aa095c51905c6190432d812b05e619f4520883f260e31bc2038a1a825709b409588e68263) (q (ReplayFast.packedGroup 6 0x32ec495978f24fa018c0f98a90829f31dc1418cad0d8609a4600837706121c6c2bc83d108be1c9443a9257029a018c0eb97390e75053654883c918622c0a00dc01b1521051e0048a90825f070c5484037806e04bc7a1819f23a900de87f8ef7036e4412015c037014a5b7401586cf2a764bd428497b31ead00de052802b0d9e14d408992f5135500ae36787372dba54ec67a8037028e00b401582fb0d9e0534bea92b10866115c69486b50c0a0ccc93b41478d9e1cdc67a82fb006e18bc0528147029e14d408981752bb2458a0a7c6cf0e6e33d40a6c5510a9a01d20a3d53b014a1b3c2f087370ce233d41f182fb006e18b40fb814715e60bec17e8075093a4e4c46b8538828f1b3c05285352faa044c01a842512bd04ee3378418826b0f640c397908263044c09a412f8346615207fc1f50b3903d6879801921a22be411990f48167075c01883f080df153c1eb92f7288e265c037405f80be1b7c4bf81e280bf1b7c4bf80b712fe0eb402f80a1021e05d41f482692515017e050810f075a0d9c0ba405b8da2108202cc05900b6017c13b8eb0812b4f74097404d8e0e0e72018c031078a0f0c026824f02660f7401785bd03e62a5c1778a99140204ec325886b049a03d407f86230c521fd405c968f152648e40dd8a8c806301341278133006207cc5218133006207cc0138031026607cc1e5804d049e0bd41e48a931532146446882ee806300bc026824f02660f74018809515262a64013863d07960bbc17a982f0a31025601783dd0266093c026803102de0eb424981c31932324c31e871710c649bc4748b5b05ea09ba018ca430abe1404018833c809b04cc1ee802f009a025406a80b307960bd414a81510abe05e2059c0b307ba0b32059c095009a04cc0f980d4812b0f141e1824f0266159c17083ad012a07cc02382ef01660f4c28c80b50cae470407682e9026103b6352971f2b8e1afc1748a88816b11ac54889fb0d721a84174864b3142571a059c0b308d62a444fd9845298502ce558865710f221d44129307315a04ec528409587ba16f2026c133012a1b640f986b907a20e44127856707ba0f5401782e1075a46fc88b81fd2986209443a9257029a02d432b8195009a055419e920102d21b6c1cc861904e101368df814f05c202cc07f91850c720134116867d0cf64c24076844d0bc6085c0a3875d00d21d142c28e8f078d02d61d6856707ba00bc1e894c310ea4c1c05a86851522495438981690c720cf407fc0ff068105361e881fd0f66095c9308193058102d6a61887524ae1ae41d696f1072a1874b8f8a90812b04cc13d814d07ba0f441ea91bf005e445c0a7827b0266025405a81c315220644181830721b2457c14789fe8323159c1d683d103fa209417089510cae343c43a816924ae140419e839501ea186433e867b0992178c28382452d3653fc1658d6c816b025413d83d10266159c6488aef31e60f2443a81ff04f22e9204ac02f07aa04cc2b383ad07a207f41ee8dcb222e46fc13d824f05c2095405a8095059a2e9204ac1c3038e025205ac25507a207f43d498650e524e74388865710fa064204ac8250f521c341d696810f8e1d7c54886570c8262b4bbd8095016906460c889c9194109ee0998567075a0f4492a816f02160e4401382ee832b0bd41e481950a3109ce235869d0d721974a2e95c684df0b341e5424f87ba52441ee933902660f7401786230dd609362af833c82ab24e4b5e833c829b07cc54a4133826601741ee802f00fa52dc0a4413387ba00bc099815b00f904ce0a6808107ba0f54017814900fa23ec0aa80a101721df4165810d08de142c3478b01026612f20a6c08107ba00bc0a493d311f501761ee83d5029a1b5c01788fb01420174086868e829b00bc2b2923d08ea4cbc0824029ab622d1a00ac01500160f7ca238165039e03cc12693c10a9e01a429d81c108d6093c0148529097e12346258c5f18ba15cc35c869d283900a61278015005e002c1ef944702ca073c079824d0a9e03ac03480f927820d64137892d01f21b5c57192a7029a08740148539079611e416192b1226e4452137c3590a1a3e1436985390baa576c7dc896323f6418474b8feb240e050408480391c75093e00583df02ca073c07985250abe1482126d4130bc21d447c541cd87a233620c8d569137e32ea005c00b03220012088c2f7158e3e42005c82b0222002c2c280ab8e72030a005c1110abe20ac33083150626102423781910d5a0cd40b281cf01f203cc06d9447278213ec27b800b0982123c31780aa80170c541898015005e002c56486cb0d5a1b641ac83251f6a44dc215936b2e3a0f7c1bd8e152122432c7388f91172e073422693a680172b2436582ad313224b41ac83cb1efa0decbf48e152122432c7388f91172e002c17881cc832306444154111905604440c8c6ad066a47e2088c82b28de05940e780f327820444bd9885307ee0642125cf7f0312414a0a2c14502823f420c8c11102ca073c0798dab105603e4a2384f703220f7c109d2051ee206c483a4191805e005420486cb0d5a075c1ac86f7226e104c150837b03210446088882b0dd21ab42a94111905605940e780f909f61594922855d07ee3e72021d76313f500566af83811056092c1eb811107ca0594a47837d0dae0ddc04292f709da0a1407982ef0a32093400a8043069e) (ReplayFast.packedGroup 6 0x1cc161956916da258c58a8d97166d022e228810b234e018c1c086610d5a153c95d808b07963b5c069881d1f3646d44ee915706aa2bdc1af917e81a711441e586ad0a9e4aec3308381234e15f4069855f09d203c4a738f910222073474540f1909a5e5c1f440d388a21b5c069408b80c61ab42a792bb0cc20e04228810b0dae01d42be808b01a757ac95287570a6e022404080d306b224f4bd990508117042c045802f00620bd472882fe81a757ac0698c4f005a2bd4219408b8216018c03a857d04da1ab42a792bb290e0e0436c84510dae1f8c2af84e91ef6090c29b808b2ac203c403380831f86234c3e5408b85420f7c469887f03b61b9426740758cc20c54356854f2576114449a87e9103a125c7cd852704c2142422b87e300ea131412182a480c7114408591a70dae11ac39d806300120cc416381c3126a04cc1369133039e4f04405808b010a005407983931ffa10ec90289211ee22bdc01d85430239042e228856324a607847a5873b00c60024a228011038624d40999133039e4f0427c80851cde0e7202dc2ad12c6006c02d8863247e49bca4d847f1805016e00d98f527922b3a021c04318ca07fc02d8ba10036042c36880ab02be605432986710cd2312c5aa8c870aee107461280c7324e11941b8410b8036016c5d083bf0d4a324c2bc86c100c619841808311038a2f9a031cc9300362e841df86a508d64834c28917b16aa0f44031405b803609a42e48be703fe324c0b783d10af25dd2021c01b008609a420384090b921034002846b0d6e016c0858c7910a22f7a085c1c300361a742b6853f283a30da02dcb6100365134436874f0c921a7402d8c790ada505a021c01b00861b44c0a80ab08d6042c08a812f1736171c5c94115815604bc5c5410b808602ac23586d1302a006c1298a688087042c534814d0236042c00d856d022a3d2c54980430a31053608582ee8237042c534810b003615b408a8f4b06220ba49248a930cc22d841d68272822b0014085c01b022a2e6c5db856d10a21b045be8f4b02162acca2288731629045600d86a5022a31e42b9889728ae2f7c43488630622204c91f86612662642c235956916961ae4bb64115803615b408a811b062219842358d09282d046e2b6801b12c6515c431923f24de5d5ca5e8c02822b042c2b681c30036515c435886310da4d9491f926f0e9e16443ec94170a7611ac36583810cc21ab495c8181062a178c239814d0b0a0454601888719e260cc4e341158ce60c0400d83bf0386225c0b781150472645408d8b0504a2255c8d4983305ea0b5c22e82190c190536264856502ea028418c82f7112e3362085c56d03860c44924866103e611ac39d91330a7e0054085412f83860024043d78f010d042e0b5923281af0f44085406397ce324c1748c8700b7006c96292e910c60f4491f843c808b1cec0aa88fa80373244022801b0ae615c465d96dd18b9011600d845100b615f462e804516d6324400d8a9100c6158c0044045803611445da805b0afa31740228cbb1522035c7a598331802469c3c18cac81af016c00d8451152200240228cbb0afa317433185631606035c5da406398022a448d38cd280b7016c62e80451976018c5b5812f180249a40b9825e825f006c2288bb500b631740318b6b018e32440a6856502d204bc3c3414d8c4e18b48d8880f22823d92031c01b08a22ed40228cbb00b63174031932d180230d41e8864d1606051e2b286d7306605f46c440d78e523002031c0631606016c62e8a911922070c0c78c3480c73d2c0228cbb18020f440b4801b08a22ed4c198cad137e21d492b806280b7011465d801b247a10bc0b48cad00b630041e889bf10ea495c2288bb500c7469c14c405b80b62dac00d8061a49248f40b8817308de1a9c339805d2072087401a846d0852635202dc01b247a05a40228cbb085e32b435f94a710ea495c02d8c0110ee204c43c933d08be1b5c0f083110d362204929846b0f46499a02dc04519760f4c00d854908a22ed2022c01b19221b3c2bf946b16d6547c91b866f041a31749ee80c71ea20f3460092f515220f7cc61401b99222a4400d8b6b00b632ec63b856b0d820184600914d176a272c43a9257008a053411484071375018602d8cbb18ee15ac00d8b6b062209a41e986610591016e3688a91081a32440e180ab00362ed40048086808b011465d89070156016c0a3951e80b7011465d89070da2006c5b5981500b60d8c1ad88030e9a0f641f183a5234e02fa02dc31118021a446488c770da2605462e85690156239400d8b6b03960f3400582dd00b6035c49e855f22cd011663b857918ee1b0438d801b16d62a440228bb5229a0f4c60088390591011654880450b86006c5b5866518ee1b0413494a7180221e493a936516062474ad0910b03ca32843d1846b313e30d2022ccad0daa616465686d5008a300400d8b6b18ee1b045da914d1521011600d8b6b07a60c44401835b06c6491c1eb83d92dae172c548401b98ee018c5da814f197615e4360804518020f4400d8cad30662c0ca0c986480372ed432e801a808b31dc0a78cbb00c60ba47a5932d02e205cc3988179008a086410e8061006901169248031265a09940b981712492011416a978b0ce660b4040813d06b20f640b5807c82f33284656846b037e32420a7c0632f1e49f40a34063829e)))) (q (q (ReplayFast.packedGroup 6 0x2d63528bed003618f41758e0d0cae251c35f86c110d6054451d812b17b5021e5bc983b174d01d626a8055010e007c03a8b79174e05bc2bd83d1172223645cf86bf0cba4b9ca42985c80eb021c00f856709aa0154a2b807510d6218c5f6933d247e15ec5e788d9247a11bc51d86bf0cba4b9c0a886730dae030c3148709072e13e419f40758d4a05bc1818227003e159ca2b8ebd10d621a4431933d102649bc14c991515e22d6c30e86d7003660cc64680751b322fa2043c56709aa015404383f708de0c74a2b886324de039405a8bda81cb515c431926f10d64cf4352857917da05bc1818ebd044e64545ad8af104a219ccc19801b1b1a0bd46468c8505460b5a043c055010e2e642bb80cb1721021e02a808717b615dc5e780cb8cde083a043d45710c649bc2b397570346021a05ac16f053223a4634978f1691028e21190ac80ab006c06a82ef00aa028c0ff92f7112e5c8443580e511a2209428c81ff000a546452980cf0afa236491e8319151a2f44576881d24bd028e00280a3016a2a62051c57f0d9e56dc1684055800a0bbc06a80a3016a2a642bf86cf015651ac54a85190d42015432d986f0faa1f4c99e88131b3254ec54540b583fe03541778303000a15cc32b872913fe0b442be88d9247a11bc00081691f3620d428c91a91865028e00281ff01aa0bbc44b80e5016a15f405140b585de03540ff889701ca0ecc7068869102621ac412933d11a2146431e86a5000a0c0c0748169044e032c500861d05ea087c8e38069067e02d436b8a8d1b3214d454b86df22a903a691e80a281cb0bbc06a88d10a32605c00240d386522c2a061c6730dae030c29884c70a7212f40ad89d1106e08641a340c38ce6105c21385cd04160d1a05ac2f50ce648f46aa817481171a7435280ae80a300cc02885d280e7006c039808b016a15cc5ac40b5ab62159c217850d0ae623e45998b530456088a045c0730066006c045803996b615c45a388d90071022e2b1807380e6006c28c8269060901ce0198b510ada2d6a01ccb7316e22d6c5b38b3b0c7a1a7432a85ed03d900ce019807303f654ec3049253011600cca9d86d10e6601cc01c81fb06224bd410197eb07b23984308808921f9022ebce8033807207ec01986d1008e1462039c03903f600cc28c807309361052039c03900661464c95801b03f61b4402383850e6654ec04583ad07be0f141cf809900e601fc5514073aa761cdc0398b4516ca070c2b885ed226101ce31e80730e2e2cfc4348813090902665ac8b3d003e2c4c5f48b4916a60964706408b8da207ec01c80330a32011c97a40738d3a4b1c0f4886c808f18dc0044039a4921b4493d867107ba0f6404c932d1aaa5e3c368981702e2175c040813d15c500ce019808b07ba4bd42af803301160f749234033811600cc1ef94e9011600cc1ef92f48067006c01c82e301160ab43688073008e56dc39b953b0c5e07ec1c28f4b06220e8c1d582a922f20f6408995eb1142577c01994b72fd6022404091390c225c9c05a81ff155e2b7c569809d0aee0faa019d53b0da256dc00f80b525b60394019973e816b01c415c80e912463bfa023c2ad003600e403982e3016a07ec3689179078a07cc023855f302a08344f98516804300840cd819f056a3b12039c073127a022c368836d25ea0e7c7304073803600e4171808b055a1b44039872b2eaa03c40ce9263198207fc26d89f080e701cc05b403981160ab401c80c301a622bc14680f18b024f72061c0390116030c069c3df288e0f9406040c380720ab4368830f1c5a01ceadb93dc8073022c156807300720c44ade82a900c900e604587390da200e431b831101161cac03986df055a057c1be82ef1142030c11e80d28073022c39c831101161cac03986df055a1b440af8f4b00720bbc05a83d901863df4069cf891152067c75640c38da2605415440b587d2491c2bf832680e71b7c97b83df288e055c0fd83e5050a5764039838304024bd461684308117030c7a586d1261a022c00d86d10e66002406780b510160b8c4f840b580625d92045c6d12996506a039d427062d018e0da82ce80b733d40d4404385b604f201cc6d10c6d006e02184510dae006c01c857f2a3e5e3c00f820d015656dc9ee846b00b6070c0318b1516822cdc1df8d1880c7070c0b4801b00c62e2c60783bf0ae2031c78183df1e85018e00d869d0c924f2446e938510da2e4c5e987811009016e00d851903aa297201cc451003600e454981ff05de15cc44b80d50ac63d2c4fd83bd2ec602d428c403988a2006c01c808b0216016c5db8b7d10a22e8202dc4510116018c156810b12c6469c00d86a500b601d42be801b00e62434435886310da300c5e98bc70d5e2f9a045c01b09ea52240b786170e2221bc0398bb70ae62e82039d455003500e6045856709ea114400d9489072201cc198873b00720054022807d17a2052201cc451003652241c88073066204cc39d89350dae0cfc29a803907ae05245e888fa8073114400d948908d65344436878110c649bc39d880b07220b1c136816f07e207040e793c1031a062c06d80f3007240cc49080d30d62140c0868e6f0aaa0d24806960281a70e4440685ef06020b544b1943e80e724d4228801b07021984356854f257620747cd8075062a0c4c293850917a21f8c6198e4b079608547e78cf10c0e) (q (ReplayFast.packedGroup 6 0x7cc39c801b0db20f741ec83cb04da002c04a95eb09f600b4282806d051a33047c082d90dca08dc225807b038601e472a809280f3012c6f19001096e05bc03c4093889607aa03dc05500ea00940b7899d134232649309602807b002c02a8dc100aa07cc27d9494805b54cc4bc97028027002c04a805500260294af5884d01360024055802d038601d401283d1193100b684081ab2ac23bda005c00b012a00b41ef807b215a01548ea80dd035657ac01e8f4280f7025403d81ad036e429a03dc00b012a01ec0ab80dc80f7025403d962b1dc101ee04a8055035e024c79f95eb2ac23a2a016c07b005a026477681af1ea902660d681b7217501ee016800b00aa021404a807b214642b477483cb009209b40178015216e426486181b1057208dc070901105da57ac0ab87bd1f2a4f0401d894b217901ee016800b00df48140d58f70807b5584744402daac203cc0058055039e25fc0ab8f9d19861daa005d2f72a32025402a800900de0214016801b0016026439c86d9005e00f405a95eb12fe1d8c373825c807b025402a800900de0214016801b0016026439c86d925ee511c01780f92ac20a145fa813f2196252473c807b1c023b9c7a0844b046e05fc0a881eb1fca00f44f2832b128102d67c88e871ce2385c70a8e8b0896054c0bf815103d6244c4f48ebd1289026604c806f80aa0214004801507be1c1c97b944700de099c306406f802a0f7c3638bee805b015400492f7288e021401683cb07be0054383812d00de03ccb4b80b52352233c30640b5a4fa22042c2406f84b60f7c93e802f313246dc0378584805b015400492f7288e00bc04a80b527820404860897109560574c4c8e01005a3f2c0d881a71dc102d604a80550012006c00586d9005e021405a80f312fe073c5fa813f1cc655847438e1708963f2c0258e1503d639c2061c04b256d02d604a80550012006c00586d9005e021416a892d016a073cb858bf5027e432c4a48e7904ba3b9c7a0844b018600b4c4d98a500f608dc9d38fe51bfd01ee821909d034a3cc2016cbf5039e00bc496927d25ee5b94a12802d00f646dc2c284331051030e22582ad0f1a385c70a95df046e252c0619090816b00bc16a8055010a075c04a80090036002c15686d90102036c07c878d2bbe02d437386ef0ec63e447438e711c2e3854848844b228e3dd42ee90cb1296030eb0187cd1baa53c205ac09500aa0974af58220801700bc0058d470a4a03cc00886f704b9026600880958036025402a837b038200bc26a809909b6030c5bb92453102159c9f2865703ce02d414440c389aa15c402a80990c7e0eb4c51881b0e961ff4935944f015a08ec56240b5875a6264ab0823a812b0eb402a805f012a16045bb800909aa134c39c86c503ae0e3c31584e91c31025602a93e50cae025426a81c3018602d410d40c3875a015411d8288812b006c02f8055001202544bd86ad1cd1025602a84d5012a386405ac4db01330cb41dc83b1171d0256ab0805f2bd60db2043c16f065901d60128bea80bf491402f80c3020a15949d280752bd602da03ac3ad248a01547a28e1d010e01d4614405f80aa0254ab0805f1099025602a8177012a13542b88b76812b05dc8e9819703b1021e04a856700aa49142b2862d010e48dc2b88573013205bc5ec40878ace159431692450ae215cc02a83cb07be1cd40438c62812b01540e180b5012a0f2a061d561020902562b381050ae215b42b98567248a159404a862d041e051c62440b580aa091c8e995eb2ac2213204cc1c3210200bc2b392450aca189c31a86f5054e048471c4087806249142b28bd903de3054316864929024e145a3405780aa009406180570abe00c40e180cb21d9015e06183cb004a015402b80853196157c00a83df04da00c40e180991ffa48148e792330076052c1e68237003618f447880b5196e218c2a180ef0f0a021cb0140c38abe015401281c301c600bc8cc8085236a030c008405780aa00940e1805701ae038c042802f0022157c8cc80c323690396136972904021c82071c55f2209035e1e5803100ae015401281c30132035c04298cb07be00542af826d0386473c7fe920524662bdc11b803b01c60ab400d863d016a32dc7e2854301de2514b0140e38392573415c8f7081af015401281c300ae00c404c855f019744cc1ec90f90187006c39d86d901690266075855f21d9015e02a80250386030c018805701d641f202bc055004a070c02b80090db202642498085214a006c05ac237038602d204cc6d903860f641ef801b20fe18f447882370131030e02a802503864204856802f0012424c0e19081010a427411b86d9003602d631e88f1013332dc431886d01de13843c2878103163f94043c04b009206e202bd0c707be422a012c0250156022c02a800900ae009426a953b0036038cbc795bd0131015e012807500aa2de4352832d00ae4f2443587fd01962f3c06384cd0035009602a84d500ea021c35280b502de0c0c11380d715e203941e68b5b30660bd464680c30f9e187400d80c30e2621ac99e87fd1856009436180e9220e3142074c25b08de19cc8d482d72fb63212012cc2b01861c4c434881310d6209499e874b18d21b5c0128c510afa48f433987e91b3235541558be8804b268c4d3802510761d845f485e30bca100c2dc8c8481cb620c061c6491855) (ReplayFast.packedGroup 6 0x4c44d54019aa765b7409d4007802e001c2b884d4800f005c1bd826d000600bc00598cb00aa0214003801901be05ec1088f5120ba467411b80e1018e013cbac801b09a247da00cc007002e0dec136805500060214017800b3196006481f90471daa3dfc125814b046e0ae4070803b04c6580cbac801b09a2419a00cc1b1028a3aec7958f3903120c7c0848263251a5bec3e381650ede04947b440178006002c00b973100320824046905303623d0a00cc00b0006005cb98802f2a9a36ac0ab93f92782511c97b80190156006ca9d946b003e56d430882251fde02fc2b88b43167e341c5978c9516890066005954d0006015404281d7022636aca2393d1014e142401780a9001e080497b815727f2005cb9897b3004217bc00c91b708661bc429840198016000c0898157002e0154042954d288e4f440538509005e02a40078201004217bc34d973131960704011801900520544488823e8053318c64c84671811008e005816900aa015c01287150ae215cc4318add17b22d1c93799168043002c0019731005e632c02a808502d202fc16a801900ae00942b8802880332c645b98151024d005e02a8003010a00bc00598cb2a9a11bc00b8dab17a2055c28493f92dba10bc9e083190036130c25f9447044a194c67a85291efa02fc00c8b191b8a2d6200cc1c90016000cc658055010a18f401283891b8a2c6a00bd5bd00060154042800b08de0d64c35800b2a9a000c02a8085005e511c00b816900320394829805703623d0c079805b234a2c2a00cd8cb1c2e06d404690431eee01ac714903b2b9a0b4c5cb80e7055a42ac817902d00b226da00bd8cb23aa0824ab080f300b6080413a8127155e15cc55c40038006002cbd98055005a005c1bd8019005654ec26a81c300420bd405c8ac5027663045bb402180aa002c001802d002e006426a81c32a760dec01583ef07d24a2c1938d6f00462b1409a8ddf004206240c24021856a0084ab08bfe8047006402a800b000600b400b837b1096102a00cc003238e01540058003005a005c9f2837b05ea02e414480192bd6459c2b984d480330da410a8113015a061200bc03731c62f44ab0810f0809003e67a82a11b160812001c02d0062003c00d80230796002cbd980550ac2005c0b082b10006638c5e88117030a039c07d801907b201f200cd01d00963e9400c80a100620ac413683f121e608dc02782ad1da2034404e803f0e5a0dfa001c02300aa00c40078017056200b40b0800b00360f2c136954d1bfa014c0ee803d1df200647d2804900be0fc4879814b046e237c3aa960321ba1f3415683550006198439d4003aa7645e462c911100063a5202fc3d911f5014e0d08eb30306380a00bc02d001e006c01183cb04da015400b805300be067c27e8eba80bf00c40328dfd03ba396c7818fad00be39fc1ec8fba80bf0ae40248091029608dc08e836105da13643db8ced0ed203242744053805a00c400b8065004637f40058055001e158400d83cb04da5eccaa681b7034600340ee8ea900a61a441a683551af237ec4a98ef102960bb409187bb0f921e7c1b5837325e2327436c85fd0b863c145c294fd0a15014e006811304c2068c0ee81b7006201946fe826d00a602ac1c083f11af21c04396808f1c0e3eac7828eff089e048c778805f055a62648db82b32a423bf202fc17f193a1b2cabe834880a700c403288fb07b21cec6bc953b22f2102c70380530db63c14304864f1b160a9439380fe802f005c0d1805e802f00b40058bd10036638c08b807d00aa008c007856107965ecc10380670e7645e40e8801680cf002cc71811717a25ce200bc891040e409c0a08017006235bc0ee83d9007e39fc8988ec70db6113c061405f80162f4401680311ade003c01181dd31c6045c2b0801b07965ecc0da8e2701ce017c8bc807d0de21cec376828680bf09b4812814300be40a433b844f20463b440b19707055a378c159405f825200fe396873b2a7622c41b786090ce23632007c00b0abe002c08798e3251e04fc040808909fe574c94595eb0036008cbd980551d920cdc01884f30a0a37f47168199046e00fc223800f09c6019c012805e80cf138c19b81c300e2161c7fb405f9852268408f8118807b00f40068ff6807b551c0b0402d8abe002a011c00b2ac21424056836d030a0034009c8d51fed003603181a3036e3b0a005c00b00be00b400580fd002601540f980ab005a004c1e5829f00aa07cc006803d0046161201ec03d0059003600d800d002601540f983cb005a0a540058e572ac236e408183f0807b582c3f1400d8ace004c02a81f3005a0f2c14f803d0952003201ec00b002600b4ab08055012a006c39c803d0386413c49e8701201e0f64041808f07960a54033829b1c6609b46e18075009201b407a908280eb070c77f8edb09b6021a036c049035604742259086807b015403a8025174a259c64c402d8016015403c802d0ace00f40368dc0805b00b40058104805b002c016856700bd01e6af5800b127a002caf5802d0ace02da01ec00b005a24f402a801303e61ab401e8b01052500f62be84e8805b002c02f8013007a00b426b806d80aa004c1ee800b10fe0f640ed82371a4a07cc39c801b0db20f2c13680950492387437286f70dce24ec047844b00f6070c0ee80c302464ec470883550b4500b602a8013007a))) (q (ReplayFast.packedGroup 6 0x447a58311003657649238c57264a09ac00285bd23f220e436583810226005c00c813900865262002c01104d2008c00780050019003e011801b18ae09ac31a92472bb20c447a58011000e044c00780170dae00940f8802100320f8c47d40258036576462b826b248e044c01a83fd00490086008801b0041009600d8023001e491c7a58011000e00cc012868d008a14c400b40258036491c7a58011000e059c00b40238036315c3149325000e191c00880218066471a00dc0110066000439881f30036007e39d807c8037000439881f30022007c47d80110036007c059832706a6000439881f307423d2c00393dd004614c40f084b10d62194200fc7310059006e00083c3003a1cc4004401180220f7c62b826b0c6a4c9492383112bb20f9400382690002511c060813102ae52dc400983912ea07c4a4c800909ee22b2008c01100360f5c1ff800e803700440eb83c3000216f40044011803600441e182968023004404280008023001c00e95cd002600bc7a581d7003a5ca41cf80072b9a4bdca238015075a00cc0ab8113255225c42de8f7d06b6082c01080eb011651fc062801110d64cf4beb8173115a010c6868ae915fe15cc1ce401185c6004200cc6e307d1005e19394b71a660fa2003c3110cc2006c00094590066002439d8007002e23ea003c00724920eb400d863d28b2022c389886d0f020004004803100661cec405932d02d20ba47a581c1288e4bdc04280150316063430880192e624304bbf8013073a08040ab83b5036e4ac47898f5d1e7a3d9c1ba8aa88033492400a94590002021499680310066006c39d8009019a26545fa97310ce60994079978b003e5cc497b84a10162559a003d459062200cc00380190cc2000465e8be900121cec4ad4019a8b2001c1749249265a3d2c01983df0b7a32f45838cb107be16f405780151e965ca4c658001010a03ac00c83592386082caef81e1004a074c13b857922d6256481a401980020c440ab8dab27f2011c1ad8be90a62082c2b9923a800f000436c800704d20022003c0070db2006c7a580330002007439d8171004202e4b3495cd10160144069801907a601cc7dd4021803a00cc00088fb002600bca2397291b56055c954880b08a2034c04283d31efa2a94008c07322d9001e36c801b1e9600cc000826528b2004400e873b02e605c401088fb00262484042802f288e4bdcb9498cb1b562fd44b881572552075c0ef91b72efe01a423c839d115a3df401a8719000e0fb40db88f507ea40cc79d8f6700823c8a010c03300361b64008873b003a51641328001002e021401792f72e62456c0798d472f1613cc00fc38d1a1a007a00bd56100661cec00e945904ca0004059807d25160c9c1a78fbb1c7e0ba402e806103465e2c405879908f24a1a008d4590db20012007c269000b0024000c01b002e07fc008845b001e008400b8005001e00440ff845b0ae6000454a853f321a08d45414021802207fcc708875260e15ac00b80051e9647047e2802128b200aa008c017000a00cc54c863d14de07fc01385bd04d23d2c1178a97048215b429f80110e3e393c0188677101500961dd8e80802f005c0128a99001e05b4000400f801e009c2de40258066009200bc037002e00940ff8033152e294c06784db192a236454640378ac6003a00bc1ff0ae6114400182ef1e9600dc7e289fd077a005a01bc1ff0ae63f14015c07f13f9009e015802704d20352013c02b0722009a015c02b000600b6019873a80571cc40014013842626447aa81b320c1003600680128043022c962401d8aca008400e80b6804b1144001402188de11d4c168021003b00749348002803b00ac09b86df124a11bc23a862d0c6a612c00e85c906f20d5c1fb978301b204141ef802480571b7c23a984b006a49a40018451027a5e24044815908ea1ad414e834503f2142a014c0b31b5600a4012915b016500a692283f6804b01bc0128dab2dae3e540ab802925ee511c1428e430312108c7444029805e36ac84c90a32dae3e540ab813d020e0d0c0514025805e0d3c34b82d5017a1ad404285188047056ca5b81130a52008cc71815b296e315c034801a804718bc31a942901ee12f2006c00d00c63b340d0901c8043027c05d40138026459a00cd28b31960fc200bc6570c7a03b2005c3c90015003e013800280170f140014007929e006a001c003000e00541ef94950016000cc3585610abe001c00a83df079600bcc658055010a005c007951f0031003e97b944704da5ecc156801b04b6202c19c80212e620b54a4091b712421744219804d129e003c04b81b7007640cc1598f72804362648d48bd10c26007e722804d036a003a00cc00b002e000c97b94470abe001c00a83df079600bc02a80852f665534ae6813104c2007c00d904b097e00641ce8077001e10d411281511fae00e200fc05500060214a23800b005e001c1ef80150abe4bdc00b81312b9a0eb4c6581c102d2007c0a8802100ae00940db8f6d0b0e3d9a010c02916e5007ebd99205001e0fdc36b8531055e10cc1ad85cf12ae13143844019abca19ac30840179d6a000a007ce230035001e005855f000600bc005801706f6003c003884b2b99003e001800b2f665534089850904c20b7ca23800e800f005c1bd8003005e002cc658055010a5ecc0038b773132511c00c828901be) (q (ReplayFast.packedGroup 3 0x2436886cb0e7500260028007881a000a002c31104d2001400e80010cc20022002c00723f209a41888f4b000a0004004800d005e5ca4c658085288e0d741ac80c10dae577c1ef80150b6641847f5920522be46fc90083210a262ab2006c00723f2000413480090066007a003c26906223d2c00397293196055c00080851002577c707800d1e9609a4aef8001010a055c002915b039e4f0406d801507be03ac8af920112423fac8df91fb046224fa006cf4b04d20c4400381570e62000404288012bbe632cb94802f000a00cc13a81271572002455785731381001e39886df00023d2c00280332ee61cec3a04005800e) (ReplayFast.packedGroup 2 0x20024002800306ee231c00381bc8013002c004800500060ddc059400b80160f0c00483d7001a547c97b801d2f66114401492a700261b54b9895cd086a54641c6400b801600141e540078d96001a006c00500060c2433081f28013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37767 : (runProg 6 (evenMask 217) (s37767,get4 s37767 0) p37767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h91 h95 h96 h106 h109 h110 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u109 (R u106 Z2375 106) 109) 110)
  have u102 := (R u110 (R u109 (R u106 Z2379 106) 109) 110)
  have u126 := (R u110 (R u109 (R u106 Z2380 106) 109) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s37767 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,Z7173,(R u1 Z5 1)⟩,⟨Z911,(R Z4767 u78 78),(R (R Z7790 u64 64) u95 95),Z911⟩,⟨(R Z1706 u105 105),(R (R Z5582 u120 120) u126 126),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2690,Z6721,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z168 68),Z3971,Z7297,(R u68 Z168 68)⟩,⟨Z1101,(R Z4891 u78 78),Z1101,Z1101⟩,⟨Z1947,(R (R Z5839 u112 112) u120 120),Z1947,Z1947⟩,⟨(R u57 Z2916 57),(R Z6838 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4234,Z7447,(R u68 Z378 68)⟩,⟨Z1235,(R Z5187 u120 120),Z1235,Z1235⟩,⟨(R u106 Z2178 106),Z6093,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3100,Z6941,Z3100,Z3100⟩⟩,⟨⟨Z660,(R Z4606 u120 120),(R Z7596 u64 64),Z660⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5338 u126 126),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u109 Z2441 109),(R Z6398 u64 64),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3456,(R Z7052 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3775,Z7195,(R u65 Z23 65)⟩,⟨(R u91 Z958 91),(R Z4790 u78 78),(R Z7822 u64 64),(R u91 Z958 91)⟩,⟨Z1788,(R Z5679 u102 102),Z1788,Z1788⟩,⟨(R u53 Z2736 53),Z6745,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4022 u78 78) u112 112),Z7347,(R u65 Z212 65)⟩,⟨Z1123,Z5067,Z1123,Z1123⟩,⟨Z2007,(R (R Z5858 u120 120) u126 126),Z2007,Z2007⟩,⟨(R u57 Z2950 57),(R Z6877 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z461,Z4291,Z7471,Z461⟩,⟨Z1302,Z5226,Z1302,Z1302⟩,⟨Z2220,Z6162,Z2220,Z2220⟩,⟨(R Z3234 u64 64),(R Z6970 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4667 u112 112) u126 126),(R (R Z7659 u64 64) u95 95),(R u15 Z714 15)⟩,⟨Z1481,(R (R Z5399 u112 112) u120 120),Z1481,Z1481⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6486,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3503,Z7071,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3828,(R Z7237 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4824 u78 78) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),Z5720,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2757 53),Z6774,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z4043 u78 78) u126 126),(R Z7387 u64 64),(R (R Z280 u78 78) u102 102)⟩,⟨Z1153,(R Z5111 u120 120),Z1153,Z1153⟩,⟨Z2026,Z5958,Z2026,Z2026⟩,⟨(R u57 Z3011 57),Z6901,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4417,Z7509,(R u4 Z548 4)⟩,⟨Z1336,(R Z5264 u120 120),Z1336,Z1336⟩,⟨Z2249,Z6246,Z2249,Z2249⟩,⟨Z3320,Z6995,Z3320,Z3320⟩⟩,⟨⟨Z758,(R Z4694 u120 120),Z7706,Z758⟩,⟨Z1520,(R Z5523 u102 102),Z1520,Z1520⟩,⟨Z2611,(R Z6570 u95 95),Z2611,Z2611⟩,⟨Z3568,(R Z7109 u95 95),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3868,(R (R Z7264 u64 64) u95 95),(R u4 Z151 4)⟩,⟨(R u117 Z1059 117),(R (R Z4857 u78 78) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),(R Z5750 u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2819 53),Z6794,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4175 u120 120),Z7420,(R u4 Z340 4)⟩,⟨Z1182,Z5159,Z1182,Z1182⟩,⟨Z2047,(R Z6026 u64 64),Z2047,Z2047⟩,⟨(R Z3075 u64 64),Z6922,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4520,Z7540,(R u68 Z587 68)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5303 u120 120),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u110 (R u109 Z2330 109) 110),Z6322,(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩,⟨Z3375,(R Z7021 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z854 65),(R Z4722 u126 126),(R Z7747 u64 64),(R u65 Z854 65)⟩,⟨(R u96 Z1649 96),Z5556,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2665,Z6654,Z2665,Z2665⟩,⟨Z3633,(R Z7136 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3726,(R Z7179 u95 95),(R u1 Z10 1)⟩,⟨Z916,(R Z4773 u78 78),Z7797,Z916⟩,⟨Z1724,(R Z5586 u126 126),Z1724,Z1724⟩,⟨(R Z2713 u120 120),Z6728,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3985 u78 78),Z7302,(R u68 Z172 68)⟩,⟨Z1107,(R Z4895 u78 78),Z1107,Z1107⟩,⟨Z1977,(R Z5844 u112 112),Z1977,Z1977⟩,⟨(R u57 Z2922 57),Z6845,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4242,(R Z7452 u64 64),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5191,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2182 106),Z6106,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3104,Z6947,Z3104,Z3104⟩⟩,⟨⟨Z669,Z4618,Z7620,Z669⟩,⟨Z1435,(R (R Z5356 u102 102) u112 112),Z1435,Z1435⟩,⟨Z2461,Z6418,Z2461,Z2461⟩,⟨Z3465,Z7057,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,Z7200,(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R (R Z4795 u78 78) u120 120),Z7834,(R u4 Z973 4)⟩,⟨Z1802,(R (R (R Z5691 u102 102) u112 112) u126 126),Z1802,Z1802⟩,⟨(R u117 Z2741 117),Z6754,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4026 u78 78),Z7356,(R u65 Z219 65)⟩,⟨Z1127,(R Z5076 u102 102),Z1127,Z1127⟩,⟨Z2011,(R Z5862 u126 126),Z2011,Z2011⟩,⟨(R Z2972 u42 42),Z6886,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u106 Z476 106),Z4301,(R Z7478 u64 64),(R u106 Z476 106)⟩,⟨Z1311,Z5232,Z1311,Z1311⟩,⟨Z2224,Z6178,Z2224,Z2224⟩,⟨Z3243,Z6976,Z3243,Z3243⟩⟩,⟨⟨(R u15 Z718 15),(R Z4672 u112 112),Z7676,(R u15 Z718 15)⟩,⟨(R Z1498 u125 125),Z5403,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2581,(R Z6498 u95 95),Z2581,Z2581⟩,⟨Z3531,Z7076,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3832,(R Z7248 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z4842 u78 78) u102 102) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),Z5724,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),Z6779,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z304,(R Z4047 u78 78),(R Z7397 u64 64),Z304⟩,⟨Z1158,(R Z5127 u102 102),Z1158,Z1158⟩,⟨Z2030,Z5974,Z2030,Z2030⟩,⟨(R u121 Z3028 121),Z6906,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4478 u102 102),(R Z7513 u95 95),(R u4 Z557 4)⟩,⟨Z1340,(R Z5278 u112 112),Z1340,Z1340⟩,⟨Z2267,Z6266,Z2267,Z2267⟩,⟨Z3331,(R Z7001 u95 95),Z3331,Z3331⟩⟩,⟨⟨Z771,(R Z4702 u126 126),(R Z7722 u64 64),Z771⟩,⟨(R u96 Z1537 96),(R Z5529 u102 102),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2635,(R Z6594 u95 95),Z2635,Z2635⟩,⟨Z3583,Z7118,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3876,Z7281,(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R (R Z4872 u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1883 53),(R Z5801 u112 112),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2843 117),Z6800,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4190,(R Z7425 u95 95),(R u4 Z347 4)⟩,⟨Z1195,(R Z5173 u112 112),Z1195,Z1195⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),Z6042,(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨Z3084,Z6929,Z3084,Z3084⟩⟩,⟨⟨Z599,(R Z4538 u120 120),(R Z7556 u64 64),Z599⟩,⟨Z1410,(R Z5307 u120 120),Z1410,Z1410⟩,⟨Z2406,Z6342,Z2406,Z2406⟩,⟨Z3382,Z7028,Z3382,Z3382⟩⟩,⟨⟨Z875,(R Z4731 u126 126),(R Z7758 u64 64),Z875⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5569 u112 112),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2669,(R Z6670 u64 64),Z2669,Z2669⟩,⟨Z3642,(R Z7143 u95 95),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,Z7185,(R u1 Z14 1)⟩,⟨(R Z938 u27 27),(R Z4779 u78 78),Z7805,(R Z938 u27 27)⟩,⟨(R u106 Z1746 106),(R Z5660 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2717 u120 120),Z6735,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3996 u78 78),Z7310,(R u1 Z176 1)⟩,⟨Z1114,(R (R (R Z4899 u78 78) u120 120) u126 126),Z1114,Z1114⟩,⟨Z1986,(R (R (R Z5848 u112 112) u120 120) u126 126),Z1986,Z1986⟩,⟨(R u121 Z2934 121),(R Z6850 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4250,(R Z7456 u95 95),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5199,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2194,Z6126,Z2194,Z2194⟩,⟨(R (R Z3179 u46 46) u64 64),Z6957,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4654 u112 112),(R Z7634 u95 95),(R u15 Z706 15)⟩,⟨Z1447,(R Z5366 u112 112),Z1447,Z1447⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6446 u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3489,Z7062,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,Z7209,(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R (R Z4814 u78 78) u102 102),(R Z7842 u64 64),(R u4 Z982 4)⟩,⟨Z1813,(R (R Z5698 u102 102) u120 120),Z1813,Z1813⟩,⟨(R u117 Z2747 117),Z6764,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z248,(R (R Z4035 u78 78) u120 120),(R Z7361 u64 64),Z248⟩,⟨Z1131,Z5082,Z1131,Z1131⟩,⟨Z2016,(R Z5866 u126 126),Z2016,Z2016⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6891,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4306 u126 126),Z7486,(R u15 Z500 15)⟩,⟨Z1320,(R Z5249 u102 102),Z1320,Z1320⟩,⟨(R Z2236 u105 105),Z6202,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R (R Z3259 u95 95) u125 125),Z6982,(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4679 u120 120),Z7691,(R u15 Z722 15)⟩,⟨Z1506,Z5409,Z1506,Z1506⟩,⟨Z2599,Z6514,Z2599,Z2599⟩,⟨Z3539,(R Z7081 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,Z7252,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R (R Z4847 u78 78) u102 102) u126 126),Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R Z5737 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),Z6783,(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4142 u102 102),(R Z7402 u95 95),(R Z328 u79 79)⟩,⟨Z1167,(R Z5135 u102 102),Z1167,Z1167⟩,⟨Z2036,Z5990,Z2036,Z2036⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6911,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4493 u102 102),(R Z7522 u95 95),(R u4 Z564 4)⟩,⟨(R u91 Z1376 91),Z5284,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2272 106),(R Z6290 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3341,(R Z7006 u95 95),Z3341,Z3341⟩⟩,⟨⟨Z811,(R Z4711 u120 120),(R Z7733 u95 95),Z811⟩,⟨(R u15 Z1569 15),Z5537,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2646,Z6610,Z2646,Z2646⟩,⟨Z3591,Z7125,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3880,(R Z7286 u64 64),(R u68 Z160 68)⟩,⟨Z1082,(R (R Z4883 u78 78) u112 112),Z1082,Z1082⟩,⟨(R u117 Z1913 117),Z5808,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2847 117),Z6819,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4200,(R Z7433 u64 64),(R u68 Z361 68)⟩,⟨(R Z1207 u32 32),(R Z5177 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6062,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3090,Z6933,Z3090,Z3090⟩⟩,⟨⟨(R u109 Z644 109),Z4550,Z7567,(R u109 Z644 109)⟩,⟨(R Z1418 u27 27),Z5311,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u15 Z2410 15),Z6358,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3415,(R Z7035 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z887,(R (R Z4756 u78 78) u102 102),(R Z7768 u64 64),Z887⟩,⟨(R u96 (R Z1657 u95 95) 96),(R Z5573 u120 120),(R u96 (R Z1657 u95 95) 96),(R u96 (R Z1657 u95 95) 96)⟩,⟨Z2673,Z6702,Z2673,Z2673⟩,⟨Z3671,Z7152,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z7191,(R u1 Z18 1)⟩,⟨(R u91 Z948 91),(R Z4783 u78 78),(R Z7817 u64 64),(R u91 Z948 91)⟩,⟨Z1770,(R Z5675 u102 102),Z1770,Z1770⟩,⟨(R u53 Z2725 53),(R Z6739 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4007 u78 78),Z7340,(R u65 Z202 65)⟩,⟨Z1118,(R (R Z4903 u78 78) u126 126),Z1118,Z1118⟩,⟨Z2001,(R (R Z5852 u112 112) u126 126),Z2001,Z2001⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z6871,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R Z436 u105 105),Z4270,Z7462,(R Z436 u105 105)⟩,⟨(R u121 Z1280 121),(R Z5206 u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z6142,Z2210,Z2210⟩,⟨(R Z3183 u46 46),Z6964,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4662 u112 112),Z7649,(R u15 Z710 15)⟩,⟨Z1471,(R Z5383 u112 112),Z1471,Z1471⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6469,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3496,(R Z7067 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3806,Z7224,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R Z4820 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,(R (R Z5705 u102 102) u126 126),Z1817,Z1817⟩,⟨Z2753,Z6769,Z2753,Z2753⟩⟩,⟨⟨Z254,(R Z4039 u78 78),(R Z7368 u95 95),Z254⟩,⟨Z1137,Z5087,Z1137,Z1137⟩,⟨Z2022,(R Z5870 u120 120),Z2022,Z2022⟩,⟨(R u57 Z3000 57),Z6896,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4386,Z7501,(R u91 Z529 91)⟩,⟨Z1328,(R Z5255 u102 102),Z1328,Z1328⟩,⟨(R Z2241 u105 105),Z6222,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u96 Z3297 96),Z6989,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4686 u126 126),(R Z7696 u64 64),(R u15 Z727 15)⟩,⟨Z1510,(R Z5415 u126 126),Z1510,Z1510⟩,⟨Z2607,Z6546,Z2607,Z2607⟩,⟨Z3546,Z7089,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3861,(R Z7259 u95 95),(R u4 Z144 4)⟩,⟨(R u53 Z1041 53),(R Z4853 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1857 68),Z5746,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2809 53),Z6788,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4162 u112 112),Z7411,(R Z333 u79 79)⟩,⟨Z1178,Z5145,Z1178,Z1178⟩,⟨Z2042,Z6006,Z2042,Z2042⟩,⟨Z3052,(R Z6916 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z580 68),(R Z4502 u102 102),(R Z7530 u64 64),(R u68 Z580 68)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5296 u112 112) u126 126),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u106 Z2284 106),Z6306,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3355,Z7010,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z843 65),(R Z4718 u120 120),(R (R Z7740 u64 64) u95 95),(R u65 Z843 65)⟩,⟨(R u96 Z1645 96),Z5541,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2659,Z6630,Z2659,Z2659⟩,⟨Z3596,Z7131,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3884,Z7293,(R u68 Z164 68)⟩,⟨Z1090,(R (R (R Z4887 u78 78) u112 112) u126 126),Z1090,Z1090⟩,⟨Z1931,(R Z5813 u120 120),Z1931,Z1931⟩,⟨(R Z2880 u64 64),(R Z6828 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4225 u112 112),Z7441,(R u68 Z371 68)⟩,⟨(R u96 Z1216 96),(R Z5181 u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6077,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨Z3096,(R Z6937 u95 95),Z3096,Z3096⟩⟩,⟨⟨Z654,Z4598,(R Z7577 u64 64),Z654⟩,⟨(R u91 Z1422 91),(R Z5333 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u15 Z2420 15),Z6377,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3422,(R Z7044 u95 95),Z3422,Z3422⟩⟩,⟨⟨Z899,(R Z4763 u78 78),(R Z7785 u95 95),Z899⟩,⟨(R u1 Z1666 1),Z5578,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2679,Z6716,Z2679,Z2679⟩,⟨Z3682,Z7164,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,Z7176,(R u1 Z7 1)⟩,⟨Z913,(R Z4768 u78 78),(R Z7794 u95 95),Z913⟩,⟨Z1712,(R Z5583 u120 120),Z1712,Z1712⟩,⟨Z2694,(R Z6722 u95 95),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z169 68),(R Z3977 u78 78),(R Z7298 u95 95),(R u68 Z169 68)⟩,⟨Z1103,(R (R Z4892 u78 78) u126 126),Z1103,Z1103⟩,⟨(R Z1948 u46 46),(R Z5840 u112 112),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2917 57),(R Z6839 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4238 u120 120),Z7448,(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),(R (R Z5188 u120 120) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6094,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3101,Z6943,Z3101,Z3101⟩⟩,⟨⟨Z663,(R Z4608 u120 120),(R Z7602 u95 95),Z663⟩,⟨(R u91 Z1429 91),Z5339,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2444,Z6402,Z2444,Z2444⟩,⟨Z3458,Z7053,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3776,Z7196,(R u65 Z24 65)⟩,⟨(R u91 Z961 91),(R (R Z4792 u78 78) u112 112),Z7824,(R u91 Z961 91)⟩,⟨Z1789,(R (R Z5687 u102 102) u112 112),Z1789,Z1789⟩,⟨(R u117 Z2737 117),Z6746,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4023 u78 78) u112 112),Z7350,(R u65 Z213 65)⟩,⟨Z1124,Z5070,Z1124,Z1124⟩,⟨Z2008,(R Z5859 u120 120),Z2008,Z2008⟩,⟨(R u57 Z2951 57),(R Z6882 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4293,Z7474,(R Z462 u42 42)⟩,⟨Z1305,(R Z5228 u112 112),Z1305,Z1305⟩,⟨Z2221,(R Z6166 u64 64),Z2221,Z2221⟩,⟨(R Z3235 u64 64),Z6971,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4669 u112 112),Z7661,(R u15 Z715 15)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5400 u112 112),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6489 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,Z7072,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3829,Z7238,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4825 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),(R Z5721 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),Z6776,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,(R (R Z4044 u78 78) u126 126),Z7389,Z281⟩,⟨Z1154,Z5112,Z1154,Z1154⟩,⟨Z2027,Z5962,Z2027,Z2027⟩,⟨(R u57 Z3013 57),Z6902,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4418,Z7510,(R u4 Z551 4)⟩,⟨Z1337,Z5265,Z1337,Z1337⟩,⟨Z2259,Z6250,Z2259,Z2259⟩,⟨Z3321,Z6998,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z762 15),(R Z4696 u120 120),(R Z7711 u64 64),(R u15 Z762 15)⟩,⟨(R u96 Z1527 96),(R (R Z5525 u102 102) u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2613,(R Z6577 u95 95),Z2613,Z2613⟩,⟨Z3570,Z7112,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3873,Z7269,(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R Z4858 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),(R Z5752 u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),Z6796,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4178,Z7421,(R u4 Z341 4)⟩,⟨Z1186,(R Z5161 u120 120),Z1186,Z1186⟩,⟨Z2050,Z6030,Z2050,Z2050⟩,⟨Z3076,(R Z6923 u95 95),Z3076,Z3076⟩⟩,⟨⟨(R u68 Z589 68),(R Z4526 u112 112),Z7546,(R u68 Z589 68)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5304,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u109 Z2336 109),Z6326,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3376,Z7022,Z3376,Z3376⟩⟩,⟨⟨Z859,Z4726,(R Z7753 u64 64),Z859⟩,⟨(R u96 Z1650 96),(R Z5557 u126 126),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2666,Z6662,Z2666,Z2666⟩,⟨Z3635,(R Z7137 u95 95),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3727,Z7181,(R u1 Z11 1)⟩,⟨Z917,(R Z4775 u78 78),Z7800,Z917⟩,⟨(R Z1734 u42 42),(R Z5654 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2714 u120 120),Z6732,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3986 u78 78),Z7304,(R u68 Z173 68)⟩,⟨Z1108,(R (R Z4896 u78 78) u126 126),Z1108,Z1108⟩,⟨Z1978,(R (R Z5845 u112 112) u126 126),Z1978,Z1978⟩,⟨(R u57 Z2929 57),Z6846,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4245 u126 126),(R Z7453 u95 95),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R Z5192 u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6110,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6952,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4620,Z7621,(R Z675 u46 46)⟩,⟨Z1436,(R (R Z5359 u102 102) u120 120),Z1436,Z1436⟩,⟨Z2463,Z6422,Z2463,Z2463⟩,⟨Z3470,Z7058,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,(R Z7201 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z4796 u78 78),Z7835,(R u4 Z976 4)⟩,⟨Z1803,(R (R Z5692 u102 102) u112 112),Z1803,Z1803⟩,⟨(R u117 Z2742 117),(R Z6755 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z225,(R Z4029 u78 78),Z7357,Z225⟩,⟨Z1128,Z5077,Z1128,Z1128⟩,⟨Z2012,(R Z5863 u120 120),Z2012,Z2012⟩,⟨(R u121 Z2974 121),Z6888,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4302,Z7480,(R u106 Z482 106)⟩,⟨Z1313,(R Z5233 u126 126),Z1313,Z1313⟩,⟨Z2225,Z6182,Z2225,Z2225⟩,⟨Z3245,Z6979,Z3245,Z3245⟩⟩,⟨⟨(R u15 Z719 15),Z4673,(R Z7677 u64 64),(R u15 Z719 15)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5404 u120 120),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2582,Z6502,Z2582,Z2582⟩,⟨Z3534,Z7077,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,Z7249,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4844 u78 78) u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R (R Z5734 u112 112) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),Z6780,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z310,Z4122,Z7398,Z310⟩,⟨Z1161,(R Z5129 u102 102),Z1161,Z1161⟩,⟨Z2032,Z5978,Z2032,Z2032⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6907,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4480 u102 102),Z7516,(R u4 Z560 4)⟩,⟨(R u91 Z1369 91),(R Z5281 u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2268 u42 42),Z6270,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3333,(R Z7002 u95 95),Z3333,Z3333⟩⟩,⟨⟨Z773,Z4706,(R Z7726 u64 64),Z773⟩,⟨(R (R Z1551 u78 78) u126 126),(R (R Z5530 u102 102) u126 126),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2636,(R (R Z6597 u64 64) u95 95),Z2636,Z2636⟩,⟨Z3585,(R Z7119 u95 95),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3877,(R Z7282 u64 64),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R Z4873 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1887 53),Z5804,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2844 117),Z6803,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4197,Z7428,(R u4 Z351 4)⟩,⟨Z1198,(R (R Z5174 u112 112) u120 120),Z1198,Z1198⟩,⟨(R (R Z2078 u102 102) u112 112),Z6053,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3086,Z6930,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z600 15),(R Z4540 u120 120),(R Z7560 u64 64),(R u15 Z600 15)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5308 u120 120) u126 126),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2407,(R Z6346 u64 64),Z2407,Z2407⟩,⟨Z3385,Z7029,Z3385,Z3385⟩⟩,⟨⟨Z879,(R Z4751 u78 78),(R Z7762 u64 64),Z879⟩,⟨(R u96 (R Z1654 u95 95) 96),(R (R Z5570 u112 112) u126 126),(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨Z2670,Z6678,Z2670,Z2670⟩,⟨Z3644,(R (R Z7144 u64 64) u95 95),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,Z7186,(R u1 Z15 1)⟩,⟨Z940,(R (R Z4780 u78 78) u120 120),Z7806,Z940⟩,⟨(R u106 Z1752 106),(R (R Z5661 u102 102) u126 126),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2718 u120 120),Z6736,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4002 u78 78) u102 102),Z7333,(R u1 Z180 1)⟩,⟨Z1115,(R (R Z4900 u78 78) u120 120),Z1115,Z1115⟩,⟨Z1995,(R (R Z5849 u112 112) u120 120),Z1995,Z1995⟩,⟨(R u121 Z2936 121),(R Z6853 u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4251,(R Z7458 u95 95),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5201 u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2196,Z6130,Z2196,Z2196⟩,⟨(R Z3180 u64 64),(R Z6958 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4658 u112 112) u120 120),Z7640,(R u15 Z707 15)⟩,⟨Z1450,(R Z5369 u120 120),Z1450,Z1450⟩,⟨(R (R Z2478 u46 46) u64 64),Z6450,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3491,Z7063,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3800,Z7212,(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R Z4815 u78 78),(R Z7847 u64 64),(R u4 Z984 4)⟩,⟨Z1814,(R (R Z5702 u102 102) u120 120),Z1814,Z1814⟩,⟨(R u117 Z2748 117),Z6766,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z249,(R (R Z4036 u78 78) u120 120),(R Z7364 u95 95),Z249⟩,⟨Z1132,(R Z5084 u120 120),Z1132,Z1132⟩,⟨Z2018,Z5867,Z2018,Z2018⟩,⟨(R u121 Z2981 121),(R Z6892 u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z506 15),Z4310,(R Z7487 u64 64),(R u15 Z506 15)⟩,⟨Z1322,(R (R Z5251 u102 102) u112 112),Z1322,Z1322⟩,⟨(R Z2237 u105 105),Z6206,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R (R Z3260 u95 95) u125 125),(R Z6983 u95 95),(R (R Z3260 u95 95) u125 125),(R (R Z3260 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z723 15),Z4681,Z7692,(R u15 Z723 15)⟩,⟨Z1507,(R Z5412 u120 120),Z1507,Z1507⟩,⟨Z2601,Z6526,Z2601,Z2601⟩,⟨Z3540,Z7083,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3858,Z7254,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4848 u78 78) u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),(R Z5739 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,(R Z6784 u95 95),Z2806,Z2806⟩⟩,⟨⟨(R Z329 u79 79),(R Z4143 u102 102),Z7403,(R Z329 u79 79)⟩,⟨Z1174,(R Z5141 u112 112),Z1174,Z1174⟩,⟨Z2038,(R Z5994 u95 95),Z2038,Z2038⟩,⟨(R u121 Z3039 121),Z6912,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4494 u102 102),Z7525,(R u4 Z566 4)⟩,⟨(R u91 Z1377 91),(R Z5293 u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2276,Z6294,Z2276,Z2276⟩,⟨Z3351,(R Z7007 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),(R Z4712 u120 120),(R Z7735 u95 95),(R u1 Z814 1)⟩,⟨(R u15 Z1573 15),(R Z5538 u120 120),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2647,Z6618,Z2647,Z2647⟩,⟨Z3593,(R Z7127 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3881,Z7290,(R u68 Z161 68)⟩,⟨Z1084,(R (R Z4884 u78 78) u112 112),Z1084,Z1084⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5810,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2848 117),(R Z6820 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4206 u102 102),(R Z7435 u95 95),(R u68 Z365 68)⟩,⟨(R Z1208 u32 32),Z5178,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z6066 u95 95),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨Z3092,Z6934,Z3092,Z3092⟩⟩,⟨⟨(R u109 Z645 109),Z4552,Z7568,(R u109 Z645 109)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5312 u126 126),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u15 Z2411 15),Z6362,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3417,(R Z7036 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z888,(R Z4759 u78 78),(R Z7779 u95 95),Z888⟩,⟨(R u96 Z1658 96),Z5574,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2675,(R Z6706 u64 64),Z2675,Z2675⟩,⟨Z3672,Z7160,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,Z7192,(R u65 Z20 65)⟩,⟨(R u91 Z952 91),(R Z4785 u78 78),Z7818,(R u91 Z952 91)⟩,⟨Z1771,(R (R Z5676 u102 102) u120 120),Z1771,Z1771⟩,⟨(R u53 Z2728 53),Z6740,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4013 u78 78),(R Z7342 u64 64),(R u65 Z206 65)⟩,⟨Z1119,Z5057,Z1119,Z1119⟩,⟨Z2002,Z5854,Z2002,Z2002⟩,⟨Z2946,Z6872,Z2946,Z2946⟩⟩,⟨⟨Z440,Z4278,Z7465,Z440⟩,⟨Z1288,Z5207,Z1288,Z1288⟩,⟨Z2212,Z6146,Z2212,Z2212⟩,⟨Z3211,Z6965,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z711 15),(R Z4664 u112 112),(R Z7651 u64 64),(R u15 Z711 15)⟩,⟨Z1472,(R Z5386 u120 120),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6470,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3498,Z7068,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3823,Z7228,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),(R Z4821 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,(R (R Z5707 u102 102) u126 126),Z1818,Z1818⟩,⟨(R u53 Z2754 53),(R Z6770 u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4040 u78 78),(R (R Z7369 u64 64) u95 95),(R Z275 u78 78)⟩,⟨Z1146,(R Z5108 u112 112),Z1146,Z1146⟩,⟨Z2023,(R (R Z5871 u120 120) u126 126),Z2023,Z2023⟩,⟨(R u57 Z3001 57),Z6898,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4394 u112 112),Z7502,(R u91 Z535 91)⟩,⟨Z1331,(R Z5257 u102 102),Z1331,Z1331⟩,⟨Z2242,Z6226,Z2242,Z2242⟩,⟨(R (R (R Z3311 u112 112) u120 120) u126 126),Z6990,(R (R (R Z3311 u112 112) u120 120) u126 126),(R (R (R Z3311 u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z728 15),Z4690,(R Z7702 u95 95),(R u15 Z728 15)⟩,⟨Z1517,Z5416,Z1517,Z1517⟩,⟨Z2608,Z6550,Z2608,Z2608⟩,⟨Z3547,(R Z7098 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3862,(R Z7260 u95 95),(R u4 Z145 4)⟩,⟨(R u117 Z1053 117),(R Z4854 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),(R Z5747 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2810 53),Z6790,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z334,Z4166,Z7412,Z334⟩,⟨(R Z1179 u95 95),(R Z5146 u126 126),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2044,Z6010,Z2044,Z2044⟩,⟨Z3072,Z6917,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4506 u102 102) u126 126),(R Z7536 u95 95),(R u68 Z581 68)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5297 u112 112),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R Z2293 u112 112),Z6310,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3357,Z7013,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z845 65),(R Z4719 u120 120),Z7742,(R u65 Z845 65)⟩,⟨(R u96 Z1646 96),(R Z5552 u112 112),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2660,Z6634,Z2660,Z2660⟩,⟨Z3613,Z7132,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3885,Z7294,(R u68 Z165 68)⟩,⟨Z1093,(R (R Z4888 u78 78) u112 112),Z1093,Z1093⟩,⟨Z1937,(R Z5814 u126 126),Z1937,Z1937⟩,⟨(R Z2881 u64 64),Z6829,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4226 u112 112),Z7442,(R u68 Z372 68)⟩,⟨(R u96 Z1219 96),Z5182,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6078,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3097,Z6938,Z3097,Z3097⟩⟩,⟨⟨Z655,Z4600,Z7586,Z655⟩,⟨(R u91 Z1424 91),Z5335,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u15 Z2421 15),Z6378,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3424,Z7047,Z3424,Z3424⟩⟩,⟨⟨Z901,(R (R Z4764 u78 78) u120 120),(R (R Z7786 u64 64) u95 95),Z901⟩,⟨(R u1 Z1672 1),(R Z5579 u126 126),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2681,Z6718,Z2681,Z2681⟩,⟨Z3683,(R Z7166 u64 64),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3721,Z7177,(R u1 Z8 1)⟩,⟨Z914,(R Z4770 u78 78),(R (R Z7795 u64 64) u95 95),Z914⟩,⟨Z1713,(R Z5584 u126 126),Z1713,Z1713⟩,⟨Z2696,Z6725,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z170 68),(R Z3980 u78 78),Z7300,(R u68 Z170 68)⟩,⟨Z1104,(R Z4893 u78 78),Z1104,Z1104⟩,⟨(R Z1949 u46 46),(R Z5842 u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2918 57),Z6842,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z384,(R Z4239 u120 120),Z7450,Z384⟩,⟨(R u57 Z1244 57),(R Z5189 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z6098 u64 64),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3102,Z6944,Z3102,Z3102⟩⟩,⟨⟨Z664,Z4612,(R (R Z7604 u64 64) u95 95),Z664⟩,⟨(R u96 Z1431 96),(R Z5352 u102 102),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6406,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3460,Z7055,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,Z7197,(R u65 Z25 65)⟩,⟨Z966,(R Z4793 u78 78),Z7825,Z966⟩,⟨Z1793,(R (R (R Z5689 u102 102) u112 112) u120 120),Z1793,Z1793⟩,⟨(R u117 Z2738 117),(R Z6747 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4024 u78 78) u112 112),(R Z7352 u64 64),(R u65 Z214 65)⟩,⟨Z1125,(R Z5071 u126 126),Z1125,Z1125⟩,⟨Z2009,(R Z5860 u126 126),Z2009,Z2009⟩,⟨(R u57 Z2953 57),(R Z6883 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4294,Z7476,(R Z464 u42 42)⟩,⟨Z1308,Z5229,Z1308,Z1308⟩,⟨Z2222,Z6170,Z2222,Z2222⟩,⟨Z3237,Z6972,Z3237,Z3237⟩⟩,⟨⟨(R u15 Z716 15),(R Z4670 u112 112),(R Z7666 u64 64),(R u15 Z716 15)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z5401 u112 112) u126 126),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2560,(R Z6490 u64 64),Z2560,Z2560⟩,⟨Z3506,(R Z7073 u95 95),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3830,(R Z7239 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4838 u78 78) u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z5722,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),Z6777,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4045 u78 78),(R Z7391 u64 64),(R u15 Z295 15)⟩,⟨Z1155,(R Z5113 u126 126),Z1155,Z1155⟩,⟨Z2028,Z5966,Z2028,Z2028⟩,⟨(R u121 Z3026 121),Z6904,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4419,(R Z7511 u64 64),(R u4 Z554 4)⟩,⟨Z1338,(R Z5266 u126 126),Z1338,Z1338⟩,⟨(R Z2264 u42 42),Z6254,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3323,Z6999,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z765 15),Z4697,Z7718,(R u15 Z765 15)⟩,⟨(R u96 Z1528 96),(R Z5527 u102 102),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2623,(R Z6578 u95 95),Z2623,Z2623⟩,⟨Z3581,Z7115,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3874,Z7275,(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R (R Z4869 u78 78) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1874 53),(R (R Z5798 u112 112) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2821 53),(R Z6797 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4182 u126 126),Z7423,(R u4 Z345 4)⟩,⟨Z1189,Z5162,Z1189,Z1189⟩,⟨Z2052,Z6034,Z2052,Z2052⟩,⟨(R Z3078 u64 64),Z6926,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4528 u112 112),Z7554,(R u68 Z590 68)⟩,⟨Z1394,(R Z5305 u126 126),Z1394,Z1394⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6330,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3378,Z7024,Z3378,Z3378⟩⟩,⟨⟨Z864,(R Z4729 u126 126),Z7756,Z864⟩,⟨(R u96 Z1651 96),(R Z5567 u112 112),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2667,Z6666,Z2667,Z2667⟩,⟨Z3637,(R Z7139 u95 95),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z7182,(R u1 Z12 1)⟩,⟨Z924,(R (R Z4777 u78 78) u112 112),Z7801,Z924⟩,⟨Z1735,(R Z5657 u102 102),Z1735,Z1735⟩,⟨(R Z2715 u120 120),Z6733,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3987 u78 78),Z7305,(R u68 Z174 68)⟩,⟨Z1110,(R Z4897 u78 78),Z1110,Z1110⟩,⟨Z1982,(R Z5846 u112 112),Z1982,Z1982⟩,⟨(R u121 Z2930 121),(R Z6847 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4246 u126 126),(R Z7454 u95 95),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5194,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6114,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6953,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4650 u112 112),(R Z7632 u64 64),(R Z676 u46 46)⟩,⟨(R u96 Z1438 96),(R Z5360 u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2472,Z6426,Z2472,Z2472⟩,⟨Z3471,(R Z7059 u95 95),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,Z7204,(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R (R Z4797 u78 78) u126 126),(R Z7836 u64 64),(R u4 Z978 4)⟩,⟨Z1805,(R (R Z5696 u102 102) u126 126),Z1805,Z1805⟩,⟨(R u117 Z2744 117),Z6758,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z228,(R Z4032 u78 78),Z7359,Z228⟩,⟨Z1129,Z5079,Z1129,Z1129⟩,⟨Z2013,(R (R Z5864 u120 120) u126 126),Z2013,Z2013⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6889,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4303,Z7481,(R Z487 u78 78)⟩,⟨Z1316,Z5234,Z1316,Z1316⟩,⟨Z2233,Z6190,Z2233,Z2233⟩,⟨Z3254,Z6980,Z3254,Z3254⟩⟩,⟨⟨(R u15 Z720 15),Z4674,(R Z7686 u64 64),(R u15 Z720 15)⟩,⟨Z1500,Z5405,Z1500,Z1500⟩,⟨Z2585,Z6506,Z2585,Z2585⟩,⟨Z3536,Z7079,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3843,Z7250,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z4845 u78 78) u102 102) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R Z5735 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),Z6781,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z317,Z4126,Z7399,Z317⟩,⟨Z1162,(R (R Z5131 u102 102) u112 112),Z1162,Z1162⟩,⟨Z2033,Z5982,Z2033,Z2033⟩,⟨(R u121 Z3036 121),(R Z6908 u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4486 u102 102) u112 112),Z7520,(R u4 Z561 4)⟩,⟨(R u91 Z1370 91),Z5282,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2270 106),Z6274,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3335,(R Z7003 u95 95),Z3335,Z3335⟩⟩,⟨⟨(R Z784 u32 32),(R Z4709 u120 120),Z7730,(R Z784 u32 32)⟩,⟨(R u15 Z1567 15),(R Z5531 u102 102),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2639,Z6602,Z2639,Z2639⟩,⟨Z3586,Z7122,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3878,Z7284,(R u4 Z157 4)⟩,⟨Z1076,(R (R Z4874 u78 78) u126 126),Z1076,Z1076⟩,⟨(R u117 Z1909 117),Z5806,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2845 117),(R Z6805 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4198,Z7431,(R u4 Z352 4)⟩,⟨(R Z1203 u32 32),(R Z5175 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2079 u102 102) u120 120),Z6054,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3088,(R Z6931 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z601 15),Z4542,(R Z7565 u64 64),(R u15 Z601 15)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5309 u120 120),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u15 Z2408 15),Z6350,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3412,(R Z7030 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z882,(R Z4752 u78 78),Z7766,Z882⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5571 u112 112),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2671,Z6682,Z2671,Z2671⟩,⟨Z3647,Z7146,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R Z7187 u64 64),(R u1 Z16 1)⟩,⟨(R Z941 u27 27),(R Z4781 u78 78),(R Z7807 u64 64),(R Z941 u27 27)⟩,⟨(R Z1761 u102 102),(R Z5662 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2721 53),Z6737,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4005 u78 78),(R Z7334 u95 95),(R u1 Z181 1)⟩,⟨Z1116,(R (R Z4901 u78 78) u126 126),Z1116,Z1116⟩,⟨Z1998,(R (R Z5850 u112 112) u126 126),Z1998,Z1998⟩,⟨(R u121 Z2938 121),(R Z6854 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4258,(R Z7459 u95 95),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5204 u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2198,(R Z6134 u95 95),Z2198,Z2198⟩,⟨(R (R Z3181 u46 46) u64 64),Z6960,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4659 u112 112) u120 120),Z7641,(R u15 Z708 15)⟩,⟨Z1469,Z5370,Z1469,Z1469⟩,⟨(R Z2479 u64 64),Z6454,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3493,Z7065,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R Z7214 u64 64),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R Z4817 u78 78),(R Z7852 u64 64),(R u4 Z986 4)⟩,⟨Z1815,(R (R (R Z5703 u102 102) u120 120) u126 126),Z1815,Z1815⟩,⟨(R u117 Z2751 117),Z6767,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z250,(R Z4037 u78 78),(R Z7365 u95 95),Z250⟩,⟨Z1134,Z5085,Z1134,Z1134⟩,⟨Z2020,(R Z5868 u126 126),Z2020,Z2020⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6894,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4374 u102 102),(R Z7488 u64 64),(R Z517 u27 27)⟩,⟨Z1325,(R Z5252 u102 102),Z1325,Z1325⟩,⟨(R Z2238 u105 105),Z6210,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R (R Z3261 u95 95) u125 125),Z6985,(R (R Z3261 u95 95) u125 125),(R (R Z3261 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z724 15),Z4682,Z7694,(R u15 Z724 15)⟩,⟨Z1508,(R (R Z5413 u120 120) u126 126),Z1508,Z1508⟩,⟨Z2602,(R Z6530 u64 64),Z2602,Z2602⟩,⟨Z3542,Z7085,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3859,Z7255,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4850 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),Z5742,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2807 53),Z6785,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z330,Z4146,Z7408,Z330⟩,⟨(R Z1176 u95 95),Z5142,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2039,Z5998,Z2039,Z2039⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6914,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4498 u102 102) u120 120),Z7526,(R u68 Z574 68)⟩,⟨(R u91 Z1381 91),(R (R Z5294 u112 112) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2278,Z6298,Z2278,Z2278⟩,⟨Z3352,(R (R Z7008 u64 64) u95 95),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4714 u120 120) u126 126),(R Z7738 u95 95),(R u1 Z819 1)⟩,⟨(R u96 Z1643 96),Z5539,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2649,Z6622,Z2649,Z2649⟩,⟨Z3594,(R Z7128 u95 95),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3882,(R Z7291 u64 64),(R u68 Z162 68)⟩,⟨Z1087,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1087,Z1087⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5811 u120 120),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R Z2857 u120 120),Z6823,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u68 Z366 68),Z4210,Z7438,(R u68 Z366 68)⟩,⟨(R u96 Z1210 96),(R Z5179 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2099 57),Z6070,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3093,Z6935,Z3093,Z3093⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4594 u112 112),Z7575,(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1420 u32 32),(R Z5328 u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2418,(R Z6366 u95 95),Z2418,Z2418⟩,⟨Z3418,Z7038,Z3418,Z3418⟩⟩,⟨⟨Z890,(R (R Z4761 u78 78) u112 112),(R Z7782 u95 95),Z890⟩,⟨Z1659,Z5576,Z1659,Z1659⟩,⟨Z2677,(R Z6710 u64 64),Z2677,Z2677⟩,⟨Z3675,Z7161,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7193 u95 95),(R u65 Z21 65)⟩,⟨(R u91 Z954 91),(R (R Z4787 u78 78) u102 102),Z7820,(R u91 Z954 91)⟩,⟨Z1782,(R Z5677 u102 102),Z1782,Z1782⟩,⟨(R u53 Z2729 53),Z6742,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4015 u78 78),Z7343,(R u65 Z207 65)⟩,⟨Z1120,Z5059,Z1120,Z1120⟩,⟨Z2003,(R Z5855 u126 126),Z2003,Z2003⟩,⟨(R u57 Z2947 57),(R Z6873 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z446,(R Z4286 u112 112),Z7466,Z446⟩,⟨Z1299,(R Z5223 u102 102),Z1299,Z1299⟩,⟨Z2214,Z6150,Z2214,Z2214⟩,⟨(R Z3232 u64 64),Z6968,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4665 u112 112) u126 126),(R Z7657 u95 95),(R u15 Z712 15)⟩,⟨Z1473,Z5387,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6471,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3500,Z7069,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3826,(R Z7229 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4822 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R Z5718 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),Z6772,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z4041 u78 78) u126 126),Z7385,(R (R Z276 u78 78) u102 102)⟩,⟨Z1151,Z5109,Z1151,Z1151⟩,⟨Z2024,(R Z5872 u126 126),Z2024,Z2024⟩,⟨(R u57 Z3002 57),Z6899,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4407 u120 120),(R Z7503 u95 95),(R Z541 u79 79)⟩,⟨Z1334,(R Z5261 u112 112),Z1334,Z1334⟩,⟨Z2247,(R Z6230 u64 64),Z2247,Z2247⟩,⟨Z3317,(R Z6991 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z729 15),Z4692,(R Z7703 u95 95),(R u15 Z729 15)⟩,⟨Z1518,(R Z5417 u126 126),Z1518,Z1518⟩,⟨Z2609,Z6562,Z2609,Z2609⟩,⟨Z3550,Z7107,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3863,(R Z7262 u95 95),(R u4 Z146 4)⟩,⟨(R u117 Z1056 117),(R (R Z4855 u78 78) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),(R (R Z5748 u120 120) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),Z6791,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4169,(R Z7414 u95 95),(R u4 Z335 4)⟩,⟨(R Z1180 u95 95),Z5147,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2045,Z6018,Z2045,Z2045⟩,⟨(R Z3073 u64 64),Z6920,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4510 u102 102),(R Z7537 u95 95),(R u68 Z583 68)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5300,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u110 (R u109 Z2323 109) 110),(R Z6314 u95 95),(R u110 (R u109 Z2323 109) 110),(R u110 (R u109 Z2323 109) 110)⟩,⟨Z3359,(R Z7015 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z849 65),(R Z4720 u120 120),Z7745,(R u65 Z849 65)⟩,⟨(R u96 Z1647 96),Z5554,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2661,Z6642,Z2661,Z2661⟩,⟨Z3620,Z7134,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3886,Z7295,(R u68 Z166 68)⟩,⟨Z1098,(R Z4889 u78 78),Z1098,Z1098⟩,⟨(R Z1945 u46 46),Z5815,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2883 u64 64),Z6833,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4227 u112 112),(R Z7443 u64 64),(R u68 Z373 68)⟩,⟨(R u96 Z1222 96),(R Z5183 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2176 106),Z6082,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3098,Z6939,Z3098,Z3098⟩⟩,⟨⟨Z657,Z4602,(R Z7588 u95 95),Z657⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5336 u120 120),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u109 Z2438 109),Z6382,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3427,Z7048,Z3427,Z3427⟩⟩,⟨⟨Z903,(R Z4765 u78 78),(R Z7788 u95 95),Z903⟩,⟨(R u65 Z1689 65),Z5580,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2683,Z6719,Z2683,Z2683⟩,⟨Z3684,(R Z7171 u64 64),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3725,Z7178,(R u1 Z9 1)⟩,⟨Z915,(R (R Z4772 u78 78) u102 102),(R (R Z7796 u64 64) u95 95),Z915⟩,⟨Z1715,Z5585,Z1715,Z1715⟩,⟨Z2707,Z6726,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z171 68),(R Z3984 u78 78),Z7301,(R u68 Z171 68)⟩,⟨Z1105,(R (R Z4894 u78 78) u120 120),Z1105,Z1105⟩,⟨(R Z1950 u46 46),(R (R Z5843 u112 112) u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2920 57),Z6843,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,(R Z4240 u120 120),Z7451,Z387⟩,⟨(R u57 Z1253 57),(R Z5190 u126 126),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6102,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3103,(R Z6945 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z666,(R Z4614 u126 126),Z7606,Z666⟩,⟨(R u96 Z1433 96),(R Z5354 u102 102),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2459,(R Z6414 u95 95),Z2459,Z2459⟩,⟨Z3462,Z7056,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,Z7199,(R u65 Z26 65)⟩,⟨Z970,(R Z4794 u78 78),(R Z7831 u64 64),Z970⟩,⟨Z1796,(R (R Z5690 u102 102) u112 112),Z1796,Z1796⟩,⟨(R u117 Z2740 117),Z6749,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4025 u78 78),(R Z7353 u95 95),(R u65 Z218 65)⟩,⟨Z1126,Z5074,Z1126,Z1126⟩,⟨Z2010,Z5861,Z2010,Z2010⟩,⟨(R u57 Z2955 57),Z6885,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4298 u120 120),Z7477,(R Z466 u42 42)⟩,⟨Z1310,(R Z5231 u120 120),Z1310,Z1310⟩,⟨Z2223,Z6174,Z2223,Z2223⟩,⟨Z3242,(R Z6973 u95 95),Z3242,Z3242⟩⟩,⟨⟨(R u15 Z717 15),(R Z4671 u112 112),Z7675,(R u15 Z717 15)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5402 u112 112),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2576,Z6494,Z2576,Z2576⟩,⟨Z3527,Z7074,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3831,Z7245,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4840 u78 78) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z5723 u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),(R Z6778 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4046 u78 78),(R Z7396 u64 64),(R u15 Z301 15)⟩,⟨Z1156,Z5114,Z1156,Z1156⟩,⟨Z2029,Z5970,Z2029,Z2029⟩,⟨(R u121 Z3027 121),Z6905,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4470 u102 102),Z7512,(R u4 Z555 4)⟩,⟨Z1339,Z5267,Z1339,Z1339⟩,⟨(R Z2266 u42 42),Z6262,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3324,(R Z7000 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z767 15),(R Z4701 u126 126),Z7720,(R u15 Z767 15)⟩,⟨Z1531,(R (R Z5528 u102 102) u120 120),Z1531,Z1531⟩,⟨Z2634,(R Z6582 u95 95),Z2634,Z2634⟩,⟨Z3582,(R Z7117 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3875,Z7280,(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R Z4871 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1877 53),(R Z5799 u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2822 53),Z6798,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4186,Z7424,(R u4 Z346 4)⟩,⟨Z1192,(R Z5172 u112 112),Z1192,Z1192⟩,⟨Z2053,Z6038,Z2053,Z2053⟩,⟨Z3083,Z6927,Z3083,Z3083⟩⟩,⟨⟨(R u68 Z592 68),Z4530,Z7555,(R u68 Z592 68)⟩,⟨Z1409,Z5306,Z1409,Z1409⟩,⟨Z2401,Z6338,Z2401,Z2401⟩,⟨Z3380,(R Z7026 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z869,(R Z4730 u126 126),Z7757,Z869⟩,⟨(R u96 Z1652 96),(R (R Z5568 u112 112) u120 120),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2668,(R Z6669 u64 64),Z2668,Z2668⟩,⟨Z3641,(R Z7142 u95 95),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3730,Z7183,(R u1 Z13 1)⟩,⟨Z930,(R Z4778 u78 78),Z7803,Z930⟩,⟨(R Z1736 u42 42),(R (R Z5659 u102 102) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2716,Z6734,Z2716,Z2716⟩⟩,⟨⟨Z175,(R Z3988 u78 78),(R Z7306 u64 64),Z175⟩,⟨Z1113,(R (R Z4898 u78 78) u120 120),Z1113,Z1113⟩,⟨Z1984,(R (R Z5847 u112 112) u120 120),Z1984,Z1984⟩,⟨(R u121 Z2932 121),(R Z6848 u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4247 u126 126),(R Z7455 u95 95),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z5196 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2191,Z6118,Z2191,Z2191⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6956,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4653 u112 112),Z7633,(R Z678 u46 46)⟩,⟨(R u96 Z1439 96),(R (R Z5361 u102 102) u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6442,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3488,Z7061,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3791,Z7205,(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R Z4798 u78 78),(R Z7841 u64 64),(R u4 Z980 4)⟩,⟨Z1808,(R Z5697 u102 102),Z1808,Z1808⟩,⟨(R u117 Z2745 117),Z6761,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z242,(R (R Z4034 u78 78) u120 120),Z7360,Z242⟩,⟨Z1130,(R Z5081 u112 112),Z1130,Z1130⟩,⟨Z2014,(R Z5865 u120 120),Z2014,Z2014⟩,⟨(R u121 Z2976 121),Z6890,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z493,Z4304,(R Z7482 u64 64),Z493⟩,⟨Z1319,(R Z5247 u102 102),Z1319,Z1319⟩,⟨Z2235,Z6194,Z2235,Z2235⟩,⟨(R Z3258 u125 125),(R Z6981 u64 64),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4678 u120 120),(R Z7688 u95 95),(R u15 Z721 15)⟩,⟨Z1505,(R Z5408 u120 120),Z1505,Z1505⟩,⟨Z2598,Z6510,Z2598,Z2598⟩,⟨Z3538,Z7080,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3847,Z7251,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4846 u78 78) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R (R Z5736 u112 112) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2786 117),Z6782,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z323,Z4134,Z7400,Z323⟩,⟨Z1165,(R (R Z5134 u102 102) u120 120),Z1165,Z1165⟩,⟨Z2035,Z5986,Z2035,Z2035⟩,⟨(R u121 Z3037 121),Z6909,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4490 u102 102),(R Z7521 u64 64),(R u4 Z563 4)⟩,⟨(R u91 Z1375 91),(R Z5283 u126 126),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2271 106),Z6286,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3337,(R Z7004 u95 95),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4710 u120 120),(R Z7731 u64 64),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1568,(R Z5535 u112 112),Z1568,Z1568⟩,⟨Z2645,Z6606,Z2645,Z2645⟩,⟨Z3589,Z7123,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3879,Z7285,(R u4 Z158 4)⟩,⟨Z1079,(R Z4875 u78 78),Z1079,Z1079⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5807 u120 120),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2846 117),(R Z6809 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4199,Z7432,(R u4 Z353 4)⟩,⟨Z1205,(R (R Z5176 u112 112) u126 126),Z1205,Z1205⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z6058,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨Z3089,Z6932,Z3089,Z3089⟩⟩,⟨⟨(R u15 Z602 15),(R Z4546 u126 126),(R Z7566 u64 64),(R u15 Z602 15)⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z5310 u126 126),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2409,Z6354,Z2409,Z2409⟩,⟨Z3413,Z7034,Z3413,Z3413⟩⟩,⟨⟨Z885,(R Z4754 u78 78),(R Z7767 u64 64),Z885⟩,⟨(R u96 (R Z1656 u95 95) 96),Z5572,(R u96 (R Z1656 u95 95) 96),(R u96 (R Z1656 u95 95) 96)⟩,⟨Z2672,(R Z6686 u64 64),Z2672,Z2672⟩,⟨Z3651,(R Z7151 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,Z7190,(R u1 Z17 1)⟩,⟨(R Z942 u27 27),(R (R Z4782 u78 78) u126 126),Z7810,(R Z942 u27 27)⟩,⟨Z1765,(R (R Z5673 u102 102) u112 112),Z1765,Z1765⟩,⟨(R u53 Z2724 53),Z6738,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4006 u78 78),Z7337,(R u1 Z182 1)⟩,⟨Z1117,(R Z4902 u78 78),Z1117,Z1117⟩,⟨Z2000,(R Z5851 u112 112),Z2000,Z2000⟩,⟨(R u121 Z2943 121),(R (R Z6855 u64 64) u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4266 u102 102),(R (R Z7460 u64 64) u95 95),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z5205,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z6138,Z2207,Z2207⟩,⟨(R (R Z3182 u46 46) u64 64),Z6961,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4660 u112 112) u120 120),(R Z7643 u95 95),(R u15 Z709 15)⟩,⟨Z1470,(R Z5371 u126 126),Z1470,Z1470⟩,⟨(R (R Z2480 u46 46) u64 64),Z6462,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3495,Z7066,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3803,Z7217,Z35⟩,⟨(R u4 Z987 4),(R (R Z4819 u78 78) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,(R (R Z5704 u102 102) u120 120),Z1816,Z1816⟩,⟨(R (R u117 Z2752 117) u125 125),Z6768,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z251,(R Z4038 u78 78),(R Z7367 u95 95),Z251⟩,⟨Z1135,(R Z5086 u126 126),Z1135,Z1135⟩,⟨Z2021,(R (R Z5869 u120 120) u126 126),Z2021,Z2021⟩,⟨Z2999,Z6895,Z2999,Z2999⟩⟩,⟨⟨(R u91 Z522 91),Z4378,Z7495,(R u91 Z522 91)⟩,⟨Z1326,(R (R Z5254 u102 102) u120 120),Z1326,Z1326⟩,⟨(R Z2239 u105 105),Z6214,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R (R Z3263 u95 95) u125 125),Z6986,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z725 15),Z4683,Z7695,(R u15 Z725 15)⟩,⟨Z1509,(R Z5414 u120 120),Z1509,Z1509⟩,⟨Z2605,Z6538,Z2605,Z2605⟩,⟨Z3545,(R Z7086 u95 95),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3860,(R Z7256 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4852 u78 78) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),(R Z5743 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2808 53),Z6787,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z332 u79 79),Z4154,Z7409,(R Z332 u79 79)⟩,⟨(R Z1177 u95 95),(R Z5144 u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2040,Z6002,Z2040,Z2040⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6915,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4499 u102 102) u120 120),Z7528,(R u68 Z577 68)⟩,⟨(R u91 Z1387 91),(R Z5295 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2282 106),Z6302,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3353,Z7009,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),(R Z4717 u120 120),(R Z7739 u95 95),(R u65 Z840 65)⟩,⟨(R u96 Z1644 96),(R Z5540 u126 126),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2658,(R Z6626 u64 64),Z2658,Z2658⟩,⟨Z3595,Z7129,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3883,(R Z7292 u64 64),(R u68 Z163 68)⟩,⟨Z1088,(R (R Z4886 u78 78) u112 112),Z1088,Z1088⟩,⟨Z1928,(R (R Z5812 u120 120) u126 126),Z1928,Z1928⟩,⟨Z2878,Z6826,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),Z4218,Z7439,(R u68 Z367 68)⟩,⟨(R u96 Z1213 96),Z5180,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6074,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3095,Z6936,Z3095,Z3095⟩⟩,⟨⟨Z653,(R Z4596 u112 112),Z7576,Z653⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5329,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u15 Z2419 15),Z6370,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3420,Z7043,Z3420,Z3420⟩⟩,⟨⟨Z897,(R Z4762 u78 78),(R Z7784 u95 95),Z897⟩,⟨(R u1 Z1663 1),(R Z5577 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,Z6715,Z2678,Z2678⟩,⟨Z3680,(R Z7162 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7194,(R u65 Z22 65)⟩,⟨Z956,(R Z4788 u78 78),Z7821,Z956⟩,⟨Z1787,(R (R Z5678 u102 102) u126 126),Z1787,Z1787⟩,⟨(R u53 Z2735 53),Z6743,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4021 u78 78) u112 112),(R Z7344 u95 95),(R u65 Z208 65)⟩,⟨Z1122,(R Z5061 u102 102),Z1122,Z1122⟩,⟨Z2004,Z5856,Z2004,Z2004⟩,⟨(R u57 Z2948 57),Z6875,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z452,Z4290,Z7468,Z452⟩,⟨Z1300,Z5224,Z1300,Z1300⟩,⟨Z2215,Z6158,Z2215,Z2215⟩,⟨(R Z3233 u64 64),Z6969,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4666 u112 112) u126 126),(R Z7658 u95 95),(R u15 Z713 15)⟩,⟨Z1479,(R Z5398 u112 112),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6474,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,Z7070,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3827,Z7235,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4823 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),Z5719,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2756 53),Z6773,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z4042 u78 78) u126 126),Z7386,(R (R Z279 u78 78) u102 102)⟩,⟨Z1152,Z5110,Z1152,Z1152⟩,⟨Z2025,Z5954,Z2025,Z2025⟩,⟨(R u57 Z3010 57),(R Z6900 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z546,(R Z4414 u126 126),Z7506,Z546⟩,⟨Z1335,Z5263,Z1335,Z1335⟩,⟨Z2248,Z6234,Z2248,Z2248⟩,⟨Z3318,(R Z6992 u95 95),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),(R Z4693 u120 120),(R (R Z7704 u64 64) u95 95),(R u15 Z730 15)⟩,⟨Z1519,(R Z5521 u102 102),Z1519,Z1519⟩,⟨Z2610,(R Z6566 u64 64),Z2610,Z2610⟩,⟨Z3566,Z7108,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3866,(R Z7263 u95 95),(R u4 Z147 4)⟩,⟨(R u117 Z1058 117),(R Z4856 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),(R Z5749 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2818 53),(R Z6792 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4174 u120 120),Z7417,(R u4 Z339 4)⟩,⟨(R Z1181 u95 95),(R Z5158 u112 112),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2046,Z6022,Z2046,Z2046⟩,⟨(R Z3074 u64 64),Z6921,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4512 u102 102),(R (R Z7538 u64 64) u95 95),(R u68 Z586 68)⟩,⟨(R u91 Z1391 91),(R Z5301 u126 126),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 (R u109 Z2325 109) 110),Z6318,(R u110 (R u109 Z2325 109) 110),(R u110 (R u109 Z2325 109) 110)⟩,⟨Z3373,Z7019,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),(R Z4721 u126 126),Z7746,(R u65 Z851 65)⟩,⟨(R u96 Z1648 96),(R Z5555 u120 120),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2663,Z6646,Z2663,Z2663⟩,⟨Z3632,Z7135,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3947 u112 112),Z7296,(R u68 Z167 68)⟩,⟨Z1100,(R (R Z4890 u78 78) u120 120),Z1100,Z1100⟩,⟨(R Z1946 u46 46),(R Z5838 u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2914 57),Z6836,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4230,(R Z7444 u95 95),(R u68 Z377 68)⟩,⟨(R Z1231 u120 120),Z5186,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u106 Z2177 106),Z6090,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3099,Z6940,Z3099,Z3099⟩⟩,⟨⟨Z658,Z4604,Z7594,Z658⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5337,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u109 Z2439 109),Z6394,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3451,Z7050,Z3451,Z3451⟩⟩,⟨⟨Z908,(R (R Z4766 u78 78) u126 126),(R Z7789 u95 95),Z908⟩,⟨(R u65 Z1698 65),(R Z5581 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2684,Z6720,Z2684,Z2684⟩,⟨Z3686,(R Z7172 u64 64),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37767 ok37767)
