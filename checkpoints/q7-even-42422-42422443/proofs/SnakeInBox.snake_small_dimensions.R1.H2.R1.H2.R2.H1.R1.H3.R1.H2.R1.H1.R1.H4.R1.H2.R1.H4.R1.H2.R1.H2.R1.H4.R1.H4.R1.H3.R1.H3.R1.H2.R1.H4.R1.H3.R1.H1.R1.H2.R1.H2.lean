import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s28671 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 3154468875) (lf 112162668904506) (lf 3154468875) (lf 3154468875)) (node (lf 14966988999) (lf 1153030365653811212) (lf 14966988999) (lf 14966988999)) (node (lf 2056395) (lf 7969822198936891752496) (lf 2056395) (lf 2056395))) (node (node (lf 1646745) (lf 3391869) (lf 1646745) (lf 1646745)) (node (lf 62125695688749) (lf 8043744281021662281772) (lf 62125695688749) (lf 62125695688749)) (node (lf 47834326425623) (lf 140747823333396) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445818464106941382832) (lf 1044957166320730172) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12013723795) (lf 1116987274648551468) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078634) (lf 8855401027962940342330) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725987057741) (lf 6789140491931134230550) (lf 68725987057741) (lf 68725987057741)) (lf 2089211)) (node (node (lf 15100813465) (lf 1117010364392734806) (lf 15100813465) (lf 15100813465)) (node (lf 15503909063) (lf 999900278990553144) (lf 15503909063) (lf 15503909063)) (node (lf 9445746396616225063072) (lf 1153022670414479392) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3326221))) (node (node (node (lf 1138823) (lf 3293529) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 139651667968076) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770662473870) (lf 1153003977508569102) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941709) (lf 1153030368069730352) (lf 1941709) (lf 1941709))) (node (node (lf 11476885643) (lf 11677319173) (lf 11476885643) (lf 11476885643)) (node (lf 11879686289) (lf 837765192095285294) (lf 11879686289) (lf 11879686289)) (node (lf 8191327264458147414166) (lf 140748494503956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056403) (lf 1153042464174211142) (lf 2056403) (lf 2056403))) (node (node (lf 1677910037) (lf 1144009971924451374) (lf 1677910037) (lf 1677910037)) (node (lf 17114325167) (lf 9298140915524447191126) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 140747555176470) (lf 1826911) (lf 1826911)) (lf 14093884496544902529086)) (node (node (lf 10773096719422698307588) (lf 1080987064797626464) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638012103) (lf 17181925436) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798886) (lf 8117504229121800667168) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277079))) (node (node (node (lf 1613957) (lf 3490145) (lf 1613957) (lf 1613957)) (node (lf 1062946280693858444) (lf 136354475212896) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353741) (lf 8191183109130111352846) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718439) (lf 8191210153817619808312) (lf 17114718439) (lf 17114718439))) (node (node (lf 1215997189231337478) (lf 14362402902) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 4093943829) (lf 8265123225404600696878) (lf 4093943829) (lf 4093943829)) (node (lf 14564384921) (lf 140749836845076) (lf 14564384921) (lf 14564384921)) (lf 7986798647)) (node (node (lf 972878685320454294) (lf 981886982274367546) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 140750240481440) (lf 17181925396) (lf 140750240481440) (lf 140750240481440)) (node (lf 1843297) (lf 7674638252865355120666) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)) (node (node (lf 783718705347707014) (lf 11543167020) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1794251) (lf 140754334482524) (lf 1794251) (lf 1794251)) (node (lf 16712016103) (lf 1153022670682914852) (lf 16712016103) (lf 16712016103)) (lf 3260711))) (node (node (node (lf 598033) (lf 3441009) (lf 598033) (lf 598033)) (node (lf 97318524477583) (lf 9297942734051098345516) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569923) (lf 1153042460416114702) (lf 14698569923) (lf 14698569923)) (node (lf 141303419363505) (lf 1153043562746331192) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879456911) (lf 16912449543) (lf 11879456911) (lf 11879456911)) (node (lf 66524279136297) (lf 1080981565829988406) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357895706) (lf 999920069864292372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 136905775456441)) (node (node (lf 14832378011) (lf 1080976069681348684) (lf 14832378011) (lf 14832378011)) (node (lf 1614019) (lf 1130522264463933472) (lf 1614019) (lf 1614019)) (node (lf 141302345490653) (lf 7010510433512864399392) (lf 141302345490653) (lf 141302345490653)) (lf 3162371)) (node (node (lf 11342766245) (lf 123156980039726) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 8191093036038052151308) (lf 112713566560397) (lf 112713566560397)) (node (lf 893003) (lf 1153022670817132582) (lf 893003) (lf 893003)) (lf 3277113)))) (node (node (node (node (lf 155655) (lf 3375437) (lf 155655) (lf 155655)) (node (lf 11611234467) (lf 126456320278586) (lf 11611234467) (lf 11611234467)) (node (lf 14966988943) (lf 1153043559793541132) (lf 14966988943) (lf 14966988943)) (node (lf 1941613) (lf 1153022671488221232) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 62125695672337) (lf 9150548925446248644652) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511405016791359471638) (lf 828750296124751892) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958547) (lf 8117504245614475083838) (lf 958547) (lf 958547))) (node (node (lf 1243006692703223812) (lf 963865986695086126) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9224227823600260169882) (lf 9298140900131284402234) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 7674593214670058078230) (lf 15101305051) (lf 15101305051)) (lf 68727329366109)) (node (node (lf 15100813465) (lf 1144031962157006934) (lf 15100813465) (lf 15100813465)) (node (lf 5436416071) (lf 138001460478012) (lf 5436416071) (lf 5436416071)) (node (lf 15906709701) (lf 990879885126238240) (lf 15906709701) (lf 15906709701)) (lf 3260687))) (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 131955757547606) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418129) (lf 7674566188674247294990) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906480301) (lf 1153035865627951152) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887797105876965343236) (lf 1089590) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8855234388183685070992) (lf 1116988373153005614) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798001593970114710) (lf 140748628738068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 1153040265822011472) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797333) (lf 117656670355510) (lf 2214797333) (lf 2214797333)) (node (lf 12819308705) (lf 8855446081551400173658) (lf 12819308705) (lf 12819308705)) (node (lf 69825364451415) (lf 1153025968278323222) (lf 69825364451415) (lf 69825364451415)) (lf 141304358953199)) (node (node (lf 774711505958748292) (lf 1117019160485757030) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14564335817) (lf 1130525565012131902) (lf 14564335817) (lf 14564335817)) (node (lf 1108016365787996358) (lf 8117540257918819696672) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3195163))) (node (node (node (lf 319495) (lf 3457383) (lf 319495) (lf 319495)) (node (lf 34637904994343) (lf 136354877866086) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728595) (lf 990869989521588238) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 8191237175415384080440) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140973581) (lf 15033475168) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796967) (lf 9298167915131978907694) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950553) (lf 17180360724) (lf 16711950553) (lf 16711950553)) (lf 16712130775)) (node (node (lf 1270046982567772170) (lf 1135009369605242938) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 13356277955) (lf 1130525562327777302) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 140747823611930) (lf 53332690018385) (lf 53332690018385)) (lf 17249067257)) (node (node (lf 1035923583015338118) (lf 119858310889516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 7674485122781442850828) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 1153025969217847332) (lf 136904835915977) (lf 136904835915977)) (lf 3457327))) (node (node (node (lf 1187975) (lf 3391859) (lf 1187975) (lf 1187975)) (node (lf 105015105904783) (lf 1144008871808253996) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832836805) (lf 747680004065902612) (lf 14832836805) (lf 14832836805)) (node (lf 132507057856689) (lf 140750239547452) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14026940557) (lf 17046683655) (lf 14026940557) (lf 14026940557)) (node (lf 11511308765289750265880) (lf 1117012562409111606) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610379350171) (lf 140753058463764) (lf 122610379350171) (lf 122610379350171)) (lf 141303956054201)) (node (node (lf 120957017735308) (lf 1135019265209892940) (lf 120957017735308) (lf 120957017735308)) (node (lf 1630279) (lf 1130531060557086752) (lf 1630279) (lf 1630279)) (node (lf 123710025113761) (lf 6789194540624220913696) (lf 123710025113761) (lf 123710025113761)) (lf 3514795)) (node (node (lf 11879653541) (lf 138550143057966) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 8191147079233580695564) (lf 121510062301325) (lf 121510062301325)) (node (lf 909355) (lf 7674701309857208188966) (lf 909355) (lf 909355)) (lf 3440955)))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 12550791339) (lf 139650460008506) (lf 12550791339) (lf 12550791339)) (node (lf 16040845511) (lf 792711602964168718) (lf 16040845511) (lf 16040845511)) (node (lf 8389501005) (lf 999895880608219184) (lf 8389501005) (lf 8389501005))) (node (node (lf 2885902347) (lf 3408255) (lf 2885902347) (lf 2885902347)) (node (lf 11879702701) (lf 9298140892434703007788) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881943) (lf 999887084514967572) (lf 122610110881943) (lf 122610110881943)) (node (lf 974899) (lf 1153042463637340222) (lf 974899) (lf 974899))) (node (node (lf 10256777027746147745798) (lf 981880382318559239) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8389107757) (lf 9298239979323086733370) (lf 8389107757) (lf 8389107757)) (node (lf 16980353243) (lf 1153018271696814102) (lf 16980353243) (lf 16980353243)) (lf 14020088513050138345532)) (node (node (lf 2886000675) (lf 1080983766262743130) (lf 2886000675) (lf 2886000675)) (node (lf 5973286981) (lf 138002668585020) (lf 5973286981) (lf 5973286981)) (node (lf 15839592644) (lf 1153025968949411872) (lf 15839592644) (lf 15839592644)) (lf 3195157))) (node (node (node (lf 1597603) (lf 3195229) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 123159932829786) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473473078722576) (lf 7674584203072756809742) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584210991) (lf 1153043562209460272) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758472331) (lf 12482723847) (lf 13758472331) (lf 13758472331)) (node (lf 3959873587) (lf 9297996778346138517550) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 990888681219162132) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523817079) (lf 8191345279398627213400) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972959257) (lf 123154228576310) (lf 5972959257) (lf 5972959257)) (node (lf 17248542881) (lf 76972458213388) (lf 17248542881) (lf 17248542881)) (node (lf 15101321431) (lf 1153040261929697302) (lf 15101321431) (lf 15101321431)) (lf 141304358887615)) (node (node (lf 56628540203047) (lf 1144046255673950320) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 1130524466708447312) (lf 1663051) (lf 1663051)) (node (lf 1108016365720617126) (lf 1153042461624074272) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3211553))) (node (node (node (lf 1368199) (lf 3309929) (lf 1368199) (lf 1368199)) (node (lf 34637770711055) (lf 138554572243056) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586579) (lf 1153029266276384782) (lf 6107586579) (lf 6107586579)) (node (lf 62129454063665) (lf 8117504242315940200504) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731789) (lf 16107044869) (lf 2214731789) (lf 2214731789)) (node (lf 31339772698647) (lf 1008908577555300406) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930377) (lf 999906875724562452) (lf 136904298930377) (lf 136904298930377)) (lf 2039929)) (node (node (lf 10404369013426299748362) (lf 1144016568389681159) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 945866985711370435) (lf 1130525562596212762) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 53332555800609) (lf 1153040262198132762) (lf 53332555800609) (lf 53332555800609)) (lf 17249050873)) (node (node (lf 3825541159) (lf 136350985551916) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 140746883760140) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145129) (lf 6789194543922755797030) (lf 16175145129) (lf 16175145129)) (lf 3260721))) (node (node (node (lf 1187973) (lf 3375481) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651750) (lf 8855274919476792344620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14765670596) (lf 936831191234035732) (lf 14765670596) (lf 14765670596)) (node (lf 141303419314385) (lf 990906273405468732) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7674638256168252850316) (lf 963864887183458348) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1531963) (lf 1135033558256894006) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 6125039690877872898070) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153058410315055288)) (node (node (lf 14765260940) (lf 981902375437156438) (lf 14765260940) (lf 14765260940)) (node (lf 98531217821732469624815622) (lf 1130525563401519142) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709622460577) (lf 8560081971703559094304) (lf 123709622460577) (lf 123709622460577)) (lf 3227913)) (node (node (lf 15637815465) (lf 14362001462) (lf 15637815465) (lf 15637815465)) (node (lf 8117504253868195217548) (lf 8117396131735627300876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 109412288176133264657432618) (lf 1153030367398641702) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 126457528238156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 999913480043151502) (lf 999877188910219278) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16980517101) (lf 1153025970023153712) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 11879702673) (lf 9371954890327439704108) (lf 11879702673) (lf 11879702673)) (node (lf 122609976533143) (lf 828752495148040212) (lf 122609976533143) (lf 122609976533143)) (node (lf 111830139851395718072385586) (lf 1153042464039993412) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963853893275631750) (lf 1116988374025961518) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705583) (lf 9298167931624653324364) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305037) (lf 8191183113528157863958) (lf 15101305037) (lf 15101305037)) (lf 140754468946140)) (node (node (lf 11476983971) (lf 1135026961791287386) (lf 11476983971) (lf 11476983971)) (node (lf 7047159881) (lf 122052435230780) (lf 7047159881) (lf 7047159881)) (node (lf 15839297700) (lf 7969885240535582031904) (lf 15839297700) (lf 15839297700)) (lf 3326229))) (node (node (node (lf 303109) (lf 3318163) (lf 303109) (lf 303109)) (node (lf 792728653582860428) (lf 138553095848026) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174948553) (lf 7674638246268285353998) (lf 16174948553) (lf 16174948553)) (node (lf 16175194343) (lf 999900278654730296) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758734477) (lf 13691314252) (lf 13758734477) (lf 13758734477)) (node (lf 4094107699) (lf 9371864819434403758126) (lf 4094107699) (lf 4094107699)) (node (lf 12691900407449987383320) (lf 936849882931986452) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8523800679) (lf 1153043565162250332) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877015) (lf 138547525812278) (lf 14563877015) (lf 14563877015)) (node (lf 17248428193) (lf 137999446966292) (lf 17248428193) (lf 17248428193)) (node (lf 140202699612375) (lf 1153049058022850582) (lf 140202699612375) (lf 140202699612375)) (lf 9445881521099734106334)) (node (node (lf 96218610196643) (lf 1144050653854679160) (lf 96218610196643) (lf 96218610196643)) (node (lf 13758980291) (lf 999917871176597592) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642281) (lf 8191147092427720228900) (lf 66528037642281) (lf 66528037642281)) (lf 3195173))) (node (node (node (lf 335879) (lf 3457387) (lf 335879) (lf 335879)) (node (lf 91277957943849737030778894) (lf 139654889193596) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728659) (lf 1153035863346249742) (lf 1728659) (lf 1728659)) (node (lf 13577312605488242360368) (lf 1153040264211398712) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5436088337) (lf 16644087928) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730988573316399126) (lf 1135019264605519926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398212635) (lf 1044949469739221012) (lf 51133398212635) (lf 51133398212635)) (lf 13872496543863466033208)) (node (node (lf 14698111115) (lf 981896878013235276) (lf 14698111115) (lf 14698111115)) (node (lf 1459208065340948484) (lf 87967574491168) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 12986944728738600517664) (lf 738678303845810208) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 17249018097)) (node (node (lf 7046766629) (lf 102266258800686) (lf 7046766629) (lf 7046766629)) (node (lf 100344827885064449117683724) (lf 7674566187574735667212) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803241) (lf 828753594928267302) (lf 136905372803241) (lf 136905372803241)) (lf 3424567))) (node (node (node (lf 1253521) (lf 3473785) (lf 1253521) (lf 1253521)) (node (lf 8781505959233624260750) (lf 8265060173910305767468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587159) (lf 140747554865172) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445818464107210014928) (lf 999917870841004092) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1812127763) (lf 1008900883457245228) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124557991190806554) (lf 1144052852273938486) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810525) (lf 7674566193072293806102) (lf 1810525) (lf 1810525)) (lf 1040507)) (node (node (lf 158336117121048) (lf 1035945571099918422) (lf 158336117121048) (lf 158336117121048)) (node (lf 15503794375) (lf 1130525564072607792) (lf 15503794375) (lf 15503794375)) (node (lf 8302034753247350751392) (lf 7674674284960909033504) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178765)) (node (node (lf 3154485291) (lf 16107044918) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 140746884087820) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941675) (lf 1153042462026727462) (lf 1941675) (lf 1941675)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (node (lf 3959775267) (lf 117660227125306) (lf 3959775267) (lf 3959775267)) (node (lf 16040730823) (lf 1153035863212032012) (lf 16040730823) (lf 16040730823)) (node (lf 2056363) (lf 8117396151526836600880) (lf 2056363) (lf 2056363))) (node (node (lf 1646761) (lf 3416479) (lf 1646761) (lf 1646761)) (node (lf 62125695688745) (lf 8265105209906579554348) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232641372183) (lf 738678302235164692) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818463007429755056) (lf 140752387293244) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14161207443) (lf 1135001673023848492) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078618) (lf 9298122885732774887482) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1567305453124927564) (lf 738672806287671318) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 2056411)) (node (node (lf 1319057) (lf 1135024762768031830) (lf 1319057) (lf 1319057)) (node (lf 8486466154191170060422) (lf 1130525564609478712) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843875) (lf 855771894291857440) (lf 843875) (lf 843875)) (lf 3162383))) (node (node (node (lf 1204359) (lf 3342681) (lf 1204359) (lf 1204359)) (node (lf 33538393350157) (lf 119861129461846) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712209) (lf 1153006176531857422) (lf 1712209) (lf 1712209)) (node (lf 1941677) (lf 8117504237917893689392) (lf 1941677) (lf 1941677))) (node (node (lf 13624369291) (lf 11678031918) (lf 13624369291) (lf 13624369291)) (node (lf 16174686381) (lf 963865983540707374) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571222) (lf 792724797103849492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056371) (lf 1153043563685855302) (lf 2056371) (lf 2056371))) (node (node (lf 2214797335) (lf 102263507337270) (lf 2214797335) (lf 2214797335)) (node (lf 140200551866543) (lf 9298167937122211463254) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690034775) (lf 7674701301061115166742) (lf 53332690034775) (lf 53332690034775)) (lf 14093884496544902398014)) (node (node (lf 11342749859) (lf 1135030260460388448) (lf 11342749859) (lf 11342749859)) (node (lf 14027399365) (lf 1130517868430622782) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563297027211302) (lf 8191291205416773091360) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3293463))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 138553498501216) (lf 1433647) (lf 1433647)) (node (lf 132506252353737) (lf 1153022669206519822) (lf 132506252353737) (lf 132506252353737)) (node (lf 1958119) (lf 1153025970560024632) (lf 1958119) (lf 1958119))) (node (node (lf 11745239183) (lf 14630821978) (lf 11745239183) (lf 11745239183)) (node (lf 11363716799950966112292) (lf 8486484154289517969454) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 136903762043081) (lf 104457765879828) (lf 136903762043081) (lf 136903762043081)) (lf 7986667575)) (node (node (lf 1269787) (lf 1008908580038639674) (lf 1269787) (lf 1269787)) (node (lf 140749837828256) (lf 1130491477466808342) (lf 140749837828256) (lf 140749837828256)) (node (lf 53332690051161) (lf 1153018271965249562) (lf 53332690051161) (lf 53332690051161)) (lf 17249067261)) (node (node (lf 8486285992611741450374) (lf 102266124582956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663115) (lf 1130531064717836382) (lf 1663115) (lf 1663115)) (node (lf 15638257865) (lf 936838887815741476) (lf 15638257865) (lf 15638257865)) (lf 3309863))) (node (node (node (lf 335897) (lf 3457393) (lf 335897) (lf 335897)) (node (lf 105015240155279) (lf 9371729710346070769708) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 1153043559927758862) (lf 14698569875) (lf 14698569875)) (node (lf 132507191877809) (lf 1153049060304551992) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940559) (lf 16912539772) (lf 14026940559) (lf 14026940559)) (node (lf 66524279136281) (lf 1117010363385823286) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584816600607743361050) (lf 140752253059092) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 136905775325369)) (node (node (lf 14832328845) (lf 1080976069815566412) (lf 14832328845) (lf 14832328845)) (node (lf 13758963909) (lf 990879885596262432) (lf 13758963909) (lf 13758963909)) (node (lf 123710025179345) (lf 7674593220167616217120) (lf 123710025179345) (lf 123710025179345)) (lf 3195139)) (node (node (lf 11879653543) (lf 126455514972206) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301381) (lf 1153011673955860492) (lf 121510062301381) (lf 121510062301381)) (node (lf 892971) (lf 855775192826740774) (lf 892971) (lf 892971)) (lf 3309881)))) (node (node (node (node (lf 548871) (lf 3457357) (lf 548871) (lf 548871)) (node (lf 12550774955) (lf 131953878499386) (lf 12550774955) (lf 12550774955)) (node (lf 16040730767) (lf 1153049057351761932) (lf 16040730767) (lf 16040730767)) (node (lf 8389533805) (lf 855780690384879664) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812045835) (lf 3539325) (lf 1812045835) (lf 1812045835)) (node (lf 11215841098488869093392) (lf 9371909854331165917228) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110882003) (lf 87964957016084) (lf 122610110882003) (lf 122610110882003)) (node (lf 958515) (lf 1153035866567475262) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 963865986829303854) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 8855446063959214129210) (lf 4094124077) (lf 4094124077)) (node (lf 14832853197) (lf 8117315072439892623382) (lf 14832853197) (lf 14832853197)) (lf 14020088513050675347548)) (node (node (lf 15100813457) (lf 1008926172224684122) (lf 15100813457) (lf 15100813457)) (node (lf 5973286983) (lf 107758783856700) (lf 5973286983) (lf 5973286983)) (node (lf 15906709669) (lf 999887084515196960) (lf 15906709669) (lf 15906709669)) (lf 3293455))) (node (node (node (lf 1597579) (lf 3473755) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 136353804124246) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 8191075022739054264334) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 1153040263674527792) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270329483268) (lf 442375) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466419) (lf 1135002771930923054) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 828759092217905172) (lf 1777753) (lf 1777753)) (node (lf 991349) (lf 8191345275000580702288) (lf 991349) (lf 991349))) (node (node (lf 3825410069) (lf 117656804573238) (lf 3825410069) (lf 3825410069)) (node (lf 17248542905) (lf 9298167939321234718810) (lf 17248542905) (lf 17248542905)) (node (lf 1576329145255452762) (lf 1153030366324899862) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 141304358953183)) (node (node (lf 1368103) (lf 1135033558995271782) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 140750239850558) (lf 15638077641) (lf 15638077641)) (node (lf 1108016365787996326) (lf 8191327234213792120864) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3244315))) (node (node (node (lf 581639) (lf 3178857) (lf 581639) (lf 581639)) (node (lf 26941189316623) (lf 138553901154406) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 140747018305550) (lf 6107619411) (lf 6107619411)) (node (lf 1958063) (lf 1153029269094957112) (lf 1958063) (lf 1958063))) (node (node (lf 2214731791) (lf 15033491552) (lf 2214731791) (lf 2214731791)) (node (lf 31339772796951) (lf 9371954891426951331886) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101272217) (lf 999903577189629972) (lf 15101272217) (lf 15101272217)) (lf 17114783975)) (node (node (lf 1270064574753816586) (lf 1135009369739460666) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 13624713411) (lf 84669039607834) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 8191210137324945391642) (lf 53332690018337) (lf 53332690018337)) (lf 141304358904033)) (node (node (lf 1384489) (lf 123156845821996) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 1152999579327774732) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915945) (lf 1153030367264423972) (lf 136904835915945) (lf 136904835915945)) (lf 3178801))) (node (node (node (lf 1253511) (lf 3424627) (lf 1253511) (lf 1253511)) (node (lf 105015105872015) (lf 7527109346167288709164) (lf 105015105872015) (lf 105015105872015)) (node (lf 120960776290500) (lf 828744798566531092) (lf 120960776290500) (lf 120960776290500)) (node (lf 141303419347153) (lf 140750642249788) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11879587985) (lf 17046757502) (lf 11879587985) (lf 11879587985)) (node (lf 16711622825) (lf 1135030259721961526) (lf 16711622825) (lf 16711622825)) (node (lf 122610245066907) (lf 6493947550754970746902) (lf 122610245066907) (lf 122610245066907)) (lf 136904835801273)) (node (node (lf 14765260954) (lf 1135019265344110668) (lf 14765260954) (lf 14765260954)) (node (lf 56630687899719) (lf 140754333990944) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345490593) (lf 792721499374354464) (lf 141302345490593) (lf 141302345490593)) (lf 3383707)) (node (node (lf 12416524453) (lf 139649654702126) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323533) (lf 1153018271025725452) (lf 130306155323533) (lf 130306155323533)) (node (lf 811083) (lf 8117423167627042734118) (lf 811083) (lf 811083)) (lf 3473723)))) (node (node (node (node (lf 286739) (lf 3424599) (lf 286739) (lf 286739)) (node (lf 11745452171) (lf 117661435084876) (lf 11745452171) (lf 11745452171)) (node (lf 14966907023) (lf 828740400520003598) (lf 14966907023) (lf 14966907023)) (node (lf 8389500973) (lf 140749300006960) (lf 8389500973) (lf 8389500973))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 97318524526737) (lf 9371927868729675431980) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311441649815) (lf 1044923081459761172) (lf 119311441649815) (lf 119311441649815)) (node (lf 811091) (lf 1153043563148984382) (lf 811091) (lf 811091))) (node (node (lf 84023517546404981246148614) (lf 981880385338818606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 9372026955618059157562) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 828744798835245078) (lf 15101305037) (lf 15101305037)) (lf 114852565098911132447113276)) (node (node (lf 11208532131) (lf 1080983766396960858) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 118753900298300) (lf 7047028805) (lf 7047028805)) (node (lf 15839592612) (lf 7674728328156437577760) (lf 15839592612) (lf 15839592612)) (lf 3227925))) (node (node (node (lf 7158066364012550996100) (lf 3342685) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 126458467762266) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206733) (lf 1153011674090078222) (lf 15101206733) (lf 15101206733)) (node (lf 8523735143) (lf 1153049059767681072) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552835723) (lf 12483354682) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550824099) (lf 8043699246124900122670) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769369) (lf 999895880608120852) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147495) (lf 1153042465382170712) (lf 8121147495) (lf 8121147495))) (node (node (lf 5973155865) (lf 131950321729590) (lf 5973155865) (lf 5973155865)) (node (lf 12416589985) (lf 1130517865075179532) (lf 12416589985) (lf 12416589985)) (node (lf 140202833862871) (lf 8191345243114743496726) (lf 140202833862871) (lf 140202833862871)) (lf 141304358756543)) (node (node (lf 88858040197222780681601030) (lf 1135043454465704056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107537483) (lf 1130525566220091472) (lf 6107537483) (lf 6107537483)) (node (lf 1908841) (lf 1153043561135718432) (lf 1908841) (lf 1908841)) (lf 3244321))) (node (node (node (lf 1630343) (lf 3342697) (lf 1630343) (lf 1630343)) (node (lf 61026049777679) (lf 139654083887216) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761491) (lf 1153030365788028942) (lf 1761491) (lf 1761491)) (node (lf 13577312605488510992464) (lf 8191291218610912624696) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473613) (lf 16107217008) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1135009369000722486) (lf 34638307581975) (lf 34638307581975)) (node (lf 9150593986187843141784) (lf 1044942872669356052) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 66527500640313)) (node (node (lf 12550627475) (lf 963882479369502796) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 140754333941786) (lf 1613893) (lf 1613893)) (node (lf 53332555735073) (lf 1153049058291286042) (lf 53332555735073) (lf 53332555735073)) (lf 17249050865)) (node (node (lf 7046766631) (lf 138550008840236) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140365) (lf 6051207673089068548108) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712016073) (lf 8117360117232259432486) (lf 16712016073) (lf 16712016073)) (lf 3309873))) (node (node (node (lf 1253509) (lf 3408249) (lf 1253509) (lf 1253509)) (node (lf 8781442908838841073806) (lf 9150422824656682041388) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14765719748) (lf 972859988789870612) (lf 14765719748) (lf 14765719748)) (node (lf 141303419314353) (lf 999913472794427452) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1204243) (lf 963864887317676076) (lf 1204243) (lf 1204243)) (node (lf 34638710399003) (lf 1144040757645852726) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956933029609626) (lf 6493974572352735019030) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1121531562716496056)) (node (node (lf 1318945) (lf 981902375571374166) (lf 1318945) (lf 1318945)) (node (lf 12027736550504451858438) (lf 140748629237798) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 141302345441441) (lf 1153018272367902752) (lf 141302345441441) (lf 141302345441441)) (lf 3260681)) (node (node (lf 15637881001) (lf 14630469686) (lf 15637881001) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 8191183108030599725068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958125) (lf 8117504232420335550502) (lf 1958125) (lf 1958125)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 131955086458956) (lf 1417261) (lf 1417261)) (node (lf 1071971074081079438) (lf 140747017977870) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175177933) (lf 7674728336952530599984) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403045515) (lf 117656804573189) (lf 10403045515) (lf 10403045515)) (node (lf 16174686383) (lf 9298239971626505338924) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068439) (lf 882795691481792532) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056439) (lf 1153049061109858372) (lf 2056439) (lf 2056439))) (node (node (lf 117657945956486) (lf 1116988374160179246) (lf 117657945956486) (lf 117657945956486)) (node (lf 69823216672815) (lf 9298276018015710412876) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810637) (lf 1153022669743390742) (lf 1810637) (lf 1810637)) (lf 139105000063196)) (node (node (lf 12013854883) (lf 1135026961925505114) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 138003608223804) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 8560181050895361425440) (lf 1892455) (lf 1892455)) (lf 3162391))) (node (node (node (lf 565253) (lf 3375457) (lf 565253) (lf 565253)) (node (lf 1062946280693907620) (lf 139652607492186) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16175079633) (lf 8117360104038119899150) (lf 16175079633) (lf 16175079633)) (node (lf 17114734831) (lf 140749836877880) (lf 17114734831) (lf 17114734831))) (node (node (lf 7527046280383705464964) (lf 14362001413) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094107685) (lf 8043744282121173909550) (lf 4094107685) (lf 4094107685)) (node (lf 15101272279) (lf 990893079265738772) (lf 15101272279) (lf 15101272279)) (node (lf 8523800663) (lf 1153049062720471132) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416458905) (lf 139646903238710) (lf 12416458905) (lf 12416458905)) (node (lf 104465954111648) (lf 6644269076) (lf 104465954111648) (lf 104465954111648)) (node (lf 17114587355) (lf 6493974574551758274586) (lf 17114587355) (lf 17114587355)) (lf 9445881521099734106302)) (node (node (lf 127004935774371) (lf 1144052852743716988) (lf 127004935774371) (lf 127004935774371)) (node (lf 14698520779) (lf 1130525566756962392) (lf 14698520779) (lf 14698520779)) (node (lf 13282160193960348811304) (lf 1153018272636338212) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3309861))) (node (node (node (lf 598023) (lf 3285391) (lf 598023) (lf 598023)) (node (lf 97318524510375) (lf 783720896786710572) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698602707) (lf 8560262105793049591822) (lf 14698602707) (lf 14698602707)) (node (lf 13577312604388730732592) (lf 8191345261806441168952) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436219409) (lf 16644104312) (lf 5436219409) (lf 5436219409)) (node (lf 1515577) (lf 981902372551442486) (lf 1515577) (lf 1515577)) (node (lf 50033349713947) (lf 140751447654420) (lf 50033349713947) (lf 50033349713947)) (lf 141303956299993)) (node (node (lf 14698373275) (lf 1008918475643289676) (lf 14698373275) (lf 14698373275)) (node (lf 13490495683) (lf 137999447195680) (lf 13490495683) (lf 13490495683)) (node (lf 12986944728738600452128) (lf 8560027928508030550048) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 17249018081)) (node (node (lf 3825606697) (lf 112161863598126) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939109294114947084) (lf 1153009474932572172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579047833768) (lf 7674674288259443916838) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473719))) (node (node (node (lf 1384593) (lf 3187075) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 8855355984270085161004) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 792718200033984532) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445818464107210014896) (lf 140751984590908) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5570224147) (lf 1008900883591462956) (lf 5570224147) (lf 5570224147)) (node (lf 105015911276715) (lf 9298077849736501100602) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332555817037) (lf 7969714098252183502870) (lf 53332555817037) (lf 53332555817037)) (lf 1007707)) (node (node (lf 158336117121040) (lf 1080981567239487574) (lf 158336117121040) (lf 158336117121040)) (node (lf 14430036163) (lf 140754334122032) (lf 14430036163) (lf 14430036163)) (node (lf 9445746397716005191840) (lf 7969822190140798730272) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195149)) (node (node (lf 3959791659) (lf 16643981366) (lf 3959791659) (lf 3959791659)) (node (lf 14027415751) (lf 8191210129628363997196) (lf 14027415751) (lf 14027415751)) (node (lf 2056431) (lf 1153043561538371622) (lf 2056431) (lf 2056431)) (lf 3260741))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 3959775243) (lf 119859250413626) (lf 3959775243) (lf 3959775243)) (node (lf 14027382927) (lf 1153040261258608652) (lf 14027382927) (lf 14027382927)) (node (lf 1663147) (lf 8191183127821809025072) (lf 1663147) (lf 1663147))) (node (node (lf 7379454317793767374980) (lf 3441021) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 62125695688721) (lf 8486466138791496826924) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038939215151174) (lf 747685501624123412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974965) (lf 140753058463804) (lf 974965) (lf 974965))) (node (node (lf 12013756563) (lf 1144008872278605868) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998013082) (lf 8265123232001670463546) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1567320846489067596) (lf 1153011674626949142) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 2056379)) (node (node (lf 15100813457) (lf 1135024762902249558) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 140749837197368) (lf 1646665) (lf 1646665)) (node (lf 811075) (lf 936836688792485920) (lf 811075) (lf 811075)) (lf 3211535))) (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 123159664394326) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418185) (lf 6493974567954688507918) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980484301) (lf 8191291214212866113584) (lf 16980484301) (lf 16980484301))) (node (node (lf 1155085) (lf 11678048302) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 981880382318624814) (lf 16174686377) (lf 16174686377)) (node (lf 9076770979996205891734) (lf 828753594659684372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1728691) (lf 8117540284307098763344) (lf 1728691) (lf 1728691))) (node (node (lf 3825410071) (lf 112159112134710) (lf 3825410071) (lf 3825410071)) (node (lf 139650796044462) (lf 8855473100950141190230) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825498701915) (lf 8117423158830949711894) (lf 69825498701915) (lf 69825498701915)) (lf 14093884496544365527102)) (node (node (lf 11611185315) (lf 1144037459580928096) (lf 11611185315) (lf 11611185315)) (node (lf 14564270277) (lf 1130522266477199422) (lf 14564270277) (lf 14564270277)) (node (lf 128108608413863) (lf 8560226086891635212320) (lf 128108608413863) (lf 128108608413863)) (lf 3326231))) (node (node (node (lf 122887) (lf 3359079) (lf 122887) (lf 122887)) (node (lf 26941189349415) (lf 139653010145376) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353681) (lf 855761998687207438) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911023) (lf 7674728341350577111096) (lf 16040911023) (lf 16040911023))) (node (node (lf 783705509597364358) (lf 14630469639) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11363716799950966112276) (lf 9150566940944269787182) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 136903762043033) (lf 114354578489364) (lf 136903762043033) (lf 136903762043033)) (lf 17114800375)) (node (node (lf 50031738707987) (lf 1008908580172857402) (lf 50031738707987) (lf 50031738707987)) (node (lf 4765294659) (lf 82470016352278) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051153) (lf 8191183115727181119514) (lf 53332690051153) (lf 53332690051153)) (lf 141304358969585)) (node (node (lf 1035920284480454790) (lf 112161729380396) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504387) (lf 140754334498910) (lf 14698504387) (lf 14698504387)) (node (lf 15638257833) (lf 999889283538452516) (lf 15638257833) (lf 15638257833)) (lf 3326247))) (node (node (node (lf 598057) (lf 3482023) (lf 598057) (lf 598057)) (node (lf 131403519221903) (lf 837764092583657516) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832836819) (lf 1153049057485979662) (lf 14832836819) (lf 14832836819)) (node (lf 141303419347177) (lf 936853181466918972) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10805715085) (lf 17046683653) (lf 10805715085) (lf 10805715085)) (node (lf 8120639529) (lf 1135024762163740726) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825607806998102042) (lf 1044957166320730132) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 141303956185305)) (node (node (lf 14832377997) (lf 1117004866700378188) (lf 14832377997) (lf 14832377997)) (node (lf 1646789) (lf 1130524463487221792) (lf 1646789) (lf 1646789)) (node (lf 141302345490649) (lf 8560036935707285307424) (lf 141302345490649) (lf 141302345490649)) (lf 3260675)) (node (node (lf 12416524455) (lf 131953073193006) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323589) (lf 1153012773467504652) (lf 130306155323589) (lf 130306155323589)) (node (lf 909411) (lf 990883183661121574) (lf 909411) (lf 909411)) (lf 3359035)))) (node (node (node (node (lf 155659) (lf 3211601) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 136351925076026) (lf 11611234443) (lf 11611234443)) (node (lf 14966939847) (lf 720654007852498958) (lf 14966939847) (lf 14966939847)) (node (lf 7584194637) (lf 882802288551755824) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812062219) (lf 3359103) (lf 1812062219) (lf 1812062219)) (node (lf 11216124826914795094032) (lf 8265123224305089069100) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881991) (lf 936836688792256532) (lf 122610110881991) (lf 122610110881991)) (node (lf 974947) (lf 8117540274411494113342) (lf 974947) (lf 974947))) (node (node (lf 47832447000599) (lf 981880382318559237) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107771) (lf 9298167921729048674362) (lf 8389107771) (lf 8389107771)) (node (lf 1810651) (lf 1153012774138593302) (lf 1810651) (lf 1810651)) (lf 14020088513050675347516)) (node (node (lf 1335331) (lf 1008926172358901850) (lf 1335331) (lf 1335331)) (node (lf 7047028807) (lf 108858295500860) (lf 7047028807) (lf 7047028807)) (node (lf 15637979301) (lf 140748226265120) (lf 15637979301) (lf 15637979301)) (lf 3326223))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 138552827412566) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632368042000) (lf 8560009904213916385294) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7584211047) (lf 8191345257408394657840) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940491) (lf 1105974) (lf 9731940491) (lf 9731940491)) (node (lf 450611) (lf 1144009971319881774) (lf 450611) (lf 450611)) (node (lf 53332287348809) (lf 882802288551657492) (lf 53332287348809) (lf 53332287348809)) (node (lf 1024117) (lf 1153042464845299792) (lf 1024117) (lf 1024117))) (node (node (lf 5972893717) (lf 119855693643830) (lf 5972893717) (lf 5972893717)) (node (lf 12819243169) (lf 9372081019704308629600) (lf 12819243169) (lf 12819243169)) (node (lf 15101321435) (lf 8117504223624242528278) (lf 15101321435) (lf 15101321435)) (lf 141304358953151)) (node (node (lf 30239724216359) (lf 1135039056419192944) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638143177) (lf 140754334236734) (lf 15638143177) (lf 15638143177)) (node (lf 1071984270166769830) (lf 1153040262600785952) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3277083))) (node (node (node (lf 1171591) (lf 3211625) (lf 1171591) (lf 1171591)) (node (lf 34637904994319) (lf 139653412798566) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839151171) (lf 8117423154432903200782) (lf 5839151171) (lf 5839151171)) (node (lf 1974385) (lf 1153030368606601272) (lf 1974385) (lf 1974385))) (node (node (lf 3288473615) (lf 15436128358) (lf 3288473615) (lf 3288473615)) (node (lf 34638441930791) (lf 9298194936729743179822) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711885001) (lf 140750239547412) (lf 16711885001) (lf 16711885001)) (lf 17114783959)) (node (node (lf 1270064576834265106) (lf 1144016568389681157) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 13624729795) (lf 1130517866014703642) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 1153025968546758682) (lf 53332689952801) (lf 53332689952801)) (lf 17249067249)) (node (node (lf 2751782949) (lf 126455380754476) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 738667307118788620) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712081641) (lf 1153035864822644772) (lf 16712081641) (lf 16712081641)) (lf 3211569))) (node (node (node (lf 1384583) (lf 3473779) (lf 1384583) (lf 1384583)) (node (lf 131404458746023) (lf 8043618180232095678508) (lf 131404458746023) (lf 131404458746023)) (node (lf 14765719762) (lf 82467398795284) (lf 14765719762) (lf 14765719762)) (node (lf 141303419347121) (lf 140750776483900) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14027071633) (lf 918828890909671468) (lf 14027071633) (lf 14027071633)) (node (lf 16711622809) (lf 1144037459110920246) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 7674539171474529533974) (lf 122610245001371) (lf 122610245001371)) (lf 1153058410315186392)) (node (node (lf 120957017735308) (lf 1144026464464650316) (lf 120957017735308) (lf 120957017735308)) (node (lf 12027664485213765386246) (lf 90166597746724) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123709890961617) (lf 7674638256163890004000) (lf 123709890961617) (lf 123709890961617)) (lf 3178761)) (node (node (lf 15637749925) (lf 12482723894) (lf 15637749925) (lf 15637749925)) (node (lf 130305886822541) (lf 7231952416195958210572) (lf 130305886822541) (lf 130305886822541)) (node (lf 811051) (lf 8191210143922015158310) (lf 811051) (lf 811051)) (lf 3506491)))) (node (node (node (node (lf 548883) (lf 3473751) (lf 548883) (lf 548883)) (node (lf 12550758563) (lf 119860458373196) (lf 12550758563) (lf 12550758563)) (node (lf 16040845455) (lf 882783596853755918) (lf 16040845455) (lf 16040845455)) (node (lf 7315497005) (lf 8117423173124600873008) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (node (lf 132503030849709) (lf 8855446056262632734764) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804250415255) (lf 140748226035732) (lf 135804250415255) (lf 135804250415255)) (node (lf 811059) (lf 1153049060707205182) (lf 811059) (lf 811059))) (node (node (lf 10256777044238889312262) (lf 1008901982968873006) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638576148527) (lf 9298276008120105762874) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980386013) (lf 7674674279463350894614) (lf 16980386013) (lf 16980386013)) (lf 1153060609606910172)) (node (node (lf 11476967587) (lf 1117012563281772634) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 138003205521468) (lf 5973352521) (lf 5973352521)) (node (lf 129757942939812) (lf 8560172043696106668064) (lf 129757942939812) (lf 129757942939812)) (lf 3277077))) (node (node (node (lf 106501) (lf 3162463) (lf 106501) (lf 106501)) (node (lf 130304007577741) (lf 131956025983066) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948557) (lf 8117315068041846112270) (lf 16174948557) (lf 16174948557)) (node (lf 7449927727) (lf 855785088431390776) (lf 7449927727) (lf 7449927727))) (node (node (lf 11611021453) (lf 13690830853) (lf 11611021453) (lf 11611021453)) (node (lf 12550824083) (lf 8265060175009817395246) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210438467608) (lf 140749299908628) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121147479) (lf 1153043564893814872) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780631) (lf 136348502523958) (lf 10805780631) (lf 10805780631)) (node (lf 17248493745) (lf 78071969841166) (lf 17248493745) (lf 17248493745)) (node (lf 17114603743) (lf 1153042460952985622) (lf 17114603743) (lf 17114603743)) (lf 140204310257855)) (node (node (lf 88859811084653856798556166) (lf 1135043454599921784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107521091) (lf 140751447810128) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642343) (lf 1153049058693939232) (lf 66528037642343) (lf 66528037642343)) (lf 3277089))) (node (node (node (lf 139271) (lf 3359083) (lf 139271) (lf 139271)) (node (lf 91277957943850287122169894) (lf 138555109113976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1794259) (lf 8117504219226196017166) (lf 1794259) (lf 1794259)) (node (lf 13577312605488510992432) (lf 1153035866164822072) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957261) (lf 16107044871) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 1144016568389681206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 140750642249748) (lf 1794139) (lf 1794139)) (lf 13872496543863466164312)) (node (node (lf 14698111123) (lf 963882479503720524) (lf 14698111123) (lf 14698111123)) (node (lf 11953832472922519257092) (lf 1130500274231050272) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332287299617) (lf 6493992592248802672672) (lf 53332287299617) (lf 53332287299617)) (lf 17249050849)) (node (node (lf 3288670245) (lf 139649520484396) (lf 3288670245) (lf 3288670245)) (node (lf 51132458639373) (lf 1153003977374351372) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712016041) (lf 8560081975002093977638) (lf 16712016041) (lf 16712016041)) (lf 3424565))) (node (node (node (lf 1384581) (lf 3424633) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651726) (lf 9371783753541599313964) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 990874387567788052) (lf 1761367) (lf 1761367)) (node (lf 132506789224625) (lf 140751447654460) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1543675923) (lf 981879285692973100) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665770) (lf 1135039055815114806) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224362949183415074970) (lf 6789122477532624715798) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1153058409375531192)) (node (node (lf 158331889188880) (lf 1008923973201428566) (lf 158331889188880) (lf 158331889188880)) (node (lf 12027736550504384708614) (lf 96763667513392) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 141302345375905) (lf 828750296393383968) (lf 141302345375905) (lf 141302345375905)) (lf 3293449)) (node (node (lf 8560118009301034123428) (lf 15033172022) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854109071898132620) (lf 1153022669072302092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056429) (lf 1153035864956862502) (lf 2056429) (lf 2056429)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 136353133035596) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978771065159822) (lf 6124994650483552600078) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175177901) (lf 8560172052492199690288) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476787339) (lf 11543814188) (lf 11476787339) (lf 11476787339)) (node (lf 132503030849681) (lf 9298276000423524368428) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804116066455) (lf 936838887815544852) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023635) (lf 1153035867104346182) (lf 2023635) (lf 2023635))) (node (node (lf 117657878806662) (lf 1135002772669693998) (lf 117657878806662) (lf 117657878806662)) (node (lf 12819325103) (lf 9372081008709192351820) (lf 12819325103) (lf 12819325103)) (node (lf 2072797) (lf 855766396733718550) (lf 2072797) (lf 2072797)) (lf 2089087)) (node (node (lf 12013887651) (lf 1144034161046044762) (lf 12013887651) (lf 12013887651)) (node (lf 14027399367) (lf 127550328954940) (lf 14027399367) (lf 14027399367)) (node (lf 57731273252903) (lf 1153030366995988512) (lf 57731273252903) (lf 57731273252903)) (lf 3211543))) (node (node (node (lf 1155205) (lf 3408225) (lf 1155205) (lf 1155205)) (node (lf 1062946280693907596) (lf 126458870415456) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101206673) (lf 1153018271159943182) (lf 15101206673) (lf 15101206673)) (node (lf 1974511) (lf 7674701319752812838968) (lf 1974511) (lf 1974511))) (node (node (lf 1215980696489771014) (lf 14362386518) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 4094107669) (lf 8486466139891008454702) (lf 4094107669) (lf 4094107669)) (node (lf 14564384969) (lf 999900278654697492) (lf 14564384969) (lf 14564384969)) (node (lf 8523800631) (lf 1153049062854688862) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563942553) (lf 918836587625283642) (lf 14563942553) (lf 14563942553)) (node (lf 140750240546992) (lf 138002668584980) (lf 140750240546992) (lf 140750240546992)) (node (lf 17114587351) (lf 1153009475872096282) (lf 17114587351) (lf 17114587351)) (lf 9445881521099733975230)) (node (node (lf 127005338443943) (lf 1144052852877934716) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 140754334449752) (lf 13758980235) (lf 13758980235)) (node (lf 13282196222757367775272) (lf 7010591500505180471332) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3162407))) (node (node (node (lf 204817) (lf 3375473) (lf 204817) (lf 204817)) (node (lf 97318524510351) (lf 6862972516317008347180) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134467) (lf 1153040261392826382) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074417) (lf 1153042463234687032) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9731956877) (lf 16912449541) (lf 9731956877) (lf 9731956877)) (node (lf 3825655833) (lf 1008923970718318646) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357961290) (lf 999917870841004052) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 141303956299961)) (node (node (lf 981886983751221386) (lf 1008918475777507404) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13758931139) (lf 1130511269347491872) (lf 13758931139) (lf 13758931139)) (node (lf 12986944728738332016672) (lf 6494001599448057430048) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 17248952545)) (node (node (lf 7046832169) (lf 117659421818926) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939107644646129676) (lf 7231862344203410636812) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909421) (lf 8117396146029278461990) (lf 909421) (lf 909421)) (lf 3178809))) (node (node (node (lf 1646737) (lf 3219847) (lf 1646737) (lf 1646737)) (node (lf 26941189365801) (lf 9298077842039919706156) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232775720983) (lf 936833390257324052) (lf 52232775720983) (lf 52232775720983)) (node (lf 8892402629997261095088) (lf 999920069864292412) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3422773267) (lf 1080958477495304236) (lf 3422773267) (lf 3422773267)) (node (lf 105015911276699) (lf 8043744288718243676218) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725987057755) (lf 8560009908611962896406) (lf 68725987057755) (lf 68725987057755)) (lf 1007675)) (node (node (lf 1297089471455625232) (lf 1080981567373705302) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15503777987) (lf 101161714024504) (lf 15503777987) (lf 15503777987)) (node (lf 9445746397716005126304) (lf 8191183119025716002848) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244301)) (node (node (lf 3154468899) (lf 16912449590) (lf 3154468899) (lf 3154468899)) (node (lf 14966989003) (lf 1153025967607234572) (lf 14966989003) (lf 14966989003)) (node (lf 1958091) (lf 1153049059096592422) (lf 1958091) (lf 1958091)) (lf 3342661))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 90119) (lf 90119)) (node (lf 11745468587) (lf 123157785346106) (lf 11745468587) (lf 11745468587)) (node (lf 16040845521) (lf 1153042460281896972) (lf 16040845521) (lf 16040845521)) (node (lf 1126030764565676202) (lf 8560118009296671146032) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 62125695672361) (lf 8855401020266358947884) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151126) (lf 792721498568917012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958563) (lf 1153030369009254462) (lf 958563) (lf 958563))) (node (node (lf 14161240211) (lf 918829990421299246) (lf 14161240211) (lf 14161240211)) (node (lf 1126002723126591642) (lf 8855419042361449857082) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305051) (lf 747680005542428694) (lf 15101305051) (lf 15101305051)) (lf 2072701)) (node (node (lf 1843361) (lf 1144031962022789206) (lf 1843361) (lf 1843361)) (node (lf 4899528773) (lf 140754334187576) (lf 4899528773) (lf 4899528773)) (node (lf 811043) (lf 972865486348320800) (lf 811043) (lf 811043)) (lf 3244303))) (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 126458199326806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192781) (lf 6789122473134578204686) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484269) (lf 8560226095687728234544) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652990688889487364) (lf 442373) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686353) (lf 1008901980485500974) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061472918) (lf 855775192826560532) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 137455463973042) (lf 8191327260602071187536) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 5972893719) (lf 112159246352438) (lf 5972893719) (lf 5972893719)) (node (lf 12819308721) (lf 9298194958719975735382) (lf 12819308721) (lf 12819308721)) (node (lf 69825498701911) (lf 8191210135125922136086) (lf 69825498701911) (lf 69825498701911)) (lf 115457101795695841518534718)) (node (node (lf 11611218085) (lf 1144037459715145824) (lf 11611218085) (lf 11611218085)) (node (lf 15638012101) (lf 1130524465500487742) (lf 15638012101) (lf 15638012101)) (node (lf 135805189808295) (lf 1153035864554209312) (lf 135805189808295) (lf 135805189808295)) (lf 3162395))) (node (node (node (lf 188423) (lf 3424615) (lf 188423) (lf 188423)) (node (lf 26941189349391) (lf 131956831289446) (lf 26941189349391) (lf 26941189349391)) (node (lf 8855446076609772716176) (lf 936826793187835918) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2089199) (lf 8117450199120411656248) (lf 2089199) (lf 2089199))) (node (node (lf 1187857) (lf 14630838362) (lf 1187857) (lf 1187857)) (node (lf 11363716797751540088852) (lf 9298140893534214635566) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 15101272265) (lf 122052099407892) (lf 15101272265) (lf 15101272265)) (lf 16712130791)) (node (node (lf 50031738707979) (lf 1116994971095728186) (lf 50031738707979) (lf 50031738707979)) (node (lf 5033746499) (lf 1130517865746268182) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051105) (lf 1153022670011826202) (lf 53332690051105) (lf 53332690051105)) (lf 141304358969569)) (node (node (lf 1035923583082487942) (lf 117659287601196) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698504331) (lf 5903597691702104670220) (lf 14698504331) (lf 14698504331)) (node (lf 136905372803303) (lf 140748494700580) (lf 136905372803303) (lf 136905372803303)) (lf 3457325))) (node (node (node (lf 79791760605869320014184452) (lf 3359091) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 96218744414351) (lf 1008900880973873196) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564352197) (lf 720658405899026452) (lf 14564352197) (lf 14564352197)) (node (lf 132507057856721) (lf 999903577189630012) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879456909) (lf 17046741118) (lf 11879456909) (lf 11879456909)) (node (lf 8120639513) (lf 1008926169741606966) (lf 8120639513) (lf 8120639513)) (node (lf 122610379350227) (lf 140752387293204) (lf 122610379350227) (lf 122610379350227)) (lf 141303956185273)) (node (node (lf 10738679948) (lf 1117004866834595916) (lf 10738679948) (lf 10738679948)) (node (lf 1679557) (lf 1130525562998865952) (lf 1679557) (lf 1679557)) (node (lf 123710025179297) (lf 1153012774809681952) (lf 123710025179297) (lf 123710025179297)) (lf 3416479)) (node (node (lf 15637749927) (lf 136351119769646) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 792710504258076684) (lf 114912724033677) (lf 114912724033677)) (node (lf 909387) (lf 140748628918310) (lf 909387) (lf 909387)) (lf 3391803)))) (node (node (node (node (lf 286731) (lf 3244369) (lf 286731) (lf 286731)) (node (lf 11745452195) (lf 138550948364346) (lf 11745452195) (lf 11745452195)) (node (lf 14966939791) (lf 747675606019375118) (lf 14966939791) (lf 14966939791)) (node (lf 7584194605) (lf 990888681219260464) (lf 7584194605) (lf 7584194605))) (node (node (lf 5033287691) (lf 3383707) (lf 5033287691) (lf 5033287691)) (node (lf 11216124826914660876304) (lf 8855419034664868462636) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804653084887) (lf 972865486348091412) (lf 135804653084887) (lf 135804653084887)) (node (lf 974931) (lf 1153040264614051902) (lf 974931) (lf 974931))) (node (node (lf 10256632912558071889926) (lf 981880385204600878) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 68723570860077) (lf 9371954898024021098554) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853197) (lf 792716001816215574) (lf 14832853197) (lf 14832853197)) (lf 14020088513050675216444)) (node (node (lf 2617548835) (lf 1035947770123173978) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 114355853721660) (lf 5436416069) (lf 5436416069)) (node (lf 15906414757) (lf 8117423164328507850784) (lf 15906414757) (lf 15906414757)) (lf 3178773))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 139652339056726) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226405969936) (lf 1153009475066789902) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523751535) (lf 1153042462697816112) (lf 8523751535) (lf 8523751535))) (node (node (lf 11610988683) (lf 12482723845) (lf 11610988683) (lf 11610988683)) (node (lf 483379) (lf 8264979110216524578862) (lf 483379) (lf 483379)) (node (lf 66526963769431) (lf 936845484885409812) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 1153043564356943952) (lf 2023543) (lf 2023543))) (node (node (lf 3825475609) (lf 119855827861558) (lf 3825475609) (lf 3825475609)) (node (lf 17248542897) (lf 16845135932) (lf 17248542897) (lf 17248542897)) (node (lf 140202833862875) (lf 1153035863883120662) (lf 140202833862875) (lf 140202833862875)) (lf 141304358887647)) (node (node (lf 56628540153895) (lf 1135039056553410672) (lf 56628540153895) (lf 56628540153895)) (node (lf 8560262142083443769540) (lf 1130522267685158992) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1108013067185733798) (lf 8191345248612301635616) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3178785))) (node (node (node (lf 1237127) (lf 3260777) (lf 1237127) (lf 1237127)) (node (lf 25841409253391) (lf 136355548954736) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107586627) (lf 1153025967741452302) (lf 6107586627) (lf 6107586627)) (node (lf 62129722499121) (lf 7969930289725995352120) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5435957263) (lf 15436144742) (lf 5435957263) (lf 5435957263)) (node (lf 34638441930775) (lf 9372080992216517935150) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711884953) (lf 936856480001851412) (lf 16711884953) (lf 16711884953)) (lf 16577781975)) (node (node (lf 1270064576834265098) (lf 1144016568860000314) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 14161600707) (lf 1130522264061280282) (lf 14161600707) (lf 14161600707)) (node (lf 53332555800657) (lf 1153035864151556122) (lf 53332555800657) (lf 53332555800657)) (lf 17249067233)) (node (node (lf 3288670247) (lf 131952938975276) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140421) (lf 999876089398591500) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175145161) (lf 1153049058962374692) (lf 16175145161) (lf 16175145161)) (lf 3244337))) (node (node (node (lf 1646727) (lf 3252619) (lf 1646727) (lf 1646727)) (node (lf 7010555477762724118670) (lf 8264979109117012951084) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14497235140) (lf 855766396733407252) (lf 14497235140) (lf 14497235140)) (node (lf 132507057660081) (lf 972891874627551292) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027202705) (lf 918828891043889196) (lf 14027202705) (lf 14027202705)) (node (lf 136351858360472) (lf 1117019159478976566) (lf 136351858360472) (lf 136351858360472)) (node (lf 9224371956933029675210) (lf 1153006177068728342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1153058410315186360)) (node (node (lf 14765211788) (lf 1144026464598868044) (lf 14765211788) (lf 14765211788)) (node (lf 12027736542807803314182) (lf 91266109374502) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 141302345441489) (lf 8117360113933724549152) (lf 141302345441489) (lf 141302345441489)) (lf 3211529)) (node (node (lf 12416589993) (lf 13690830902) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898132676) (lf 7674674273965792755724) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 614443) (lf 1153025969352065062) (lf 614443) (lf 614443)) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 123158993305676) (lf 12550758539) (lf 12550758539)) (node (lf 1071978771065159878) (lf 936826793187508238) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1974509) (lf 8191210149419573297200) (lf 1974509) (lf 1974509))) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 11879702697) (lf 9298167914032467279916) (lf 11879702697) (lf 11879702697)) (node (lf 118211661586583) (lf 747687700647411732) (lf 118211661586583) (lf 118211661586583)) (node (lf 679987) (lf 1153035866970128452) (lf 679987) (lf 679987))) (node (node (lf 83573018345606) (lf 1080959577006932014) (lf 83573018345606) (lf 83573018345606)) (node (lf 69823216705591) (lf 9372080998813587701818) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843421) (lf 8117396137233185439766) (lf 1843421) (lf 1843421)) (lf 140754468946156)) (node (node (lf 12013838499) (lf 1117012563415990362) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 120952923586620) (lf 7047094345) (lf 7047094345)) (node (lf 15570862244) (lf 7674737335355692335136) (lf 15570862244) (lf 15570862244)) (lf 3293461))) (node (node (node (lf 172037) (lf 3277151) (lf 172037) (lf 172037)) (node (lf 130303739076749) (lf 136354072559706) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206729) (lf 1153012773601722382) (lf 15101206729) (lf 15101206729)) (node (lf 8523735087) (lf 936849882932019256) (lf 8523735087) (lf 8523735087))) (node (node (lf 13758505101) (lf 13690830855) (lf 13758505101) (lf 13758505101)) (node (lf 102266595197074) (lf 9298077843139431333934) (lf 102266595197074) (lf 102266595197074)) (node (lf 12691900403601495359512) (lf 855785088431357972) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147447) (lf 1153049062452035672) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416393367) (lf 138547391594550) (lf 12416393367) (lf 12416393367)) (node (lf 17248493729) (lf 140754333843470) (lf 17248493729) (lf 17248493729)) (node (lf 14967070935) (lf 1153043560464629782) (lf 14967070935) (lf 14967070935)) (lf 140203773386943)) (node (node (lf 88859811120682653817520134) (lf 1144050653720461432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679563) (lf 140754334384208) (lf 1679563) (lf 1679563)) (node (lf 66528037642313) (lf 1153012775078117412) (lf 66528037642313) (lf 66528037642313)) (lf 3326241))) (node (node (node (lf 204807) (lf 3391851) (lf 204807) (lf 204807)) (node (lf 91277957943850287122169870) (lf 139654620758136) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728707) (lf 8191291195521168441358) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 8191327247407931654200) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288604689) (lf 16107233392) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730989123407855638) (lf 1117004865827602486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52233044189211) (lf 999913472794427412) (lf 52233044189211) (lf 52233044189211)) (lf 13872496543863466164280)) (node (node (lf 12550627467) (lf 981896877879017548) (lf 12550627467) (lf 12550627467)) (node (lf 1459205866317692932) (lf 1130504672277626912) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 12986944728738600517712) (lf 6789140497428692369440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141303956250849)) (node (node (lf 3825541157) (lf 11677384750) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 1153006176397639692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 1153018272770555942) (lf 136905372803273) (lf 136905372803273)) (lf 3408183))) (node (node (node (lf 1646725) (lf 3449251) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715618958) (lf 8043699245025388494892) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106587207) (lf 999881586956746772) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303419117745) (lf 990910671452045372) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1812111379) (lf 981879285827190828) (lf 1812111379) (lf 1812111379)) (node (lf 94905178115550791936065562) (lf 1135043453861691446) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956382669815962) (lf 7010483406417541988374) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1024123)) (node (node (lf 1297089471455625232) (lf 1008923973335646294) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14430052551) (lf 1130517867491098672) (lf 14430052551) (lf 14430052551)) (node (lf 9445746397716005191888) (lf 7010591498306157215776) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3326217)) (node (node (lf 1400875) (lf 15435874358) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 999876089398919180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941707) (lf 1153040263003439142) (lf 1941707) (lf 1941707)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1597573) (lf 1597573)) (node (lf 33538393350181) (lf 138552156323916) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071978771065127054) (lf 8559964868217642598414) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2072813) (lf 1153029268558086192) (lf 2072813) (lf 2072813))) (node (node (lf 13624270987) (lf 11543830572) (lf 13624270987) (lf 13624270987)) (node (lf 11879686313) (lf 9372080991117006307372) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571270) (lf 1044925280483049492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023603) (lf 1153040265150922822) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 1144009971790233646) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 8486484176279750525014) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 999881586957058070) (lf 16980353229) (lf 16980353229)) (lf 14093884496544902529118)) (node (node (lf 1351717) (lf 1144034161180262490) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 17180680252) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798918) (lf 7969930276531855818784) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227927))) (node (node (node (lf 1351813) (lf 3473761) (lf 1351813) (lf 1351813)) (node (lf 1062944631225090188) (lf 131956428636256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174948497) (lf 8117396132835138928654) (lf 16174948497) (lf 16174948497)) (node (lf 16175194287) (lf 8117423177522647384120) (lf 16175194287) (lf 16175194287))) (node (node (lf 9961448974183116652550) (lf 14362001415) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3825508373) (lf 9298122879135705120814) (lf 3825508373) (lf 3825508373)) (node (lf 16711885015) (lf 1044936275599491092) (lf 16711885015) (lf 16711885015)) (lf 7986798679)) (node (node (lf 14564139161) (lf 963872583764852794) (lf 14564139161) (lf 14564139161)) (node (lf 140750240546976) (lf 138003608223764) (lf 140750240546976) (lf 140750240546976)) (node (lf 1144037465621479638) (lf 1153012774407028762) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9445881521099197104318)) (node (node (lf 127005338427555) (lf 95669054717996) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663171) (lf 1130525567025397852) (lf 1663171) (lf 1663171)) (node (lf 16175145191) (lf 7674674287159932289060) (lf 16175145191) (lf 16175145191)) (lf 3227943))) (node (node (node (lf 335889) (lf 3408241) (lf 335889) (lf 335889)) (node (lf 105015240155303) (lf 7895990184446622285868) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 8191345238716696985614) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363537) (lf 8560289150480558047288) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10805715087) (lf 16912523388) (lf 10805715087) (lf 10805715087)) (node (lf 8120639543) (lf 1035945568885194806) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608357357961242) (lf 140751984590868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136905775456473)) (node (node (lf 10805797005) (lf 1035940073541779532) (lf 10805797005) (lf 10805797005)) (node (lf 13758931139) (lf 1130517866417356832) (lf 13758931139) (lf 13758931139)) (node (lf 123710025212121) (lf 6789149504627947126816) (lf 123710025212121) (lf 123710025212121)) (lf 9482770506747171700960)) (node (node (lf 7046897705) (lf 119858445107246) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 7305649320498383061004) (lf 114912724082829) (lf 114912724082829)) (node (lf 893027) (lf 8560118003799113007142) (lf 893027) (lf 893027)) (lf 3211577))) (node (node (node (lf 1384601) (lf 3375485) (lf 1384601) (lf 1384601)) (node (lf 26941189365777) (lf 9371864818334892130348) (lf 26941189365777) (lf 26941189365777)) (node (lf 48934106488855) (lf 999883785980035092) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464107209818288) (lf 140752253059132) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10403111059) (lf 1116987274514333740) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 8265105217603160948794) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605901) (lf 1153009475603660822) (lf 68725718605901) (lf 68725718605901)) (lf 2072827)) (node (node (lf 1319065) (lf 1117010364258517078) (lf 1319065) (lf 1319065)) (node (lf 127008023044291) (lf 1130517868027969592) (lf 127008023044291) (lf 127008023044291)) (node (lf 9445746397715736690848) (lf 8560118000500578123808) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3260685)) (node (node (lf 3959808043) (lf 17046683702) (lf 3959808043) (lf 3959808043)) (node (lf 14027415695) (lf 1153029266142167052) (lf 14027415695) (lf 14027415695)) (node (lf 1958059) (lf 828759092486406192) (lf 1958059) (lf 1958059)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p28671 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18cc2cf47b78f6e10c23b8c86f0ee2019a3dbc81102ee1fc43db4fcf9f9e019a40ec86f103a12e2800c13701093ffe40c879b90f61e6a7efc8491055220e09d8fde90d3220c43486988ee71dcc0334fe982ee3c6e7f4879e8f23206c3bdc87d0f210a3e3bd8f1b051d3ff61868a6e9ff70c3453a4ff9903a21bc7fbc7b302f91e2e3e988390f153fd627f84fd12b93fce07a81109fb704e408b4b23965614a4591414f82ea053c3bd4af987061082558c31b15612b4e5698fdb15f13fc644987d990ee1f62435c87710d61a627f7c86f10393fb63d78feb90f61e0a7f4c86f0f653f9e35c8633094a128c29083690e4e3d7c2cf4fe5862a2be27f1c87d0ef53f8609e8fdf81d602127eec3171fb70c645554b419fb61a6c2fd8b410b9a19ec33c85910dde164c0f780ef0082021401281ef054606a27edc69b0bf6175c33c83a90dd93f6607680849faf05cc1a14b4197420bb45c382bd16813f563bd887d0f393f4e26786f09fa31f9c3eb47738ee6042442d87949e5f019c797881e9f9f1dc4437880e9f9b038c0424fcb827e02127e4c2a7054a02127e3c2951f8b18fc13a4fc38dfe147438d4faf8e0613cc27885fd1f5d3f0627a860708c611841068fbf841200ca7dec2b505660ee27ddc7010d96190439d4fb98dfa0c5c4204ed38dfe3b4a180c3010e75204e43b88129f6f04fc0f787f381de02123f7c7f30fdd3ed614882749f671f6c424c86510913cf637e83171e7922361c085a88e4322343f286f90e421a4417a4fb19de621fa7d7c69d0e813eb6225852309b93eae0ad83049f53056c7664fa78d7218cc38f4f5d8782181a413c8271eb93e96159846b06ba00ca7d1c64b0c0d1c5e30c87530e2d3e8621a841a9f3f0edc1f74f61874e0212761c3bb08aa142c27a43078e0a3b041838ec305660ad47b047a790f61e9a7cec7b51f373cbc0334ec18e0a181410a82171d813e660f685da8fc720e43f144878896121a7cbc4bb0af53e56317882486031a7c1804f938c5e1c7a42cc63f0cfd17c642c85f09f2318ec39c4f8f8c3a3e361e08f7091031b3439c43bd8e0a1a9415982b5077a13da3b3c76711013d4637d83b30c223d423b5c76b10fe1c32182c70504220c741824f8b8422181a7c4c36707dd209637d8827104a3d727c3c6a508d93e0e3148f829f0b12ac2364f83817208f2412c8250e3e1dac342887f0e153e0644788249ebb1bec27084df0bce3d72392c6f90e493dfe31d873e9e5318f479448418d7a1c8a413c6f7111a22443b5876710fe209c7bf47698ed221027bfc4e109be1784344870a9efb03fc08e4f7b8c5e1af438f4f678c263d9c38f4f7988ae11640194f778e0a0c1a253c705063e1d02250c4a70d3a12827bac6370df21af418d87209ee71c141824f718c7a181a7b7c3c3077e00ca7b6c6f90e163d1c7b5c6f90d7218cc39045a38b06168a7b4c64307021b3c2d84f53876e3d4a7b3cf470e213d2e0f381e10b253ce60f381e11e953b26764871e90130f6c79c88090d2621563b588550be120b63b4882c9ecb132c0424f639106209a7b0c3c7077b0f1401943b9877a0ee40194eed9dda209a7afc84711253d76347871e9eb7221c405c86510153d6632a8f579102220c42f4f559d8a21727a9c6291e513d464488767104e22343b5887f09fe1c2c34484dc9e9f18bc7a6c6f90e413d2e2fb85929e93084413a4f479e6a2232423c877108d3d160fc828104a93d0e2ff85fb0601215e42b85f09e8317c4415886510b13cfe05c823e9e7b0ac417a4f3b83fe0ac417c471f8df21c7a79cc4dd07b6209444788089e6f209479ac88f10fd1f2643287c89e67070432281c49e630ba403387e11e5f216c3b94f2d80a2078c12f81c09e571e440a7c87d0f6105360a7800d029936660688174891f1a7c352849e8917122c24786a69b2f365c6cc83891b3d36966d28d6903be35c26d2c1db03ba35fa6cbc38b072a365a6cac5a507423c626c9cd931b2a0e3c6d24d93872e0e4c6c94f298e0a082c3034f278c860edc3034f25802200041aa4f23839e07746b24f1980a23c62790c1dd03b2355278fc05103ca021278ec2070c520eec3034f1b90fa1f3278cc1c500620e0a78bc053074202126dacdb50ca2369a78ac32b064e35ca789cc950e663242788c7010d961a9a787c32906660cdc70c47b990fa1ee2783c0511e0d3c2e0f08f0a9e1b0ca419b8dee9e1701440c981c49e13097c7824f07838a00740424f0580a2078c0e347ff90f61ffa781c7010d8a3c0632483210e753b9e37f8ee69dff0bac17680849dfb0eac0424efb9df61c4c43f876b0fca219c17a85ed0d313bee2ef85e30d320bd443588770fd13be6264857a9def115476fc5070e0614b476f4ef58c961082779c88f0fc93bc637c82b10d7a0be476b87209ddf3b8c2ab4eed8ece224275fcebf09ed3b363828ecc9dd7050c0b54ee9833e09ec1134ee78a3a1c62772c3a50dd93b8e762883a9dc31c0c22d85371dbf0f042774edd8e06116c29b83c109ed3b6e1b385989db31ab430983110e193b5e44887e791061f9a76ac2af05e93b4e28e87149da31c141804ecf8df22094413876b0ece21fc448870b0bba1c7a766c20b06093b2e37c863703f21c84764c5f11122215e44188569d8f1aa4308870c9d8b223c4464ec389ea1a941834ec189ea3afe23084630065) (q (ReplayFast.packedGroup 6 0x3de286bc6cf0702114c25d849ea1ab172c37750c78d8e431a869c381082d43462e09032a19f1b2c3208738a19b0c7484250cb8c5202e41fa50c99d9e13742f085e70e163d1c38f50c78b8216a42d785f30c8a42f67a590bd0381431625586d4a187115423550c19e8e1c3285fc19703510c1e0ad8306a17b064c2c950bb8a16115485cc36708e142de32086cb073e0eb42d450b598a6317423f8c20a167114c23550b183ce0702857cf6309b942b61aa87fd00cd42ae04e841aa153211443850a78a360fba852c45506c6142c23550a39b5a367423f8cfe9dcb174c772502f8d92130c229902f074e11ba850c8691121427e04d80c4a13b1334378509b8ece21ca84cc0ff212f04dc08b509584163dda849c27504ee083c0e247d38fa61dba848c1d30ee1423e84484e0a11b1dbc3e9828c9f5b3eb475e508b9a5211fc74750899e6e1c4a843c5190b0142161088ed0a1070f0422a850d09dd420622a850b06ce11aa83fc7630f09044e089907d8f361d927c4c433076e18842898f88a0f718847c4507989921bd283bc299052e021283ac3bb0a1613ba839c4fb0766219a838c50b20df1154277505589f64152836c32120d7192439f50698a02419e308870aa067188481950658d9a3c02831c6a920c3184427f905720bf3cdc385505d895e3ad282dc51f0c4a1c5282cc48d09a5415e22584ff20ab0ecc26e50538c8e14d439c50518d9a14f47b3504f85420a7c042504d81fe045a822c3b309c140ce1b38590a03b18442808f6ca00b128424f845f022d400e25786d49fe707fc17c4fe783e2176a7e0c6c51ecd10662fe84189bef37dc2ce8e9e9f5b39843698eb49f4b0d241c14f678c8e1ce2127c24f0be13d163b087649e7f1be47f34f3b856a3e92404c6fb10113c563818fc09df71bdc7b34ef18dee3bea04ec04d01392be60108af89dab1bdc8024ebf8e063afa180c7010601223e18b8ef09107160c822487d8e0640ca43dc6fd1da921de0238ff290eb160c801486f8c3a4072436c1ef1105219e37d8fac90cb18c47a248638c523cfa42dc3151e75210637c884090a7057c645484f86523c522cfc5830b3d068601c81a086b300ec1ac435580760d521abc03b06ad029e01a80a6815300d405440ab806a02aa089c047022504460238110822b011c08a410f808e043a05fc045017d02f602280bc8183011406041b5809206d20dbc049036d06ce02481b2821300dc084436f80960dba1b8c04b06e10db6025836c86eb012c1ba437380960dca391c6f90e4516862c185a08eeb223c3ba4845911e211200bc85b002d1fee42d87fa8f83216c3e0477f90b61dfa421c85b109d1f4642d87d08f13216c3c4480390b6200a3fcc86f0ff11efe43787be8f3f21bc3cf479390de1e4a40bc843102d17c643285f090a32194431483390ee21d23eac8770fa91fc63f888328ffb1fc43fe48398fe2214a411c7f1104520463f88810900f1fc44034835907221423e9c8390fa51f0e41c87c28f7720e43dd476390fa1d8a418c87d10611fde43e87f68f5321f43d4476190f61d823dec87b10691dde43d87bc8d3321b434c477590ce1a62033c77700cd1dbe3ba80668edb1dbc03347658eda019a00bc765002d1d8e3b1801685eb1bf417a42f98dfa0be217bc6fd05ed1c2e37b870a8e271bdc38947118dee1c42763c6f71d8d1c9e37c872689c31bec27044e58df6139226ec6fb09b9137e37d84de89c71bec2714fdb809e3f6a815c7012055405e3809016a06b10d481a50318c3640c27e3c2071f8d3dfe3808f7e8e2f1bfc38b4f918e023e42440c70111013cce0288f329efb013c7be4d9583ce3652780c7011e01070602881c0838701440e141c580a207120e4c05103910e0e02983828e7b1c0439e473b8e021cea39fc7010e7d1ce638087388e831c043a041c780a2071a279c70309e513c638184f086131c1418444f78e0613da277c70309dd13d638184f48e331bfc38c4119809e046208ec04f0239046e027811a818b013406240bb807a02ea08bc04f022d06a601f81a886071c141814ed98dee3b6238dc6ff0e351c5637f87149d871c0c76150098c2e4022781c7491e052f8e111821f17c51d863b08016813f398c1688d38813b031404e809f0c0d37f66fe86511be9412e1c1834f0d4d41266c68e750aaa39ea823c17102d6025405d50458c661682821c04d00a209ca820c5cd0dd940fe52185251471171e364863d0b8e223281ec05309412c9e35c86bb164d40ee627824b1bdd3b967728590a0731b2425f86f0959b18dc3198acc95f300ac1e18af8a06f114c23750358c7a0edc20e503388aa1a9a818c63d086a19fa817c4cd0dd91dae37b876aa05b160c31a86c103621682390c6f70e41409e02090268e1b1bdc386502b8d8a405a3e3c8650f8d40a66e38cc9057e38ea813c4c908e51c3e37b870e9dab07fc76a502584f60952811c63d087619fa79ac5c70c7219ea390c70d1e6a1c823f2c5290e3d006601e801b003205c40b384e902b91dae3b587e4a04318141fb501f8dfa07fc18a82f4a03b0a8c120501b8bfe19fa80cc7c90fd5405e31d873aa02b18f421d8678a02718f433d50118c7216aa807c04108de11c425584f90aad403622a850d08e1402e31f829b0cf540262e68590a00f12fc24f500589fa14947b34783808a21ec3c180bca007) (ReplayFast.packedGroup 6 0x148c22584de960b0e8c07483e7088d2bfe07491b48fa71f4c1454afd852a19ea2d3c15902aa00ca25bc62f0d623d3224bc5290a4a2bfa02dcafd0a4e2c1202bc04700ae308202ccf2f0969015e59b804b0092314c61b84970b4a169c02b86ed0dde124c8f04057966e012461b804b18a6125c2d391dd00ae492c62e4057809230dc8e68c43166e012c62984970b4e47742d28c650b36016c02c86d30b7a210c40f84b700ae046278cc19b056d318e3118590892f012461b804b18a62cdc63181c5005a066c24b8f190231492e09c84930231318e0248c371e1630cc0248c3703ca310c15f8c1a80af015c02d8135027230bc62e8c63097112de0258c5300ae016c23a8493096e317224ec3c10839125e24b849d0d4d3c66040807f1e3149260f281c498c7012c62985550a9631642008c62a48f064c0d4517b889645ea922c2b3042a3b42858c5b1216216a2921c59903da1642920c629047d48ae362922a97ef2fdc6e282211c2148fe36e86a6a47b0cfc33b833aa477037c84f52398cde198c30352358e9a48d21dec6a5077948de3028215042e3afa91ac31f1efd48ce34083330de948c677f80850bb21bd2917c2a30cf548b635e8f4ca1131aec2258ec0a0af415c27f9088a193430438f4ec189fa4322341cfc90d031a0c2f9868089cf1a9427384eb1d820c2279bcf3709c548ae18f873b8e921cea914c70b21361b523bac2ad0d861dd2913c381111a485c25485b11fb6079c912c02d0381488e1b48423082d488609b811aa43f211443f521d910e2144329521b863e44b21dec4f7078e0ef290cc45b093d485e1c086cf093d1f9635d87e4a42b1dc47fb52138c4608f2908c423241f16cc329520d912620cc36a48998fde22647a647cd81a60a2c0538fe30f99482e7a685e905e9482636b883310c1481e2df86390cf1220631d8880a40b45ac7a652038a6a433a900c2ad0ee947fe41688890e2147f6317860d23f7109c32951f983f60bd28fbc193038145f68be8892a3eb114c26951f388aa11c22e9c62107de0fdc2c880e90baa174c04251f18d5a0c3438651ef9eaa1c7a8f6c15b1d8547ae2ce8ebaa3d3109c2808556a3cf111c0718420a3cb040408186df8dbe1a9a8f1cf270705478609b86e323bf04648eec10302021a9a3c6c36d07f3201c3c643f187f217dc1f851db856608547bb51d98fc61e5a8ebc387068a04248d58354a3ab16740da51d3805202ec8e8c1a5239f188c2c94007800e02a28e6c13703ca0bba8e5c59d036a0dcc40387c4a3931e6c08751c7806a03543b251c581a200d402380f50ee5470e0f9813f0dd60bba1fac5f90c0a0fd2031c06500c6017c7fccff90969107e40387a48833106420f51c18c821d028dfc5551d691e061aa87fd0f0146f62ed91bb80fe134a8dcc4650d4d46de07784469d6f01e42694df79bee3ada8dac3e9088d46ce8d084468027043c00981b2a36346ac08450e98a1e43a2838c3bb20e146be34e846ca35b17cc2fe83f4a3571ff43cc51a9827a134a75ec6511d79469e37585daa34b02343c151838c16460a8d1c5f70c0a08ea8d0c3df07d6181a8cfc4670d4d467609080f50212467405e518181ba46028cec7930f0d466e08286a6a33303d4084519381ea464a3bcc0a70f061de28cbd1590211465607b8108906f1e2441b519390ee46463ce918f8ef604228c5c0892315463604480bea31702f43c28fe3015146263d38778a30f3d348c2ced705e9460e7ac870aa2c73dbc8b14f6180823d828c0c093017545fe22d84a2a2fb20cc36b50dd8a5243728bdc6b5095e148c24251799cf239bc2a68d86a2ef17747a64ef189fa3bc28bacb9b0a922e428b9c0cd019635b28b8c08d0179309606c80cf184945be3cf810e993700dc01d80391935305601b803b182945b635c8f6b1ebe21d27d2c39b1f4945ae4198892a2d33b8c2ad51679e8e1c428b2c1350235458e3218606a2c318dc393515f855a446a8aec1d91f35456e18f83031ee61a7c2ff873aa2b31dfc3ca51559f3645528abc6b10e45455640f84b6a2a71aec391515181fe04628a7c68f0bce13728a6c2ad05ad452e44b888922931c9439185dd228f1a1438551458d623d0a446c6430d9e22328a1c2ad10d54506186887aa27f189c769513d8d6621aa89dc207047929ee3088a7aa27319241918740a26f191c39f51359ede181a899c6ad20d13d0e3858f470e451cf639e873f0d3e3d0a869c64321a544c62f584dca25f1ab4894512d8e9244ae362873ca1db192487651298c261c2a893c7491f81449636385b0a2470c741488340a113184484451218d5a447e767882694f7184c53d511d9ebe40b27d9c6c1036240b47d982d4a237160c360886aa233085c7b951178b6616aa88ac6ad0e1d444e05c8629040e0a4411e5111823a3df40808302a21f1dd443f510d8d2617c27cecf9d02e9442e0d88deea2131b14883c6470e7544163549068a207181411e51018272046a87fc45308d943f61ae846aa1f7115487950f98c8e1d0287bc079088d43d63668740a1e70f0427750f18c8e1072877c135022d43b61908740a1d7188c2cc50e98776432a870c15b21c1439e313871aa1cb11c409e83a509a5438e1058ed0a1c30eec28784f49f9f3f3c21750df905a225c39150dd8d621aa486450db91221d9c385451f8a3e1c6a86cc215042e))) (q (q (ReplayFast.packedGroup 6 0x1b248bf536782ce02941145365872e48529b1c6c70b514d862d986210b254d7e02880530b611f060d987c10f414ce63169338a6bb0ecc1ed535b8c5a16d435985a0a6b33fb40bb53578b6a1acc36b53558c4216529a9c58326a513ce1e0852d09e50d7e018835f26453d763258f5c97df192c20b4bed97de0f3c5f653538d7e21aa9a8c10b0951445e3e4885104aa19540d59116a69f190436585aaa69b069411d534b8a6a43e29a4c03f007a08e29a3c1ab0b554d161e58656a68700bc0ae5341820e057299fce5107a22fc28a1c6b722854cf607380baa67702e40b850a9836242a299cc5b50ca94cde1088f72a66b1a7427b5333949627f40d889e8a6630f841f68606a65f067c163532d8c621952995c5c126531b1c2d5532782e2039c8234811872a204403353258b66067c2c9437f80a60dfc0194845908a2172855c5ff0c0a42aa91bc48f1fb612a2854c6b30c5a16d42d090a90dad0ef691b83bd06114c8e2cc9243035142be3f2844b0a5242bc448485590aa21723edc61d0cfd118e0ff82b10362118616a82550f921f6a1e3c5b30ca90f161e285a709e213cc23183c700650f1623083c509dd4c861dd80b90c520fda98fc61d041608ea98ed17d096d4c6e103861d0c0d3ca630e83c11e51423e1d984ff211d48269048654a18343047a65319a3e23ec48a051f9855e0c2c8fc531785be1adc36b530983e24c22004c129001148c63ac9230a36703a48d94f3f8b063cfa79dc6a51e7520261d988088147180405150db8c16436a7dfc60b1f7d499e0989266800b012c002525b8252496a825c0532095226635e8898a6070e649814837811a20da968c6b125a1125e2a3929480b7125c02d51c5824647128dec3ad23794c563209314a45b18bc91652ff87324bfa7ecc04f1fb14ba60679170a56b033c05e528b825204228eac1d323a9469e0f991a6a4db0eac9745207827a4a2a8e4c1e72569463630b9206a2e703248c64c25819e45ca53dc0db1849220e3058a7a90ef1ae44414875824221da42dc6b910e91f2e37e885a851b033414691c90f9547de06e926ca38307848fb4057808a015a312c6cb2381147e312851e968317d45a04899862e226479e53158d9642c2051c1070146057286dd0db24593ef61dc8fbd02a63dda7dfd0c124593c5605c83bb1e2a0fdc303815502b20d7c7df513b852a44ea989c7ef11161c3a971c6c525c54c46105831f06014c3e2ee85e3230d3f2e0f78fcaa61b07a40d4530b872a036c3b253099f92176a2d7c6cf0b5d1e06032805f0f0202aa983c64b08354c1607b812d02114c0e0ef81330ee14c0630e867ca5ff04cc36984b8801700ec3fc877100160d5297ec0e1213d4bee2ff860508414be62a3817724b61e0e3d7800d0f054bde234816aa5eb17cc2ff823aa5e71f443da52f1827a03b47b052c781d24b1a77ec1f11df94bbe05180a10c0d4bb607781f10cea0aa2975c0ed088d4ba633a8fe6a5cf18441d984ff07ad3f6609a8fd89fa30ac416c8fd105e94b963669016a5c71d147c850358c360edc81a92e184ba4b7e070809c9eaf3d5c32b52dd8d3a1bc275bcfeb0f3602f4006810e84ef01f475b426f84ee17fc13752db8b0618b442a52d98a6a2baa96bc61f0e354b567c9855d9dc615727e2c29b1f894b4e30591f0a5a31aa4864488f83fe223a8c8c0f523214b3e0909198a59b126408c52cb8e9a405a964c6170b254b1e1f380baa31f463c40051cb818a090c8e5519ba4fa0e0a083c10723354b161e992c381124b0a76dc6211db54b0e06480a8a58308bc30352bf80760e3c7cd51a582ee46943d752bd873e0212408c8110859382e40380669bff382c1678dfea5770f443c092ac84830eb49384239847217e412052b98ffe0db295bc41f06e149c609e9270a56b16940e252b3868a0db2958cc63035146d68da8174a55f11d408d4837819e151426b80bd106e14aa956c0d507a202a2955c08b01514a560949294a5531b3429e90f8a54f0e241b652a583e60212951c50d24ab115427a47e3824a077c08782e90fc61e8a8c8c121232249528c5c0c923154a8604480c90179467604480c923394a7e2e686170cf54a7607a929b82124a663bd87b102e940ae3a2902aa52f1ec40be529581ea496a949c3cf06a94a460f68f16a51f07cc1a1528d88aa13c2473c8eb11ce0212945c3a90ae2134a944c78722e14a1e00d802301094a160cb82b6a5070f5405452818d921b1c1c1527f9f4a49f632185aaa4f704a48ca5279812e02643035277892249ca004c03702fa1ec43d9877b0ee200240844c2781b2033c613524783c2491a3b9c0370ee549d601b812d072a1dca28ac5150e3149ce09c9150a4e300f4072808488170ffc2058606a4df0ea42b78446a35b10641db8417235a49b6325924ea4d71aa438642658c2e405212ec25d04ca181a1efc0e907be026405d526980fe02042d285daa4cf15447fc4fe9824603e47f4810ea4cb03dc3c8c12d02121e4425a526381fe3f6a930c453097e11ba92fc121232500164018f9b000a0db292ec0d72429496e0bb8f2b02113bf60778efca4b3023405f52578242495607a810ea4a71e54084525181ba493e04980c4847f00fc01e823ea49b0344925c08b014d47863d081109fff04447ff84b4a39b03247cd51c99fd602fa8dad1c90f5d3cbe091811089bf) (ReplayFast.packedGroup 6 0x81c9f14b218a1a11547c247bb9f723dac2938a4b279a28b23d1c6ab1656506c5908a390436006418b86b705621bf42928fb92712224c228844b0faa1f6441986b705be4c5c16b82d50db2049c08881d30f461e743bd81090f760b1a590d2f316560064a0d86b709f24cbc9be9143112620cc35b82df0db212bc59084531f094df6a0d8b2b25e600642a0932f1336188c9b684f90d6e081c148823d047602bc0d282df1ef23e144499377a07e3ee27c2c8331f094cbe5958019283613ec50f52f38a364bcca0d80192226150418b871d0da20bc41928e9126ee1d7a979c0b909f245de3148367076e0fda8a1cfb9028e149456351358c724df2862c4fd0a0229da821c87310e21d9c7629176a0434bcc0ba4fffa0660d9c2d990c508d53e0e8108f829dd718f489a4b19828613de1e084f6840714349464019a8360c5c38e86b70da20ac437e80190c9a12dc44988910faa1f6441987672086080c3af82df0d564f6c98b82d70db216cc2dc85b7024e4b4c54b86232066164c2c88b19033e0d9416380f50ee61e44063842908f2111c5da91428f8b049c7ff4203a83e1aac1588317003212dc44887e705f2080c2f6888f1dd61adc44987d910661bf4435844b05be4c5c9ab82d705aa1b642dc85b7024e06d425a88230f89410e024804705b13d96238846d06ca3d92775c0191dd6182c18b84b7274a2242775c517030e3bac00c90430c460c5c25b88910fce224c41987d90faa1adc15886fd05f217b416f86ab262e450c16b86d90b6616dc23c80fb0b261e4499750438a2e061ca0d8eeb062e12dc44887e705620be40fd8ef71521006600c8b2b861a501a00cd41b14a2506c5218b2b0eba135438e82f120860a6c00c5043a086061c3ae941b0e3a0bc44e98325276d410e28b818728360c5c15881fb20860c5c7dc8f6b28192caea0d86b728424fd45958a970c3a4e7c44988330a1a115435b82df0d563e129cfc703028e4e7c56453f5a8360c5c35b875d0c2e502c44987d927ea507454853f5830e1d74a0d83170e3a1adc15882f10e064fd416d82d50356274c15193b7064a18fc103941310b1508e3538107056d5086a0d86b703f6508459594038a1a500aa10c1fb062e0ac4a0588910fce0be4a0fc143030e145c0b5540b8eba185c7a6940b0536408a821c8910fce410aa0ec2a32045502ea058acca837187c7e154198d564c5a28ac7550a29505e1d28470a0873bac17c4019830e10ec28b857d0032160426393f5027e18f41a090230d020c942fb85f903e6410c04293a3018600b498391c904e550560fd8a609f2f145c7cb5413a6360ffc1395411840e08ea3ddc18f0f75503e2578556a81b14842948a4b21ae28b2a05c5bf04c950263028272a80f1adc3548f3ca80b149482a540388aa0f0476b47bb8f7606827c2cf850db14ff61c084a8a18307ec9fe4f3d85620c5c987870d1e7a4302a00c20704e54ffe2078606a7fb18bc44c53fb8bee17f433d53f980f601e417753f786863cb419f53f586860cfc14d8324a7e7050c447c637111d4fc69ca89e2a7df22344f153ed911a28229b4c6d50ca612ac9b452138416484a279c15b09e54fae2da885a8a131424770514d85be4532860d30f21813cf643f85e91de63cf29f2c1ff27c94e4e32191db272540d631e9034a7271b3c9c953e98b6a28f299ac53b07824cd49bf53e7820204729f2c2f51f621c4a9dcc63927714eae3a690509e2b4eac78a53e38c463d727dfc62f1f7d4d1e32086cb268d3ed63248fb4a7c305ec9efc60b0e153d062c186351e814f7603c82a882f30dec1a8414786364e0a0a2c145028e05e29edd3bb096d3b5e18b82b109de13d429081431dae1c8a288c51127794f660fd8898a7af06c43f487d905a944c62da86b7108e20cc9ad82cd0dad05e600b817882f7221443f886b1f0244c20bcc7b500bb05e402e817aa7ab477408e509384de079c84953d38a1e4dda9e8c31121814ee630b93b8a1b718bc86d53cd88b614dc9e68edca79f3c2c13853899f724e2444985e510d53b5e76b82f8a79b1b3c1c092172797498c25453c983624d6a9e3c5b50b3d4f163588f929ddb3bb43f253c38c5e1f929e0c2a320614e2637d871f11264e244484859853621628c3c3190c6e07fc8c353bf889243ca9dec6190ea61c529ddc8910fce47e29dcc5bf0cf54ede15183409e370a6c13741159e3604529dacee102c23b729d9c50f1dc14ec62ff823ca5a318dc96853af8c2e16428bbd1770e154eb630e823ca75717fc7c153a98c66168a9d3c52914494e963b391f0a643143c990487b861a21ea887c2af221e47c29d1c16b02e202540ae53a183c60aa29cfc2071eb94e760cb86a6a73739ec74286d31c754e6636686a6a72f14ec87c539587021b3c32190b0a7270e0485853918c6e43029c7c88920cd4e362df888ca71706c42d1538990d63d8c89853878c7a10d433e53859fd603029c1c6371e994c4e76284b690f74c4c43d4f8b8c7e3e2a98dc63f263540d681a9030a7031c043248f8aa6ff14ec7b3537d8b7e19f29bdc53d14494de621a83b707e54dde21a83b7219541f683e811086ff0dfc858537582e605a29b9c3232109480635b9200a6e319042d4536f884610629b6c041007e16621ebc80b07ad4dae8c08166a27b160c89e4ee99dd2164a279c50909e54da62118578a2ff)) (q (ReplayFast.packedGroup 6 0x53061d484d2a97f022c06980a6a97b098c84f54bb81e64a2aa5cc0d902ed52de097902181ae408414554b581161f32a59c0cb296352b405f54af81964964a56cfeb1ff71ebc0ba4a9f9ff62a7c58b44638d8218d418a8462a957145c2c04ffb86223feaa54c1e70385529e255846ea94b1afc2d054a3855e0c3416154a1801a4a2aa4fc5f90bfe19eaa4ec0d1275304a40ba4fcd87523f327afcfa71ebe4ea2935c61324d5526e6d88ead0a9a3ae2a4ccdb11d66155475654979c5237341108c02a92b154c2a88ea8a92712fc37650dd88964372a48c6110d5216d490e90668bb3175c2ec8084a91f1aa4a19546b878251aaa46c647076e10828fdc4fd23f6522e7b1876720aa1a24a364fa18c7a014c02683b71f41522632086cb26bd521e31e85f707fa19e2a42c39f0752105a835c3210a6a41aa948c03f2521520e0f281c0a903013c02984a8a46f1a7c91b532b88660fc283fd07f01790b6635c81b11eea0c6c44a889310921f6416c93a8a17b4cac31185c1217951fe23d847f1a6d4af602992bca8fb1adc3618a2aa8f74fe419d547993f60c6c4f35477946e149452b5475826e4542a39c51b02e151c618f94698a6a51a280cc635203151be18781fb06321c8631b8720a7a3184c9e8546d89fe419a88cc0c5213e4462a35c647084151a63a79136a8cf3dac7af8876a8cb1434a31c45521e5518635c8726a8bf1a742758738a6fb1b049be545d82463e72a2dc87f0e211dae3b582f6a88713e40b8535d8c2213fc9ae5185a88621fa390c72128b61a2c8c2545b9e9a1a143905459862e48b2a2bc7431dcd5156305870ca4171af490554538d160bda80cc315165606c480c8254a8a347e43f7888b1db1513e3059318a89b07cc177544ba3b60c0c7b9869f056a17e42ff8217264642c41a4803286130acc10a8308a8930d8423850df8a424322180c3612645094e31d831f0e9a0c02127c253049d121686f84e0883f22344f842cb890a121c1b782cb083e043aa23c36922f5122635a86d90daa0b2c2445445863e4aa2801c6b5200518e631c90b0a277187489d522f8c3a48ba1f7c60507dd122624485b306d24dc2a21cec51ee9510631e84168f6f04c406c87b6a87f0c941a053ef8fa20a2a707d3ef13b937964f38f7513f531267078c49049637929a8c31f2595421e220908685b30b641b49350a87b0a142148656a87718bc3924f3d8d7a3cf2a1cc74f1e0150de19092caa44f190c91346698cd2181aa1ac5f7082d50ce359860b0b6a48a290fc60b26b6487c385543193d20a044e9517d8d6245f49e24ee58c761b14772542f8c8e105a9a6c209269950b620b942b873e0e0aa14c6c90de5509e1ae9320a84b0a8c9d6505f8c2213ec347868520be41528a5c7511dcd3ede27d8f5122961c8c416868f28093b9630b85cd253e410477286791f6e1bba9a0d2ef268150868ac92cea83b026c0ae52a587564a92a09c62f215d4dbe2ab836926dd5046293940d8d763e4aa05c4c90b01501e2949060a14f185c1db8367086a429a769c6191da5500e09881dd1f394ff622984bf09454fd629f8416a2d745ac3f240138f3e1efc00953e38236045c36491dca7b70ad41844fbd876e10d41f747ad802e1eb40a448638c52082c43180b906ce06947de83f69f4708447d1538f905a4e3a907c851241d3ba630b93b90b7e3ba29ebc0f50ee54eee1d985f09f171c147c5537b8a6a4dea1afc62106bd42262929088a1af14c486b51358c2e44d29d4c6b927514de630d9378a34f0eb48d351cb83a6472a9d2c29128214e7e1d984fb07b5439e28e90e6a71304a43b9537d85624f5c59553778bf209e2313c6270e294dc63659370a6eb20a4417886b0fde17b417b45df8bbe47c254fc30b153d4cbe219857ca1e714ec879531786fa42c2979c74d1efd3c5618a89e48c3f187c9b648818e9a2202287d3490e06143c78a528d834a468a8fdc83d0aad47ce7d88b2aa2870c84954448f8e021b3435384a9091e407e09c91dd022d14ce3a585329ebb1d3c8284f1d949616d45284b2b8562407a299c53311012bf60ff82f48f271b3c9fe44f58f264b3a0a3c61d0c7e2bf200cd41b0032150459584f5028e4dda76bc63d0835051e0a3831727752afe3499054828f051c5958a61a836274a27ac6b709ea07eca0147bb884e183432b44f59656506c0a384f50d6e2afc53044f596560064a0d83170f761c0c35b86d109ea0eec76b81f70c423b6c84090330c0e07b41d6863f0c8a176a76bc3bb0a1e115476b44f589ea450c7ae8f1ca2871adc00c889510a2051c595941b2806178c2f481fb153647ec53e4b218c5e194a27ac5b3206616cc0a386b7164213d427c829b0c7e22443f38317056211547ae82f91dae050c2fb86050cfa402c1ef816d06620ffc13a44f596420a6c31f85b3112e1da444887e7028e006418b82b11eba0be40a1850d08aa4a3427a85210bee19f421183df26ea156a7aec70303ee185c7ae4b21a8360064595814704862c8478e4fb98116088c3e64f1d8d6e500a590c89510a2202c2f185e90bde08140fd8a9b14fa16e421386570f9a0f6c1ec84f906a647ca3d1c7030c8a3c720a3c6ab0f462cac00c941b0d6e450c5908146959b101c3034abf83fe500a0a3c3171e9a3ee40a38acd0a4e4f3455f4b218f46224c35b82df1641450e3d18f858e06) (ReplayFast.packedGroup 6 0x1224930847108aa25fc466940d12ea53e44b848cd912e3d443b491e913151c8628380411b72256c390926108e2254c22a89570fcb1ab48444721930e141e01e80410a2e4cac02085170a0e409c244862f007e259435491f511fd141e39084890c5e00f428387e5136e23349ef88ed89f25392466c6a929c626523f2c50729b625c4356946c8e4321fc76284890c5e006ca6d85070e4226dc4848f7512511c8643f8ec5091218bc00d890f12e23dd449b44899e021ab42448721134241a443f8ec50fc90a2635d82888fcb006c48b8f7512651c86780872129b625ea390c01b1e02245c31b8489136e3bdc4c844899e0200fc76d8960879b07fc39042898a4e1c7a143cf931e8e4f7a10ec3cd0be101de6488cd70aaa3372039c89510a22c8200fc62f0ca9006e00f861f0035007e10e804124c2122401f94eb1252165c76d90090b66249449994ff0c5e25a44db8895125a21442838653084e24c200dc0730036010410e926102321224038801f007e01d403b82891306165c80485990b6617044d685f30bf218243118f07070618bc481828712920c74138827b0caa217476288cd0fca141c4cc42878c5e51649ec889510a20a1c32a4289851223f4244862f043a0104930871d007e165c76d85990b82188c47888ed136e23d422a8507119a538447c8897084e1da480748fd843a00fc02090090b32188c47e42899366010410e900911a50a1e01e803f00820a1c144821f04462f745e98bcd17be32e61c38bb5808e530a4d9c4890c5e184c10d86bd008200fc76c83110d5a221c8648fbf10a20c4c5da8597091218bc2d986530caa108c13d89b2976b007402085f9264526ce00e80412646148400e85f30bee09c48e48416919b122446689b3117925fe4bf89750a4a25c2466c4891f4e23324d9c527119125fe2938529131524de35d871f0fca149c49b49698c5e50443f289379262141c49648698c5e182c864426f84ea3ccc137421d92fe1aac4d9896912fe0874283899929b6260c22584890a5250cc35886f900e601d449b94e705de5064156917d10e626b4434875d170925a6a19821d197225fc4b486a9176a3b64a19821d0a0e12244bf86b1110a20cca7486d6976b122435486b1008251b44428833176a1b5265ccf01136625a410e8489007e010403a80770b2e16642ed862311fa240c317850711ea26dc86b88f08a0f010422a850708e12ed6255851708e526ce28a821c92ff087428b8969043a122402094d912fe187c78089b308e2293c22a862f132a26de1d984ff215d25a610e803d008225a44ce896492d30874244803f008201d403b89b70c3e165c78089690b66176c4b086a90c5e23fc27c850712ae437486b895291ff1ac4020847329b211c4255895308aa1b548b5895685870b7c15682c28227011c08948558d1e3e4a10ed4331b72122438e86f900e200f401f804100ee215452089650c3e1664780875f0c12188c5278447043a23fa42ac8c909121ac4a198db90e3a01c401e803f008201dc30f85991e021d7c4c386090c46111c27c885512d223b44b086a9225218bc8c1888510fe09ec4198ec5292e1b542a493c490ab1be401e803f008232e46df89ad043b18bc2138c031b9a3a5c5da8653079a087442a4dbf8d6201043549105110a21fc4198f810daa400c255846f08921154229940512e132e648188fd220a18bc213921c927736fc65c82c11c6d122601f848912763b6c4b649b7807a01044cec5132655261e039804100ee403249dc61f0912261c4db89bb0d5250cc847899d28da2214419893aa86700fc02091f58b66165a49dc489130e24ec4db508f89123c044d88987136e26ec354803f0082423c9ef88851066165c2d9893ba83224ea847c5011dee2692806c47323ea11c2780c03f0082185c2cc498780824034244898712da36e601f8eda930f12244ce94e3134a0104930898709f641cc416888929be2414897914b137523661118db889133c0c46c8f03287253eca818453117a1ad446484af08aa230c29186fb08920104847847309f23c04a1b88df11a61aa4a1993df119a22140bd8813106612244545503808211bc847cf03287201cc03b908ea9f701cc020807729f554063659436a9ff18249b654fd80824032a7ac60b0e2150e6020874f287241b434e94f50abe11ba780cf0300e6010403b87431e0253ee34e86cd09a611baa7cc42723f5423e8a184d29aeb18448474d579aae0b046ba54f78d4a11c2a7ac04129e71a7423854f18d4a11ba4a1d053128553be29d815ca9db1b2c87654eb8c3e24daa74c92d05be2652a73c93705be26caa72c18702e1538e28b9026a9c323c4482852711f1537e1489348a9bb148484154db8a2e536602084bb08e53db63058f6ca9af014402686050bfa09e29d0c0e12741473601a804523994ade125828aa11b19441cb908c8f874adc43a41b7831e018402f87c3106a06dc16f85bc8f831f040875297a52e02a67f1877b01514aae06b817ca2b3456495554d581ee496aa69c3891f3553461c68f9aa97b1dec3d8805ca9430384a5e40a9a94202a2a67c0f70ee553360f98f60a99711fc25a409b8126026c0b754c9839e088c12587cca98f0b448c854c5826a4132a61c12127ad29f609a91508ef302243bc4a7994fa431453c51b5824603e48da4ffb8f363fea146c24d0519)))) (q (q (q (ReplayFast.packedGroup 6 0x3de637d93ba9edf0b448da4f65863e40aa79dc18302fe1762763c60b22ce50426e7c5cd0cf1372e3088ec69b6f373c6e5859d1b6d3c7e36286f098032f54602847f18013c5e15a89b09e0f039c1544f01a8124c1a77fc31322813bf618f833e9dd714642be4ee58b9a0992763c03500760ecc27f83dc9d8314341834ebf81f2052200dc01b1f9938de00d944a8bb3006c2ec4e0d80364af21dec01b0779373600d8ee48d07006c34148638036218a6dfc01b1ec936e600d8eea86ff006c1bf4cdd80364c9a1e2c01b0789324600d8fd8989b006c7e54c3b80364c22183c01b060d169e00d85a6986b006c77e4c2d803648c2273c01b09cd2f9e00d90d88ba7006c2e94bdf8036458a5eec01b20ed2f4e00d9046979b006c8274b2180363f82436c01b10d926ee00d8fc89367006c79d49b180363dba1dcc01b077126b600d8f78934b006c75f49a180363c7a4cec01b1e2d00ce00d8032810b006c042422197f208846e34999929221c24cac70127311a8e00d86a3056a0acc1058eea932309dc937498b8d3a1a849ea41c38c9219040e147f380360ea43f94987824a043a3dbc3950f6d24c60258930920b184c4824983819a4ada054c0d101510076157801c92ff1a9491b497b8a4a3eda4a9c60312a50f1e02583c6891313ec24449758e0a3e8a4b8c6ad294525b6354921e92d30c549be4965870e4aca4b0c261274111763a7906a82f311740bc495b8a7651aa4a0c3211281255e1c691ca8a1f1884287417b8df605ea4a9c5f92155253e367922690f71ab443d49498d5648024a3c6b12639250e2928ec09283081c7da493f80360eb40f88fe0926f4ad42a693589267076c92e493181b2534a478c12101ea120c1b691e08bc71d9c3f382af23e2178c17a48eba30a419a3a8c62306ce3b6c0d284710167006c1b384591ef20ee405983f68e370134029841911d61c6c29f88cb1182014c02683c1083618f446b8643119e504444a88910ece18ac98388a510a21d4483d88b88ea3109c30686570ca60a042da889f11b623c489988e28e3723ac0268053123210642908ee1125a232c45c88c70e361d44471905f12611d463a888da8e37231c45c86b112621c6c47149319ea23e9c38f88cf0c561b3c9af492d876e41ea494c453097e11b2492c04d00a624647e147518ea21c52491c053009e1b2425f891f88a6129248cc5f30bee106a48bc0f50242475a48ac0191165243e098812f0db1242646384fd11c5241e2a78da2920b07ec18794530e19105620a93fe9207124488048ed940e28042808a0e893704dc08b811b0936477246fc223297d234e00d8efe8f13006c95243c7871a0f1a1b6c789100602f4008836c91930d141c383568edf00d406a876e91870d1494948a3806a03243b2489d88a61b24803473f80fa01ec2ed472190661f6435b82df28320b542d993468c3f09341258dea8b2b30ec61a82491899141e36494928913109c83985231f0220eca0742278c1e07e4140822687e729144fa8317140d0f1e01c915c8223049c088423f842209c210ec32b21c501d600d804f200101c606780c080831d3c901403f96563ec4763403d985a092c6b2401d8d5a0c349f2401b9e02187c244801d137626c4038894f25a6122400e8f011362006c48f803d120a0a04318888710a20f1a01ec03d04f64d2201ec489003a01c44a78f011362188c244861f1376182c1868075134a00fc30f848913761ab401e88ed0e2500fe44388510c3e12244dd860b0036247c318803f008219542d9859480eb187c24489bb0c16006c48f8631007a01048f8888710a2195c211842712da0edc1f9407189123c0400e89b10c3e26ec30586ad0036247c318807500e2269410e89050a0e25b483484271ead087630f84891376182c00d891f0c623b6444388510cae195421385b30e4225b203ac4890036247c13d828126922412038c489003a00f40208071133a25b2038c01d047e122478089b10c3e26ec30586f70036247c3188071007a010403a82a9120a0c440fc8ed916ea38345f3821d110d08fe1058623047d007600d88a30e7e007413d82812692227245ec60b11530c5498c473f9e02234a00ecf0111a6237c39f801d1152182c18993190d8a1ab437b86470e920c7c828873926fe250c491893f0a42250415686c309fa112c0bd870a9153006c451401d91be182c39f801b1152228c30583130d5a4c64318801b003a01d418f81c112460b7c35b90a9241228242d9934e91530c4c00d891926320c7c4a3473f8c8e22a429a874f0e7d22a645486c529f522a632390f90a424e5c9a592a911be1cec35686f71e02234c46488a9117a230ca3e82ad09fa112c9f048df8c3e237a39dc6c50e751d1e362874720a523fe16f8e3a91fb07fc80c48f99b7623e45f544898c3e122247cc2251c250fce31483f2878f00fc020936d0b2e18241e348f5857a3282244c48911bd23c63a8913e8e4300fc02093548a0f00f401f820b24810f3618c83cc8913006c283848910fe3b1439089071eea2492390c51b0e41122639084f90912233635693de8a0f141c4668887226523362448507084e010401f862f0c1621448fa86528a0f141c244862f00822334520926112ea26dca7e898a919b141c00d89150e4213e424486a927be21fc7628f7512611c8628389870e42010423984ab0a0e) (ReplayFast.packedGroup 6 0x253630085fb083a037c20b83770d421a6ca4084a9169a25342a2854912a22ccc251813d010a2d3c4a887010c0617ec2fa8ad5227a451c14b8f4b04e12d3e38086030bea1c1437f8bad174e0ce40b28b89162708f454f4ad58e0227fa4a8c7010e0a28424a6cb4d0c0217ec20e80df082e0ddc25487010bea1c1437f854117522d3c5e2833717060ce44a6875f0cfa2b5416782cd16922dc409a9160929b2f1419c8b7903b6036c380870512a22534350869b0da21d64589842b0ca22f0c3728bbb094604cc09a8f3122c20b345b84b4f97521c0c38086ff14b228ec27e8bbf17360bcc0b08b50969b18042fd841706d2434c5a68ba9169e0c6418b8bc516ee06ac7af89f696ef180c2fd89d7067209c25a7cba90e0a28245e28f5f066e2e0c16689ec969b1c0c38286ff0a82149481f8a33140a2d347b585e311212d363818705140a0c5c4f94b3389262e94a628b4f05e62e52254cbb30e061c04350869b0c0217ec5329481166612a42518b47073e04f420e87030e0229942fd85f50dfe150406f808516ee2d340b0909f17ba2edc494875f0ba219f25bbcbb70e0a0cc419b8ba316fe2e4417982cf13d92cce350869b17661c0c3808a65290218042fd8135022e009c07f8b4d2696037c0628243082e124c1bb8baf250e2f742a181cb16ee2ec40b291751f722cca9a5c6010bf610729a4cbb716d615345e253478e021c0c29f52bb871e0d1495d4b6196ce15245b053459fd64a82703c5fb0c02105a6efc2312679375672d87331cb937466ea8dd103ba073c6ef4dd19baa37440e98e069bab07440ef81db1ba94cb66f081cf1c1135fe0e981df1abd35966b281d11afd3cb60c98f2c9b7b0af41608dbca657181c2769340a35746ac46453278272383298ec2612613078c0e052bd9c0a394c3288e5ea56f0ad44bf52b393de0c6c4ed52a585be06c489952938c861c147688bdf0d3e4d7a171c2e305ae049c36c4f17863a43344ba92451e2d004e12580129d3350840534bff82561dca5f1cbe31d32301c1e78bfe9d330f441e98e9897c73a5c60183d51d5923e647c822197c60882920c35d006548de9a78a08a4670d842cb4dcd8746111a623c0cb188d1d163a28dcca03b1ab480e52318af615dc913c13b01da1e2290fc207243b188c303520b9de63b1415883172415480e309946ea23b44747ba4abf88a612f4237485f8df6109c1d9865710be3d8c55f88568037013400d422f845e48060ca81a8a3ff17ec300841aa3eb011c75b80bd00021d928f4c1311ff1443e37b910ea3c327e416f8a4ea3bb01fc9ee51638c964fd252ec02922c5296e52d8a5ca097066c0e24a69a09629a41c14d639852358c1258d6c97ef34dc1698dfa95171c745408a8a9527066c2d84a8b97ee2a32540ca8b0a4a149c5404a8b9526148c5454adf8d7a1ae435d8ade94eb15546a74a5d94ba29d28ebc3950971472e2aa8cdaa37f038404251858a7e45f6323873a97c329945f08a44a2d7360472c85551ca945a61db86430835459e0ce821922c7009c15b516180a2079c0424933825e24ca8aeceef28752fde2948a8297d310f421b808497c34e9c51848d997ee236410f822517d1236646c8be0a2a746fc757407d80fa020c154514f8d924ff26a9cd431a9e19446a94a6594ca28ec2918a2e94cb149c2928a2294c715342a58ea894bb297418d8a6494b7296c5314aaf955e2c3c576831515952abe8a78aaf06362b428a7c319062e2a9a8a4d13d13d9451e18b89eaa27b0c6418a89fea2671af416a4a69805e00c415b426984d20ffc3034a6394d20c545314a5b86320c5c52d4709876613ec27046898bc21a2438484dca1ef18f424e50d9884e45a2855c51d105a5012847c143211b143483bc3c124a941ae18c887aa09f0c343568f3c89a3062c0c4904f0bb213442b88682a09f062c0c48c2d0bb2110c91950478286080a813c52320061944a07501983b64852423c14324a911de35a8847106644f42cf84770da9403e31a938aa01b0b7c35b86d89c6f0c1471b5007838207940f386ee990b329c1988c84a003020487b429d887e0a740618fe1923219fa7ecc61123fe41ca7e6c39106ad0a4e061829328013f2e9af89a89f93048c0ba4aeb80322baa7e1d41708d93cfe25f84bb14812bde0f781eb04712bd6093838b29952bc63068851268a17c2572cf7723b60ad46dc45e3861a178a1dec15b07792106292851d0e461c94416914e8f8300dc09480d70ec902fe0ee908c8027073c0098787017e003400787c08e2b0c648b0410b8d7a1b2425f903908a6141c16d85b305ae042c79f427584220c7413a451d8a4a225c28e87228c331b1c2e086ee8a3b149444b943b0c32147435e89f88c33225c444852509fa452228ec7150c32147444b85250e46210435d8ae48e2b147429288971f6e210457846198a3a149444b91570c323f2457b46198a4a225c8ab888909fa3f0a28ec7530c321c5428e8525112e455c57a84f911123f0e391872510821a142ee870b15ed2bd627c8525112e50ec4448fc31f923f2c39187250d0a17743858ae515e93f2e292889722a53f26292889710813f0e29288971082149444b872509f2225c44485250bba3f0c8a387229f87149444b8fb715e12b962e38ae49f6f18cca304f37876651b427f8f369f6b49e405d4fb18756111a7d1c2812659)) (q (ReplayFast.packedGroup 6 0x4520e1c10502d5068617f816a831b324c6464115932a4aa4398933105f60c848b340ad859a33c201fc05f1745004664f885280171d3c1d2846708d21d24008803f18e611a423380110c9a1d2401f80b5027e0cec549800a807f05ac197873109de4a3437f40118c9a2c140088749230202b40e1827725ee4aa4a2b807b08ce1d2413b8995217e11d403c83a508d20bf437f832b064206340cd8115197e2ebc01f4115830a035c5998b77022a00340d08c0f05a2304a0d0c0d702ea1ec43dc94b105060a0412581a1192d2dde06b88379ff63cba3a0ca5d0d4d06160948bac822b048c08a8174815b46043268b050022119c23487490e021d0441b8069018e039c05682770e7e1b344ca864106c216249fc8185020e4b5c019819d05662ce49958ba7007f290452189e11396285c50389f5062200fa0c2c71d0a7a061241bc7010b122de23a0c46708d21d240e180e704ee51ec366870102d6041c4ca873305fa4a141a58592830b2e9c41b94d50309070e2348bd280231d3c008827b08ce11a43269457038616343a080b5234605ac97a84ef067604fc0f98c7489df1c04399831f0e5a0d2c27793408e831c043269457038616243a484670c8e3ed413b93f90e7e004413d833b16721ccc4a741c3802209ec1d281c303ba07547918da51ab604fc92380b51341070e008827b074a119c2348749038602d40b591d30dfe0cec09f8c728dff1c0418f872d2845070e3268b05002211a48c08bd3074a119c234874900f609dc0e186cd132a12341a590bf0b250d2e38085f30bee1d04277831f02d6041c9d141c380f2017c0e18cf9166632320e1c6510dfd017e06d8b7680231d2432680110e9e0e9458281c300be16346aa81d7238635a202fc05f039631ec6d28b8900a204fc05a80848387072c1d284690e02039c19a8a931786474c0b58cdd182201ac04a8291045a08d40e192250c0e0d2c0194b8980be35c463d92471e4100463a7801096bb07c45b8401196ba19345828011190e2ec42c68b8880231934234874901ce2a4c0084b5d8e922d74326858d018e2a4c6438b899aaa0b046b54a93874a119c23487011fce0cbc36586411e2205ac5e98625020e08b411a8361243a2e242068a9296bb1d3c1d287491aae35fc6b4813f16b9355e6bf8d57190d35fe063846900232f4c005c231046a164a003c00b000e0042669cd991fda4a82667cccf0ca2334a6b2c1251911004601d87710efa0f54941801121592f066b28bc0800f1df400346ff8dfe0e246cd4d6da5de00ca6b2c38f072e3872649cc870ca2324a6acc4230dfe19445d84d57857a35aa66cca5d02b92efe1c98cd891472efc4514d419b262ed467c4d3b8e021a9c9c08607033a0ada60ec049008a3072681c1e9273a4ac2680c05103c6021265fcd031a020b046894c9f9aae0af415f8d589933327c65f81d91931327e0eb81df193d214e4298c890576320a681c2bd057e340a5e1c1cb1786304267ecb3924a133ae8a88d4294c7298c8a94cb1841e081c0d44caf8c8e4d0263dcc871aba35c40e98bb098eb0eb43728b710ebd31ce95484d298e3035406c8bda9873535c9834c2981124ad25d2c0d9174930960958129024233d2608cd7f1ac92f661c783569793384c70482bd19692f1e02691be978b45c461e4bc380a202125e0ce270726386a5dfcfeb22e52eee1699190976f451c5564bb397662edc06a80cf178d2ede5ec80c918512ece06880d901962f22281c4d70a052ec66b68d7119e60e5c5da4baf98e2154c63a4bad825e048c6354ba7974e38b42a68e22974f154c2a38e24906f31ec6588caf182220dc6594ba5819631625d1cc2514f630e20c2cd3b18f635046758a7b252906060c081850109196e1d684d28cb3196c2ee8658971352243208b8900652e562a98e2897230ca48834b89a4f24bbc0b44b83824a31e24a6c343027a25325abc12916ad2dfe21392e696f3191c7da4b77819a30a25b8c5db291202125b4d27f08312d9e029839b01092d962aa91d68157088c0554b61a70a1eba5afc38d17690d3e1a7847096bb134c19592a896b70e645da4b57825a048467d4b55a95a02f25a8c123026231ca5a7c04b29a12d3623e925e9693038c6e64b47859e0b446424b4381d2111a59fcaff160a0ea42374b3d8932047259cc33b06860c843af495181163a6237fcc93176a33f2301c61b1f7912a630184a90dfe153459e46ff967e12a63018e0709524d242a086ff12a22ecc2aa8bbb073e1ba409f8b1316662d224a8c5410a9615345d7839f0dd204fc5898b33168d1bfe30186ff170615345bf46ff8c061bfc2a682bd17211bfe15e8b9a8c07381c25493490a822d7c5b38b610a8a2d9430180db16aa0cd459c8b5b057a2d5a301cb670e061c043018b4309262f82301c60316be1bfc1c7846916b91bfe5da8b388c070e7c38086ff12a22ce45898b43166604fc5ab81db03be2d543018b689667134c23a925e96270e7c2498ad58272134a4a8c6e50dd22da40ef8b568c0719cc372875e8953254419b84a90c062e6a254c4a90e061c04532495189521c0c380854117c22f124a6c1830109180e5c182bd167d12a64a683130c0217ec20b836921a612a42fa8331065a19fc4a886030e062f145bd8525146628d4328916c92a315145e246038e02180c2fa87050dfe2f045d081651625) (ReplayFast.packedGroup 6 0x37cc62a812500252f0e10785a69783025405d43b9877249042474bbf84a2374a009c2d100252ec60e0919a975f04fc1774bad810646ea5d3cfa529e52e8e0f88bc68f73191c3dc461f8c3e16525c4c1e320952de62fb9102962717cc9d84ae7935a2b9a0c2c18516f115ce3128649279d002e2b9800b06624aa2573d449006515ce3a485728e8326c420d457395ce002c09e857306620ce48d483a501062c4c3a086471712165c9238cb104e12e261d2808304ee031401481a90b2d2b9e005813d0ae61d048d483a5073e481c2c8c9190b212b762908add15cd2c4e3a4800b027a15cc3a091a9074a318a573cad9084e4b6256ec9ef084e2904573906315b92a766ff8d0e9527344c71a82d31bb108de11b92c094e7270c18689d293232a741868a72927704a47ce448f806626b41a8400b891e240c00547418dca196a247c00b0e921d3c589874108ca123c88047b9a3ce50ba3a0d26302d51cb664f8c8319120aec645448da7523cac93d446788ce24ec66282bf1b85119e49d82bd057632721a5c129299d0a5e356945480171d2414b800b027e119a005c64d0e021d240058297091a1ccc395834b0e8211940b3833b03d2340c3538107075a162c2ed8197217e52241158bde8e5300a43dc448d8e5a1894246829700161d24394833b0c9a26440f492b102e200a401692450a1a05724c8c3ad1f311236005834b88d205c214bc7490696159414b848c8b330794825448d8696002c3a4864d091a51cc4c8448d86961cbc39587330aca002c3a4817108d2123419d44efa53213ba246c64d171212341a684130b2e49a4875859926ee2a4a5c4c64d0b2e0eb47f385b121d616644b089189323159429e899096f330946b28c66800f0f540034b77820e507259cc02b26851d0600581708e53002c0b341c388320e7c0e1434b8e9e19343a4872d0e5211a41a547298c4a165c2cc91bd0be643d21a5c64d0e921cb4312834b0e52165c238845323791ca632686251db61c048cf92a90e5226447d291bd286a164a1a5c6250d3e1a94954834b237a164a396c00b0e5a1c04398c31f02e246e40b881670a1a041c66c446783d60bba1a6c39f20b106361db841a8017002c0c6874f0e920a5e29e825d827e134c008c08305dd002e0c687330e82058c19d800b08124944207829120f63372005c01100fe0634399872b00161d0419d872f0e92193412e80b9052224da12ec33b01ce058ca7b87010c9a3374154908504ba0faca328cae84bb058c326833b01ce0aa466e834d04f2491c76d4011831a1ccc3a0833b02c60044026925117ba0a441d6903319b9004632687490e9e063439987310e820cec073800b02c653dc39794570e020a5c59c8231045a08d414f90e31936181c7068c7509da4dc4782846716f20e14008818504ba3e740ba8c9916ee1ec25bcd28727452ce63268b38852f19343a4874f031a1ccc39887410676039c005816329ee1cbca2b8291210a0a5c66e8e0d18ea0d349b88279038a00b40b186ff21e64e8a3a0c18d0e661d0419d4b5d96ba38f469182d11bd12d765ae8d15059a34225aec2cf05a6376a5a3c2cf05a6377259fc2cf05a6357a59cc53d15251cfe50b873f14611d063268749001606340b5851b16721cac3a04b39860a24da3a0c16b08ca146c3268741126f039c4298029015e4c3403e91dd16ba165a429d33d1bbe43aa3a0c70105221d0499e418d801606340b194f321f2002c0c68163063e1bfc23847d184321ee6016815c8e7f13fc52146ff88b211549d1418d8e9e1d240c6832b0dfd1cc61d48c728dff04fc177808318e510ae27d850114710fbe1f78a17140e2784521860d26310fbe213855313b6280443d8a1e8707468c20e434d8bf20fba0c6c74f28ae002c3a487010c9a05ac28d8465167e1cfc10d834d06762ce467e83130e621cb418f841d0bee468c35391c1250a03cc0c68283030a0e0c0ba87b10ef6214c60b8c7d084b02345aa4383830a119c0ba84250f621ed43bd81090dfe0e0c0ed81cf19490e0e0ba87b51f3a4afc0008c15126e33420c6c467007e1ee41c1818d129e196c08f842b006e04243ca87d1168e3e6c14584251ac52d1e0ed81cf1abd10ae6338c89181a32145a38012884b10ac2128a1696ef1dec277434d8e7e19340b5874f08ca2cfc19782910c4a4944323841d08324aa41a6942a84bb0364065825d18620b0460b473f8c9a05ac3a78465167e146c00587490e0246045bb833b0e621cb420e85f71f6a1a9c03d80c704ee42fc3c987b90e7e412c2338dd1030a326c0ba8f9d0f622f043bd84ef199e0e3c5df4b77a3024cf404c90f0952701f48ee84d28f73193401f87b9031a490c2ed4853a4f64b3c67647b9875a0ea401f818c8dff32b46558ca303a24afa277d2cf197d0e0e6b48cf31aba531c643418d87060632233c04718390f860cd80328707364c6d28d591a81070e32381a1883a10641df8382822b03649b2400b801602e40588701022a1cbc99884670e561a9c0ce8469034208641f683e10e021a9c0e18d3a8507035c5d14115801602e41d284670e92045409f828325521d3c26941158e9e045212ec0d9188d045600583ed07c202e41d284670e921c04326811509a601fc14184ef016e02e419d825d055113be31282ff9f4a5232141c7010e621cb418f83212662459c35341158e02))) (q (q (ReplayFast.packedGroup 6 0x1ee213bc0a302d2002c00990cf0c9a09dc28d81c389da070c836925084ef028c39f81690016004c86782771ece1ce4429c85307ce53ca429cba723591ce6009800b1ece1a748798647226e05a4051873f04ee433c3268739075241b418f925115f202ec1a193a3027e469c94381eb239d1ce6009800b1ece1a7487990cf0c9a15f40e191bd2302305c313842a85ff033c06d8c3c84ef09dc074857c82d3214c28d800b0026214c39f932f00161cfc17f80a3002641b413b816885ff002c0098853219e191c39c82ff29e51cfe005801320da028c867873e82d3427c0b448538026002c86780a320da1cfc429864d09da05c2429c0130016433c051906d0e7e19343dc85170af91ee613b87b88e7f191c90381c301be031401583c3285909a6134809c8a5f0ea461844ed875215b461843ef8252048c63c40f1825204bc66040a38026002c7e0402187520fc2009c01301e2058c326800b002600841f783ad18e603c40518a7b1f761b2c27680b90e7e14bc18f93a28e7f29ec3208701175a0edc3108edb0b23480430344ed8e02041a051c64d0016004c01083ef075a03c404a87010b224cf47f3822d1f761904365921d09da028c42982fd233d1646010800b00260fbc1d68c7301e2025439f80bb00f6164239fc02107de0eb4639801301e2193400580b5012a1cfc265928f16e11cfe3808c75237a188c3658107269a2b9a1f7c01301e2058c1f74591975e0d0a1f7c535206603c4010827700262f04005864d188e31d47738095239e0d3411881550e7d0d368e781a515cd03c601080f10a360d349038170869b03c4009802102e231cc0b083a507e103c629a945701e2004c380894d0e6a14ec08291b900422534190864d188e03c429d834d0626002c21583ee869b2534010864d188e004c09e8c730cb60d341d28321247616424a6c021175a002c52e80210016004c6398161074a303a078c0f100422eb45d7801300421934623894d00163bf24a6c13d02c20c7c60840218a6a0082398c2d11bf103c62af856702e1008600980f1004219341d4853b0d8a191c5a183eb0e022efa232c0cb01a22f2a010c53b00261b14078800b0e620ea4883831f08ca3c0c9768701020e057401086eb0baa2532564c50109f62b1a55acac9158213fc55a47318d8a002c38086ef18920ca43984b779c3234446eb8bbb1969119607883a90d8a004c00587010c9a11945bb91b70c52191c29d8bbfa4564d025bbc6eb099e0ea43628701067a1cdc18f8239068607b407686df09d62efa36fc62326811196362801300161c04377910706520c9c18f8239020e4a1435384650dfd0fbe1f78eac820b041466c40f198920c7c39b80f10d8a004c3808b7709d613a423881070dbe0adc2c4819d26552dde2e08107283a2ce49a0942b12310fbe1f78db081e3002c36280f1002602543809109063e041ca7740f198f614ec00586c50dde0bac0098701220e191c18f8327190e2ddc0784c878dde028c09f8e0d16ee106a63dcc4900161b1462ac3290ddd3126362800b220d004e29a80129827360467f82d11acd29ee1d685db03da3b6a534c6511d2d06660cc81c0845f04840958d1a8027004c3808647076e29ec5348bad18260fac303822f1db5304e009851b125929a60098a7b016e0edc323800b0e021b1426684cf22b63c0c9288a690836002c26684cf0c9a2c14781915b017202c428d87012366086401285d295bb18b431889e294d3014c7068a6911a6435253dc0130a3605ba4e9c62904792586091812f1a35254669c8d110ca234ba141c6511d2900fe141803e926f0b4c1688e42813f34a468682cd1a35004e005864d0026157c23489d3175a027c0b38baf06860cfc1908936813f002c00989d30abe2eb428691010c9a311c2348ee7027a0594639865b069a0bbc85b809f065a25442c8864d18f6318c4b08a7b084e34bc66d8b5d232129ee9f48a4092a33a1467482bd1cc5027e19e8bc918160c8406981c712a237f4328809f15b929765d7833e93a7004c234846500161c0436289d302ce456c3538a5d10a6004c2af800b099a274c0b38f0324a2193457f83430dd6312453d8c129893369c6a78cdb174a12324e9c4cf099a1b14009850d08ca157c27c800b1dce1c040b2915b1e06060c8c28b91065a1bbc5df831303da23e411c89c3137e21ec4e949519cea34bc6018d4f19b6088c4a84013802605aa39fc42b182d004e009800b18e60e9439f832d181f53cc883473f8a76002c0098567027a196c3268c47190e305a009c53b02d63224264800b0d8a441c26784cd0a4219341968f031722240c0c186ef0e7e4584009925102dd004e6078c551c4603340094c0f981e31246ea82bd19c53226264800b190f3b9c2154c8598fa25ac27d899a990713ec5484c7d92ba268c27f898c98f728742da8a1898172fac6058651180531d6037806b09a5304e6a98c13091a30966128cb498e7159c8d44c478752158c618d00109a53096674865119b530760ed8f9c982f3ab471786511d7530568c58c3c8e7f0ea4223442b8e7e10ac50f84fd14292efe0429287004a0adc353461f8b9602122cac61f0b2a2efc70a4c139b6a35ca608cbad04ee134c70683a529ee3b448668952981f278421389da8f73191c38081c3013a03142fb802b290a50ac3dc4c0d89fa3f62009cd2d1ca2) (ReplayFast.packedGroup 6 0x17442e78084851b02341464b2799ce3a0c46fc2bd1cc10a3e111828f11bd2c8e4d0919a95f30e9c8b04a7385364bf2535c0ef0cea3ec2370c6e10d4d214e6d985491b4d198e6ef823100524c3210cc66304310fb6167898680bb29cc1858311141d016e96b805b00ba0c1c5f04159935a43f4019405d82d6016c5db815900ba0fb23dbc20b28490fb66d7817119c23ac40988e7d1f0e43349288c5f019605f415e87b11cb61deca3a92cf1a6502de5bc8b13243d017602d805d02e2055c0a98705176e11cc96387b7016e0d8c1f6835d006608548f191ac8f6f0c1c215405d82e2016c18380b90855016e0b58b271786050c0ac8b0d00ba016c42982af03f60bdc3f7888b0f6e3b6459647b79db22c8a02ec159164e2c345db8d8b00ba1ecc7f78e7919061edc5db8d8b1cf2326c3688af914d639ca64dc75f1d051ede32684350f6e39ca641c159164e2f0c5db8be1161a320a593cbc317c22edc0ac933b164e320e2158e7c978743ec5dbcca30a7d2d561d58b42959b0cec336833e87cb0f945664b0d961a0c447fe4b0d952e0c2c5864b27940e0c3452140039d6e47d43b28787000645ba57dc0011f391bfe7598d3508fe3a820acc15902d519be06c91b4843319bc1518c9c82b305c40ac8219120e0f9c23942198432056437f890682b3056429f46ff95f605c210ed0c5190629e210cc159043a0864535434d8d3a11aa10cc1590432087629f89068433086430e86ff09da2bac351821c8433086437f815302ae0d3237fc6ff08d913ae5508a5280e701cca1d415982b213c20b4c169159e0c34508416982d22b9c18684ea954327e418b8a0a89d74524550415982b2241c275846c96373adc3d74b158412509c2d34b0f81962d52581cbb713b12bee0748bc095bf2b7c3914ad980fa46da0acc15914d705c4582847282b30c1c0ac467184220c747e243e187460e741a842198ce219d41a1419d95f62c6c00c8ad882b342040ac8c9b19b905662788c9b02b2331464f4159961e29ac64d93bd198a32c454f8159065606740b4830d0622270a0cece8d1d1215546c741699fba283a0accc9b277a29ac6628cb1153e420c290863d07821d640ac84550e060cec1898b0302d2181c33e82190b66067435386af0e46224c419830d07c105a630481690d524512581c3132106148431e8143160529ae5358b0f8c7a0f043818617195a2f0c3034a6b993633145878a6b277a2a7c84185210c7a1d640a18b031fba23b2581c617226a19f459385b30e46224c44888330fce2c0a535c501061a0c445354b0396061a2c66786ab16292c0e6688b0320062c52668c2af199f3fcca0a82f8998b10fc5e94b17962e295265fd31b0649326e2788c9b0412169c656c3612185328e22a846c89cb18bc77684e4920f241c6514c9f993e5262575caeb195932c673b8d890aaa39c2657c69d0dd9328e6518caf0a9615347524ca39b5236bc2a48da0920f328c4834195832a4c32587cb0f0aa2154c7374caf9d5615547584cad9b623acc2a58eb889e311544a684f0995707747cd4c9fa92a36b42a78da6920f327c4838daa99371c0c7c74aeb95d6326a651c5430a8e15146cf4c9f8aa2154c75344258196109264ec0e91f69326e6d985511d692c3e6c3854f1b092bae2a185471b59016e02d8b0e8cd72bac586465f8cbe19aa64cc61d1ee1325e2fb85fd0cfd2c5e507801913f92b3e5678fe5162d324e4fc89e51416294418a887a95d72bac5964b39940e00644fa466b8cd6181a564cd2b1a7216746864ab78e522ce407f8d6c95672b2455984fd156d1dae30981fb0ed53236610824b1a19322e0ee81db1cbd32261d683a90d0100861d2802095fb013402984188e233a848f58df885eb2bf417a81fb137d1a2638886890e1d321e7a88fa698f7186c9c3451d8ab21da428e4c758a4a28d2639c37b0065315e06591b49893526c6248da70a8e3aba624c5450aa636ca623c60b1eb253d2618c60b1f2930463058f5729e9303e317862d14992b9e573831b13b1092681d8249049a30da5f6c019154d2efe1a2838706e12eee2a68176974f1ffc1b84b71a54230f23d0cf1d14a90db643a836d0f4102f61fc80bc96cb032c0bb4b518d52460a3dbc5550f6d218e28d886295f304c45b24ae7862a451a268c75909a10a7631f829c9517183c7d14983839e260a02fc0d700bd1a5e0948b50877f1d5c7724179877e05e2165c69705951e2e3189116817f036c05f46018c5a52421bfc6cf06fd0a0e1418e8a8bf717ec300842083eb4a140fa419b8baa1bba060c24d019a03043c5828a832f066c0cb81f494d33a6c5348e1e95030b3c1668d0a94f7154ca5c4a5d81aa45624c8ceaf1d7a38c24a6d0770a7d0d26940834929e5214e5458a81153111c60298033135a0d24238401f9e9e3d5400f45c58b8a3e921eacbed07a60f5472247b98be617e4138473f81b2032c62b4739996633943288cd68a5f384474086511ce513b60ad853e87c3280c5068a070d56400a0d3c1a7239d09de029927d06fa0f820e1d1ef0cad05a61888990814727144f789db1432280450f830f11f9004e051851b014605a40058013219e19347e081c2814705a413b80e70016004c8678f6710a6004c00580a302d209dc073873f219e1934276857d24da14bc04a8bc11bbe473a297c73f02d513b6867852f20da)) (q (ReplayFast.packedGroup 6 0xb7c68d8d81184e51723e8c8452791197615190cf0e021ca43e89315198a4d3c206865c81c303840628413005242c270ec32f063e3b9c5074c55863e22cc1978c55061a3b9c4714c55864209ec45688a5291223f44674b099fa642744dd4a919e763152536c6b1202a10ec2d9858109561a52185c30b06220c34536430b96120c2c5484e1b867e0d0c18990249c2b013c81e4b4988422d2420b4e118c8e48aa703d051002537fe2df9011248e4b222bcc5170af130ee18f8749230a30ea6fcc31b0d7a4e4240bd30f2416516a337c6c908a61a9a243c82d0ed2205c26f85590aae19bc2434b15962a3b0a6f9c127232537b6354922884e732dc1394de9867e52841a14c3b863e44aa581cb03227a284233cc20b212a058c9d645cf8c2e174433c457f8e9610ec2bf448582861212132c75d0c2e09942df90230b9e30ea6f1d31b07fe3f1a53bc6130c2229da6efc38121a6401420c85f700f20272639c31d060a4334922815302ae31cc95b4ddb86f64ada6ecc6b7229930463188c108aff14d42bf485da626217211fc64b047d2276283903903e622726eac7052072453c6e9c13727c529fe309861114fd373e1a992e69b87243c90a481181b620426dac34506e136ce0bd87129b2f365c7c94bef87822fba572c61d04162b926d7ca2d0a5228e26d6c9f30636277a6cfc6a927be2214419888710a2182ca47896d0c024ce49ab8049039e10a46cf4dab8766182c37b93df1e6e443444342c98d524f7c44288330dee18b42da82c912d936a63598d9a9b4b278c18c8a089b3f04cc6ab41af835e16826cdc62d278d365e7a388cc9b27283418b89fa9b1f1ac436b489d913a40e2272c52909c9362e293905c999f333c20c4b2383e62c8a10ec5410439323e1568d8a845f0b6c1174c83814a320a5dbc0ef176d1de606487788d4718743514af38d622bca348c133191d06f632281bc8d0b13fc7a88f930d0a0ecc347938f09b90b2e34882ca97230cdc5c842e38d6e0b8a42fc60d10bd362e18d92a49b1349149494ae58e0a2b9255ac1db296d2ace5598ab484ef1a7c13b428f81a60a3a5d3cba70ec9361e1e78916990b146c6bf4c4d81de0ea46264c7d98fa32147fa850112b12b4e1d4856d236d2ac624c811a8dfb2b4c37e8ab09b0b192c7804d7f80de01a42234d779912134a651c45521ca328a33fc40f0c7a1024970867e8cd33a2c2aa8e8e8cbb1974334409f813e0b3c5a34d71824a04bc67f4d6d962e29626b0d3471ac135ae52784af145135a64fc8f15141533ee0978cfa9acb26b42364c9b99364cb2554caa9154612bc5534d638c2e4c8a67dc125026633ea6b0cf8d0a7d341e68386b70d7a295a683c9fb0d6227fa4c1c63d0c0e0ff433f41139306341c0894d519ac235da531ca631aa135861688d60926f37bc49b8d28849b09344f24b83a1462e0a58ece7f1cf6153c73a4011810200420cec19d1639357e260814092d3279452389691415319e4d68c669abb163411c4d5b94422874500801913dd355652789f914a60064505489da29e141c44e83a100e9350635892050db12e0e6cb8c95185e33fc1b68d9c95e71adc579422f845e2e0a66ac03700763352683ce43168f0b4c6f04a93968e2a4c68e82d11bc533d62328c8317b52afe1d18abe98cf0d9c23743af897a0ddc1d74983824a319a3dfc1cf0496260c0da87bf0f9d09261248e191bae094461e4cb78bf2406a652c5491c552d1e54982cf059a341a2d2c5a529512a065a38a811a2d31ae6358ca505a632da656c6a509492bce3598af298db04ac6364b57a2f235546a046978d2e2d5a636c12518d907d678c81f498cf0b3c0894b5796ae32b40938c6687074bd41c14c8f825604bc647461f8c3e4ca2261c4c50986021230fc5c90c3d02b60568cf49ab307b40d44d57872a01626aac54b0a9236122c8c1ed0c4216426a9c52721b250426a7c4af2019350673985551b1534ee41688971ef530461408c109a73112c291817a9a6712bca474d2d895e349e355900c9a471ac435482869a2b0e247e74d138eb24f02496d033242224b2687c6171b9d342e5d1841c89cb112c2724cf98b6a33e2684c5830c6a3de2681c5b329491a1e35d86868d1b067c9b046878d7a1a32114c60f050207e411444e38d0e138a571d1c1239d1bf67ee8ace83771b1c2e581bb24f906f60de85cb26511a5635486d48d1b1ac457144e38d261a3434a86fd09c502ce76d8fff034a02ca67ec6b1270506fe32281bf0b6102ce31480b2908b211499c4721855a1c8267cd3c9108a2a2a164d357059211da676c62119d911362c2844d10d533ce422865299e3190c9944ced86ce4c8a674ce7b1a4211f474146fd8dfa4dd2672c63f0536336e3ac929e90b7182c354862f28aa43244438885109220cc2da885b08f61b523edc6ad221d0a5631f82950fb5174e1b385d299b3390466c8d26914701144514cd985a237b22fec5f70bfa19e266bcaaf1ccd334634f86ee999f521c76b4283850638621a7d42b1f4a0d3a662d48327ed32c604494c8995b1a5c5ab8c8e993707440ed8dd6990711940648c2e98bf28e41868a0497ff076c0668bfe9647020c03f8b22978707ac0d4472d8e5a15542334bb78cee37323e8c0a10fa129d699b911890a7214c5db4a6394ea34f2429ca6310a52ede5318dac965b034c0ed828e8ba3) (ReplayFast.packedGroup 6 0x11d4a3a878d9a22100423f8e208f0711ec93d878f1fd610245e2457f8f1a45c223dc57f08ea38c423e8d110a9605cc23d8beb1b76350ca3a834288f738c42a58c930afe11ec7108b7102ee1ec43bd8cb5095633cc0b1878296e303640658b711c5115fe718854b192615fc6628d11196a38646a18e132132388e15e8e089c3332d407b8e1900c21e4270cd4d5196936ee65a80f701a2496a2bfc7a50f36208c2bf4cf3a4f6350a675cffb10e9331643a8cb485ff30f4200917105fe38a2652c48d19690e760818d1101ea32d2081c135209a040c7148cb5073a04b40958e2b1c120ea4652439d996a350c07b81031c52213c704839d194b384c0818e2901da32d409a804f010a07ac662439d996a0e8c1ce8e1f1c4226568d58108909f33cc65a4103820632d40b9884f1c89040e19e8e19298a04d440e8b7b022e4594080810306061a9c4ca849b092a0fcc6528e30998b0b046dd481d9c46344440e8e2b283e350c09c84bb22a1207665a84ab0a2e38bc7118d110a82391409b881d1ae615ec2c08cdf198a496c93380f719d5207672285170956388c688804f0a8220749188e330732393c23a92652132350a727ce232442344240ece231a22391409b85410ad238a41ca881d1a864abc9324e4599e6382240ece231a2214c453e42e58f660b9440e4ceb88ea33aa71ec1df169d38b60b983409c47061c7114e2782c6350a712d1972589388e6b98541196a36ce09194bd23312dc62028c3c961311d48f44af582622fac06881770f663fbc57a8e210f5e3fac2098b708f0738ac71887831a2211f46f98cb48f0732d43c18db318791e0e7158e2f1c62154409880cb16121e0c92d4b4d969a344270ed3a90f6237ee3bd92ce9bd3118c6dd4db382e603fc84b8de899e70af47094cdf81b2032c7148409187933161c584011c41324e0948cb498ab058c7174c27819645c2602c6171f692d9692883ff26364602588c1f313392c262a38b64960f472c66f48bd8aaa395a457c54d0a96393a416cc0917b6152c60247ed856a054c84a478b83f20a043c5465d8c6216d467993c88333190c7b486071e96066230cc9fb0362279a2e7c4bf285115fe3d784b500c205da231cf0b03263ccc9b141a185e63afa087c0f905a6043a070cc3705a23082051c8af01c231541938321065e0c7c13d8619093a028c8ee81a120a2004c26589e5147e118c29d8c271469118e867846283430cbc19681a10a6a21120d0c32f093a0c8405183270c8e414419687010afe4b7c0a080810c8e1c044c593e727aa11bc78887351f4a0684a4690008aff0c8424e80a30c464772051c32d18aa15fc1518313065e0c8419380e1115e186482882b1063e09ec051853b28ae2c2417a87eb0f8e197452189e11396173c0ff86131dd1197615182b105ea1fb4416827b160e197445e8a2d147241cc0b5851b143d22f615882f50fde222c45e81ff0fd61f1c58889d11392271c35b86a908963bc2588c61326cd2c26151805c960f0ac417a87ef111622f447e8a49149649ac4e648bd93ce27a493589be81470ac438090cf206a1c5c051805d05ea1fbc44585cf117a23f44f3910513d122f652491051495173e4f088fd147915fe585857e893b127462a89bb08720a9c323832f0b9d12761979051023622bc0708c55064e0c8418f832d161222c445e8b110a76127245ec32f20a2004c1968c5511620c8419380e1115e186418f88bd144628c451b84af28ae317c73d48bd865e4144009832d18aa22c41898321064e03844578619063e09ec45e8f670a422c1ca2b8c9309f210ac0b880e701720aa402e81f12735324e6628c93148621ec4f04cc593ba21ec5164c93895e0b7c72c4b0793ce290431881ff10be287482d8b0714a922f61979051065a31544588321064e038445786190d961cd478488bd13ce28ac5208a490a4606c46fd48bd80263b9c6098c93148622f44f04c9395d6214c28d926d236e3eb41ce8c930a9637da649ca270a4628f2584c61904f6279458486cb08c7291c8f08462961341449bf9053146a28fc6b58b09184e273ca2b8a51061e39ea613cc27227e2942613c70709fa324a584c4d30cb60e94631807c8c33414413d86c522963f4c84e8b091e3e2f340098a51139e279418788fd0c32291a24ec64726fe256c24e869d073a41d48db4b11865e528499a4b0b8996131c4dd48ff8c8e4cd4a2f90f2915f0384190831311fe519445789d713e62c1e27e887a915f0cbc1968b07115e27d2583c8ff01c20c8418989f90c162c1c98c8aa6960f27e4197832d11612c06305931913ad29c67da81669163414429a88b091ff0cbc77389fc81c30c7c07089ec9163004c42248af8a2e218621d85350af90386193832f063e038443088af11fe1d1c8288fc10a7614844588a7116162c041568b070622184c36186ad089613f46d948b18d8a22c247fc86101c2452c3628327065e0c7c5889051116122be0708c55064e0cbc36288ae9163004c37848af8dde1bc41d68fd31799218662a80e1065e0c9c3628b0881c30c7c506832f01c20a8c70e8707064e017447f40e19c3a0c9c190832f063e0cb418980e0908b145c2bd40e184f628344ec8a0b0c161f4450480e10e422182070c27b13b2182c3e88a090d96190486780e10c6222c445786550cae16cc2dc85b726e24d3c9fb802d167a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28947c084e10a42376a0a8c12721ce290c356839d02b6232c431820b0c3a094c78b815113e9056628d8158824f272c4fa82ad073a056c5188143052e452c52186ad0622184c1c78a3f03a649141f58127225a1d2429085071aea356476d8a16824f1ab44658a45024e1af4317831b219227842908c7287d728c437d8a2518762f8429f844b0d862914a068b9921410e3e8a58a430d5a0e740ad8a3102ae050c38288cb0eb23d941f58d75142e146c1c786d10e0a19bc79f89b287d714846ea8be0852f272c4fa839d02ae054c4658a410d561adc14b871714860c4430983d30566085492290cd04a60c4c4f0939114890f4e01983611ac50a5ea0d8a3f13ea29041ce815702a6232c52181d306220a5c9228885135a00cc4198361294e349a1e7c3b309c90546522815113c10e761ce941b14850e761ce88cb0e0e1ab41e7820b10c63b3450b842b03a628fc4fa830504a627844758a44879f0e741e78a4113960c144f081f923b6184c3838a31119633b450b842b225e221c6848a3d0d8e38dc6ff81d3147d0f3e4e5830513c207e48ed86130e0e28c44658ced142e10ac897888710fe34247628a3d1c6e0c4c18f8cfd14890e764658ec0871f14fc81a41d394861ab418988cb063a0c7c76089e1148a27d40a8812710c60e3a0a8ca43142e10ac47541279f7e27d2001c047019e000a007cc4b024e30bc0e9815f1846306c0b282ff1886009403682c1186606a4313800f02a2252c1798329189d003e0938c2f03a6057c60d82c1186601b401281a901720bfc621830d001e24f40a8c3291d99003e0938c2f03a6057c0b28c611836014461b804f18420b04619806d004a06a418682310152073c09080f51846014c62984ff021226543c7879518a21e9c3bb88430b1a0f3c0a88c6500c2003c2ce91d5050a16ea0e9cbcb024e30bc17f8c4318360b0461981d307d6034c19980a883a731440278c21024203d4029899518a5049e0298c5300a230dc012806d02e60e7461981a904360f4c5e58465183605c41f58c51068a0fd40e981cf0f02319405483c907a231640938a6b0ada31721fac05318a631441c3804f238a30821f5c051186e163463281d3079d0f4e1ce8c3300da00940d48051186e08c405481cf01ae306c0278c2100a6314c1e78cb918a10f3e0298c53009e30842c68b5f18c90e761608c1a85ff306c15e8c4a824f0eac0e58127039e310c05480ef00ea308423f83ab01de01d492f8c20824f0e2c0e88057190630bc09480350eda1fdc15f8c330b1a2324628410f8c7a2c12081c049212102a60548d73020634440878e2b024e0e7465a83f51c620fac23f8e2107a638bc17f8d4302be104c5f583cf187a389471442ff815235cc0818d11021e38ac093839d196a04243c78feb07d611fc71083f505fe38c21e9c0a91ae6040c688810f1c560fac23f8e2107ea38c40b081651a86384c5f5808b05fe1e143d481a107a50bfe20982fe87a702a46b98e13196a0af41e943f5996a043c71580a91ae6040c5a643d39e1e38221e7c0a91ae6040c3c6410f97920f3c71780a91ae604f40818d11103a32d40b081651a86384c5f5808b021e11a45998e1f075238a478792ad23120682087c6eb015235cc1e78e2f02ca2fac0b08d430116384c0818d11196a048409e81831e1e0bac0d08e0d0f561e7c08782c11bd2375a1e7ccb5015235cc5e4813d079e3c3c0818d1101da0ea44d08dd705a6384c45683f4879f384c5e483cf015235cc09e81031a220e741e98beb01ca057c6a18cb51e1e0ca4179812102122ddc3c789a10f4e0e941cf814d1c3e388427d891687d702a46b981031a22497c65a43d39c520f4c0548d731c260f3c2a28e31020634441f58c15009a104c7108cb507ea245c1d28e1e87d70f4c0548d7301be30521e7c81d11960f3c1f58e2887eb02a46b9813d0206344440e8b3311a6388a1f5c0a91ae604f440e80ed0752040c6888cb51666213c4698e08879f2f24211881d119602a46b9813d020634441f58a1707a60f3c5f58e1f01ca0e9465a88d316650fae70984f9103a0fac82d8a4302de02e41c743eb9c26207427c80a91ae6057c1fa905b13a6290c1c7c311139502a60b983eb288638bc23d8e2b15ea350c65a88371c520fac5f580d1192620742348e1f071e0f4494b80a90a9a203471884e90f0614fc009842e906f32d41f58beb01a2324c5b28c3d081210147188e2116e2344407a8483106d2dc657a8d4308f6498c7154b6587d62fac6498cd287d72bd46a1847b1c562d940b18cb51c5e0fac77092731a222dc42048e310a8e36ca5b8c47b1c562bd46a1816307d63b849398d111c5e32d47148b950e33036494a43eb95ea350c0b18e2f196a11ec71583eb1c522e5406c925b01ea498c68843eb95ea350c5bd8b6502c638bc06e91f7103a38b438c826907d610aa5b2cb65196a38bc61e80cb19262dc497c8e3096e32bd46a18cb508f638ac93b8d11187a032c70e4b659c4e2bd60a1847b1c5605cc40e8b7b194a036406880cb1c522fac61e83a902d60fa45b28afe8f0711ec715847509222f1223dccb515ea350c07b847b19be496c2aa8e2915ea350c65a847b19be1e0a57acaf518aa3f5c65a847b19be154494a90991a212bd67eb8af516e238a257ac47b0aaa426457a8d1096e311ec65a8b7121322f1692f8d1096e3) (ReplayFast.packedGroup 6 0x3c5d58def049e221a0d4c63d1a1d009617e803d1d16014c7438389009a003c06780511bde013c69485050c9a010c012806d231a333401b8121086210bc68a880d039e07347f180a91b924b0c0d4823117f910c60298e87009e34a41c4804d001e033c4788e930c9a14b43c3880f22e210c46a6850112f63a44274901d131d14b602784f51a51141601e8ed311c5106e28b940a85fb014c02682fd0a42106217ec2fd007a014c026863d1fc2028c3d542fd807a0bf476988e306263e8402680531dae0f04769863d1fc2246420d91570d5222443b3852d0a0a31f489482a311dd1416026805312320c4c8ab88931066145c282452d91221d9c44988330d5244147a89067131a13e4282c18714d9106e4cb89671ea23e9c39186af1f950bf6029803d009a1734667418d80a601340c642fb94822574831898c85df236c45c9063118d00f6177803d0e92236a02fc053009a256a01ec7ab007a159438382fb0ebe2bf446b805f0a361c6a02fc05f0a4218bc49182fd1122503438f89771426417c4b942fd8e0e31f43b388cc85f70bbc2b2803d15fa14843a6875913722904029804d1f423b5c4b383c1132e3d4482f897b0e3e0c4c31b832b12350bbe2b2803d15fa0bbc38386d10ebe1cbc354852100a6013429d853d08360edc63e82fb27be22243b482fd12ba2634831897685fb522417e895f1a66284a17ec4270c02503c4bc42fb92c6264c831897c85df00f417d832b0e9a1b4429682fd00d2014c282871b00d601b40b082ef067514b6012806d054619b433981a90b250cae028804d1e350bf63a6842c85f7159401e8afd06560cbc198874d05f6013402980511b0a0c9217dc053004a013433882fb0d5e18e457942fb85fa1c6c27c83130d5214843d58f4320861824308856b05f6358429684ab0a361b6416f89268ad701a402989531eed0bf638d84f906261aa4290805300a20094026806d028613a417e878d0c7a24647d0867915e619f40d485b30ad6269c53f872d1bd915ae767882714ee3d0a2b2c92511c51586028804d0c7e09e2296c053009e1a7c656450592a63dca216c81d1159017e286871a807b00f402f87550eba26ba02fc75b007a1e7c57e85310a5a01b42d6859b10521d6c037864d0bb600f42908fa7112a214442486330aca15842a093eb26b616d402f93390cb21784306842d25ae2612216c3890ad6033c216880d1062141485788c680bf014c028804d04f6361402f856b04961d5448e456b809a013c60f847f18b5017e3aa8984807b2bf42d688290eb614847d388931066225442888490d72166c2b585650ac21504029805100860134027806d00de211c326860b0bb614b4298884f0d524fac9ab85b5267233ec36a827b00be361442a838b1216226c80c803c90ab1aa441986b90b6a4d5c31986f910b60ae423b484f8c163e9c44a88510c66265c342892d12cd211e57e85ad105214847d388470a4214b4298897d12e63e847a88954908f2bf42d688290c66211c4db852d0eba264a423c8d7106f3e8445c48298e9e1eae035806900da01bc47345ad8eba1d6c57e852100a6013446794890b5a26e4296853122d2267c4c4896f20c61d544de45ad95fa20a43cf87ab0a42014c02886430b5a16cc9e2889310661d54a0c893890532bf441b86b1105120de2908053009a293c2969169132e1a144b3482995fa14840298051009a14b48b486430b5a16cc41b8893106620a241bd3c511ad20a635486d7283247844978685124d2076035806900da01bc48a88e68f571d544d7479f8eaa26d23c9c06b00d201b403788db11ce0064456478d9ed214fa3c2c4bb1c291b86370944c8f07056c10147818d82403a2fdc6b1241a12da0f3d43114a1006e44683ad1ed2079c367864326be114c3c98139010a006c20c80c3129d006e2298793027222347b481e7003617ec12942678d423da43219001076e1884210860704ce06623b6c4af0a46112c6938b8113311d4683986fb076607e47a0466f9f4a2d22334c4af0a4641cc27d88291f02204c41d936f22f5195624388888c4f47cc3874573876e11942b942098c5208243034591809a014c57e948d1afd15ce81985911db514e61c090c689cb1b0c270c4fd1a7112568f8909b1a4d11ee286884687cb0f048418703264243a458a83e488cb02e428d917687ff21647c583ff0ce11056292882b112a215426e43f58e020c844a08207052210542b9823a87d714347d743cd8c9609d21cec1db03be19521c7c6691b210a5e38d874084a7407c24a910083a712fc00941518a72004a093d41b024e281c0e98a4502a22784521830d04a60f320a8c15103a6291414b8ce514810a5e0938b3883a727d4a3281d284a7232c12941d3948605440938a071196074c129c6110c26285c4e5851b0ea1074e521830d0d5a074c3a68a31053641b48328521144a415c8188a1682a305442868a43147e518c52282531dc22892129c127140e182c8f8887f1d8a5374a06415194861ab40938a43140e0c3451f89f502a20fcc7df8a4482a328c45218a3f0c1605440e9c8a913c105465218a3f0c163c0c1908a4105be47c444287d5106625c49ab819f147a3b6c3128a170a4241849bd4127873a055c4658153024e439c0a88a3f03a6491401990e302b628c44318a170766290c356842b02863cdca36844b10fe)) (q (ReplayFast.packedGroup 6 0x523c359933926ae010c1ce865302660ec498585f10eee09140c881b2808718b42da8d9b2446194a011c60b0a7641447e0933511fe433c4f88f7d13f613e44fb86a9291e1c2ca3f8887109236a2007c60f0f15000e31781c28003008c026800f000210cc21d80430006235c34288b8809b238c28a800e8087010c00180230a522302011c8c71dee003e02188c10006049c011800f2296231c3f288e28047049c001804f078201342938001001e008c4678fa711221f9c3b390832546101c0a1815b1166241444f80510546336a028d2d311ad013602188c0801f010c460812711b6000c29386bb0086000438e806900de12bc02690830a1a25340ad8051001e42ec223400f80061c7402190830a1a25340008511086a003c001871d0f25014600180010846155c012883b0c5e3b1439188d7011e22ca026c4af0006149c35d8001084601342ab8025107a20ec2f386370c5e3d8c76288670e46244c4c9831306550136000941b18fa10d42578003008601ac00094c10e3a1d7c5de8d8b080e15ca021c04d0086013e02f88e2809b010c28a88e28087010c3c280432106049c3838053009e010c25084ab00060004211806900a20134037807100da111c1db8f69084218ac46786b912120092036c00300e21c1c029804f008612842558001084601447b48fa118fa155c771806c80e31494463406d800600042118fa7131e47ec4af405f800201a403780708087017c28f80430a6202f4001871d12461d7a021c06f0a6202f402f93b300a23da403680431246176c28d81231212049a091c05300a21c4446740bd800210d402f408f80060c4c18c832b1149017e29880011afe023c02f88e2811f1d4c02140718e2e147c223405f8a42000c02888b90a6e3da44638c87119d010e000905b0e2e35fa01eceb528fe3a8a012ceef0e3d008e321805300a24492007cc7d02b6252c49e85011289000e3d5800300a60134a4487430e9e1d343a4859112b614f409388cf11ae230447188db121234ca001c0030f561d1c77394890002108c21d845d11c6233c46d88ad114a235c305865c80071eac000800320a2008c035800f298211a4804400f8006008c029804d12b6000421a86171da6522482884f90e02003c211807100be49b42d980a9011e14844c1802503ee00f44c2897712e6284c4c091fb0c22522c82f86a9096244142598873110e1b5c4058d0903b6228c9ae403d8d7e00f417d89a2807b00f44cd899712b218442578dec807b010c4b58967095e00f2021d0731f0220ec2ab82ef0085023e000800300a601344ad84350c2e3b4c02f948900e249b405490510c8e1c047c892fb0d3a023c11d8c9d044223bc47d88f711e619a4480408f8b1a11ba02fc0710c2e10d4029804d12b64144323806b0cf6017c290849d1efd01c6362904080bf52240298051004a37dc0d480439346261425789b4804b263c4af89ab12f2418c4d440038006008e380800100d201bc32380230ae6111a011c023277a238a011c12720a223040008053009a00944ad804f1a6a014c7508483084611fc23a806b004653040e9948900a2235c21a803d131e1734388403da3f622e2012c70708ea000403584fd004a53040e98fc10a7631f47d08992804b13f4029804f007a34ac698855128fe12bc0128cfe807b13f4383803d090611fc75a87010c8e14ec2b98c7c807b014c0278e9f0a8615442578ea32146009629d89970d8a2e4478f402380a6013c37f4003990a000601288d7007a0134027800f00460004001804319fe34bc5d280711fd61ebc1f781748087008c0008003007a0134007804300a60144026804f114a36141938c131159010e5d28b611f91000e0298051009a0cb46c288a48003008c01e818d15fa1484026800f00d601a4029805100da01bc02f80011be237d447380cf07122dcc31883130df250ec44a88910f92212400180a9048e1944327887710ae0d1c04780bd06dd000e189827b065a09546b38201049d000602f803d009a003c0298051009e092c054832d064e00046ce8da7182636041c481d1024a000a000c03d009a003c0298043174a048c0ba8b0f0f5e000475b81ad05a23e7472683891ca9017e01e804d001e014c0288043009e34bc6868d2b191a033c1c480a9065a0c9c67f8d1b12c2074457d8b0e8047008c0c687aa8047017c0268053123200f40c6806905fa254c456805100a6008c18d8def0362233c3218d890b6210b436388da85fb017c452424f82462c3a0c6c025007a014c026841911ae093c29e8013024e014c0278647031a230445c84271d3a34bc23f8ea8849f14d457e41cd850202a202fc053009a30e2012c03d05fa141401288370792017c972902b1efe148429d81a985de230202fc06b00d2014c026806d00de3b5ca6b88e7114a0c6c4564025807a0bf4282802500be06a480b869d0d3e1c04326806b00a60144021804d009e003c6948e8b1bde3a1c0678389085e333440780370242040c3b88e9503a21b8472141a99efe40ac972806b00de06a44b989970a6a263426984af1d1d06a6815948900a207342b081a90d5226a448d910b12690736029804d0c0a3b5a0d4cf7f0a424b94a44856100a237bc830892b121606c44bc40258a0a1bdc17e803d00a6014402680251f423b5c4b783b10782535c308899f124206a44dc86a928da) (ReplayFast.packedGroup 6 0x261d1803916ea04ac0f78b5901ae011403f8b3b023604dc5be81db023a2e342008b990a960afc0048b6d07321b3a08ec1db01ae012c1c581b71f3611d43ca94bb023906de2c2858307162e9a08dc069209a03a40b3407f806e2cea022c1cb00fe01ec0f78b59074600e45ba85870b0a413408b811b1696009c07984751676011401b8b7d073a26845ce8b6f073201240db87c1166a02343b041ef874600e45ba812b0b0e161409a8c91298a03b40e58b4b22ca43bc23a802701e62cec01b804516fa0e744d08b9d16de0e6402481b7166a03340468f44836f161c20289571719011659d8045173a07b41fc404596762d2c2de884d0ef64c1201cc045074606dc5be803916b219b46484039808a06dc5be8b3b00722e4c2b581e907f100e602281b716fa00e459d82bf16da07bc41a85bd0d9f16345ce41ef96761e5c98281239efa2d2a033c06716f903be2028b34807301140db8b7d074600e45c981230a8215445cb8b9f07c62eda01cc0ef027215ac0d48d01039607a45ce8b6f00722db20dbc1ef0d9d048e23a81b70ce20e640914671825612d21fcc2bf16d906de41088350b7a048e5ce8b3b00cf0afc0f8404580ce048c022847516b22e3c5c98555072a03645c98b5902563fe2022c1b7166a011459d803700ce2d645c78123172615541ca80d90ce22df40958ff702564c0c3b88b9d03ae07c62c68b6c836f2cec0338b59171e048c5c9839501b219c45be811d006e00b498e8b6f0092074449d412380ce2d643388b7d171e04ac2c3858502720e940db8b9d03e22e8c0918b3501ce0114598803501120fe408c80f3002e2cea1fcc58508ea124c5c68c2907f24a9a0dbc13901b204ac2c3858503be0e5c0db8b6d03d201a45e380e7166a2cc40228035238e022433c876101e60462033c67116fa019c5c983a5011e19b60f48b6d036f0afc59d40398072160c3368679036e2012033c0eb026a19c45be8b8f0256161c2c183950da634040348b6f039607c40f48049173a2db42de8039109620e441a80670eee1dbc06781b516622cd4121924e8da70e5409a85850b060e9c1cd8b9d171a16f442587ff255e0dc2367c3a301de01d235fc1f102451a8e5c986898b0a3f322dec5830da6077c1cc85bc8d0716141ab467b81b22eea33cc493171a012c095866d071a382a338c335173d19b62c2858308ea124c5c6838d06e10d6609c858506ae0d645ec88c9070a0e4c1e48b8f171a2e742b880ed25d6124c16591a8825704ac5ac8129167504ae0958337173d04ae5be812b16750fce38283f28cd3500c2ad464f8c8e3d4a00bc01724a5116622c82b50d4d000e2928427000518e61db89748c570a7463a8b288a5f14bc39c82bd2579187e10b81571ee50a76292812684e70b2c21f80c3053a365413945e789fe367a2ecd101131611b21c0c4fd0d11099e32087010d9e14f41c0801b129e40141338dde8ba71d6c28b8ef88ba314ec89342938c960a4a1e1c643262d083610683c30c0d07660ec834a8b631a3c26e41fd8a7e126476b405180a235ec6bc85491af9024604881ff03fa1eb20d9c37b036509a607182688b5b13e40e145a78e9a48ba2cdccb709ce527a2c8c6ab0d624f4200dc381003515ae09c8306822b497408a86568acb1d740c0908689bf13f426f43e581463eea000c00107c915860008b0a81670004059452d80022a4228fc0011d810566000815887a700041e945158002218a132c00104c914460008c728a1f0004572450580023132273c001244d134600087408987000463344b38002359224ec0010c3d123e00084c2886300042e9442f8002174202dc00100b510b60008ab68843000424743b980020ee2203c0011e2d0606000818087df00045f443c5800213421dec0011e750ed600083bc873b0004a66432b80021a8a183c0010fe50bf6000927085f7000449f42ef80021e22165c0010bb1093e0008682848f00043a24245800236fa120c0011b7108ee000850e844300041e2420180024bc20e9c0010481070e0008306836700042d341a9800230d20c8c0011859063600084e682f700045f3412380023d8207ec00117bd02f60008bdc815b00045e6408f80022c82042c00110d901c600089ba80df00044d8406d800226b2035c001134900ce000803280d30004042405f8002234a029c053167e3542029c0ad19ed014645788bd1ca501360268d30809f2c1c789404d99fe155469740438d5a112c23a84fd20c2010c50d874d0c7627bc15686c302f61c3c894830d138a4c44500404389fa233443f86ad20c2191c4448ef309aa150437b804318763c0c39d8a011dfe276a021cf8110ce17ac2258a1d095e252435a84868047008ca2b89fc8047008c4f892a906260c7c190805e8047010c02681270e9e010c02681270a6a13e423a8013004615dc4f9843309fe27ba021c04f13f61bdc45388ab0c8e014c021805113ee1894189831f00bf2c044f64053809e27ec354860b0e1622243b4887f1f02221441988130d6a148429a853b024e27cc80184af09c2219c26f85b50b6e156436c80fd076a243c1654051809e27ec37b88a71156191c02194ed13ed013e781804e809b13f4026853b13e5013e4eb860b0c8e48ac39d89ed06264c62026c50109fa27bc83889f280871aa4305870b110a20cc44388511092160c31685b512da))) (q (q (ReplayFast.packedGroup 6 0x39ec1c58b091b19005666484911cf61264736838b1b1a04c423a8137096a1e4440c8015257104de0f781371992124473d84991cda0e2c0258d8d011e41242a880e91cfe0bbc1f481631d0a352407b81d9015207749c441d9826e03a41778e851992198c0ec8dc683e306a474241efa132059a0dbc395036b100473a41a79896363471d8089014a02a409780d702ea52cc3d8824304963f8c6f380a7238223e2095c38b0a9639b42008e8281bb38ec5fc80350152034c0ed8e3d1f363a141c3838b1cd639ec10081ed2051024e04980dd018a4604311812a829b04a4664412ba302081c5d0840a824746045d08122823b2e8406c80d7019639d47098c4b023a4604091c22d046a102a08ec0cb1896036473a83e91cfe151c2048e82821f38ec0ef80ef8b1a3a12064c04b00ae104c73640bb81aa0324043408f81b2032c043ce750812312a03fca5d2329019e5828aff08d501261a2838706a901163108367248640cc1db851b214e0fdc7cf80e90756176c03484cf08e500e60f4808e802f0f9c074810f180a2c12004c017172601140048b45167603d4088879d00122d146fd8b3a802f005c01c8b3500ce2e340048b45167616142c184091732120c1ba88070f4a21d201cc039166200245a28b3b01ea01fc023804880cf00e45988009168a2cec07a807f002e011c2028b350093032404481ee807300245a28b3b01ea00e45c58017074604ac59783e701d202ec5a1810f180a187408480870f1e2e743ff8067171a01242c940bb817600e45c58469172e005c59d8009168a15c42b18b591732120c24b8b8d019603ba05dc009168a497c59d4067871a019a043c01700722e2c0748b3b0b1a2db415f8b7d027e0bba024c0e907ce163c20183fb046e3ed2022c01700122d1423e847f173210045c6401780fe2e3c00b8b5901b200245a280451732153494a8b3a808b021c00b8049172601142af8170808b005c5ac804917262e3c01c8b8b024e154c0224087971e005c5ac808702c62e5c2a98b3b00121c645a24087971e00245a28b4b01f2021c59a808d0239021e00b8b5900122d145a58b8f01b204ac2f285ed010e1ea405d855314f63fa43d787bd02462e342098b9909ae14ac44c814c82472e3c00b8b59025629ec3d787ff0b0a160c1c4836e817700e45c58049008a2e4a043c7b1002e2d640048b45171e03647e4401780122d14023812b0b0e16140918b4b01f2005c598803501161d843c791951675005e59d8039171601245c98165172e0e9417e80e500122d140918b4b01f22e3c023812b0b0e161401b8109002e1e64043808d0fe22cd40da8475036e2e642a284830a062e341e480bb0b8a069a0dbc039171605941d282fd01ca159c5d6894d1e0603120dac00924be2d12091c12300922e4c01c8b8b08d22e5c0048b45167603d409e83a5171e011c09585870b0603547128109166a1e3c06f923b0eee01a412181cb036a1dcc5b7839715f22e72091c15f166101260918b59171e012459d411d819e00245a2804703dd01260048b45008e00dc07a81b71732012408e8b35019e07bc044808d1662057c5a541ef8b0e161483f4049836e2e640048b4501ea00dc1ca80470b0e16142c188750f861e743d28b8d0ec6208c338854f172e05945988089009106de0048b4501ea0e5423e85490f89048e5c780d90aaa2cec0049295168904760048b4508fe104c5c6403980721a8c01c858506ae04745c7812316b204f40768b3b07260e1c5ce8b8d09ce4a441fc8b7c824700245a28b3b01ea00e42c281230a82496c030835682472cec08e8b8f075200245a2812316fa04fc59986e9173d048e59d803900122d142c283571192464492f8393171a0b4423a8b9d1b2a2dba08ec0390b0a2f62033c5850b060dba024c413166900e63fe879900122d149678b3a80132cec01c94c5169603dc0048b8b0256160c8b28475009220045df8b8d09262e4c8d88688809300e40048b8b0fee1a241ac8b9280732d640048b8b0256160c01c80491726498c8808903092611d45cc8b8d070e36d409387ff02d61ebc2b6867b171d012601c8b3b00122e2c09583910d061fdc3fe881b0f3212d493d8475024500e659d80091716160c01c8b930722152c3418b990fea1ff43ff879924f64a2c5a580f31efa2cf423a8db5171900e659d8009171604ac7ed9101092603cc4ca8b8c801300245c7804900722d642aa854d1726240c5cc4039826a459487781010072019c5ce4039a2ca11d409a8049167600dc01c8b7500122e3c06d85850b0607741cb86510cf216ec5c9884b0a921ffc5cc837115622e32024c009171e00e45ba8583009204d48b290ef020204744218067173a07741cb86510b75019e59d8b2f00cd047602490ef0202459409a8b3b165e04745ce806780ce117c370411d903e01248b28475167600dc01c8b7500122e3c06d812b03ba0e5c33c84b51725012601c8b7502562d6402487b5255501260048b8f0b0a200c024910108ea124c9538b8c809300245c78b93072a210c0248b3b023a11d49108b7d0b7a0afc0f88b9c823b2e4c59d92651695012659d803700722dd40048b8f01b604aca62909924c63df45ac8b7d172611d42aa81db072a19c4410881f106a24c47cd82bf0b7a2e340248b6d173a2dbc08dc19323910026597800904a62e4a022c469172d) (ReplayFast.packedGroup 6 0x39ac1e8807e8097015c01c8e7b000a348466480f5008e33a423f8e6d009649d40da404b800a348466480f5024204243cc8823007239ec23f8e6d00ca12e40258d8d00c24642031c1dd025d01861708e3b066602a40e781dd03aa379c742811b1b8d00e601a80391b1a018c2a0804b800a348494a8cc88073061c01ac0051a42332407a81210212012c73a80351d06001469081270a9a363409e8cc90f1e1e543cd887508ea120c736839f09a6018401c4035809639d40028d21199203d4090808f0116021491d815f18962fe471280348117012c73a8cc91a92022c6c680d90919022e047804b1cea12ac0028d21199203d409081090f1e3fac6a48521024e022c0b7925125d2312a047c085027a090c0258e75000a348466480f50242011c084878f0f2a3fac3fd808f02be2fe40b080d522e639fc62580df082639b41c488c30ee639ac0e583a500d1023e0028d21199203d409081090f2a1fec3c78feb24be11d4042813d048614840258e75095635240478c4b024e022c73f84131cda0e244618e6b074a2ccc781894c811700146908cc901ea0484084878f0f4e497c0b984f902ca15645fc883d00fe022c7b183cb10ce052a047c0cf24b102160258e75000a34846648d8d01b23872030c0051a4233240908037008e021437580a91d0a036c1cb8caa807300146908cc9024200dc0238e3b205200e405480db03b63e6c95f839701de39aa025c0051a42332409080611a92023c025817302ce0fa404984251895012e0258d8c811f01840b5804b875233240028d21027a03b4599805f1c760ea4076813d00d200146908cc901ea2ccc368804b1bce0b4481487e303da3a12025ce3b00d233240f0804a80c3018423a805680c30ea40028d21199203d40908037008e0184047813d235203b40af816100d22fe4063805f0396042405d8e6d0f2a2d3c0f880dc811f00146908cc901ea04846c6808f25350186030816317f23a0c0028d21199203d4090816101ae39b408484050f1e4d1462540d79b1a00146908cc901ea120c797879b0f5e5272030ce83000a34840308e6d0906015a030c061018f0ea409e91a901da01a41a4834f080606ec24e81bd200d018673f8cc9000a34846c68547252a032c03040579992001492f8d20809336546f34015872a0122002c0051b1a0054664805729aa35240638f7c80af015c0028d8d01b203440658e7517f2312c04983e707d211ca00ac0051b1a005474185471cfe152c73d854d1cea0ea4063854102723324094846919aa2b5406b8ba124e604648ef8d49005e4794371927b25023a1471d87951c7a39b2031c0d900c639d2063c015018e3a0c0028d8d01ca39ec2a5812681cb124c7368475000a363400a8e8301ca151c73f84691cd6259440087f711910396063812681af034408e8bf8819316746f340c7800a00547cb406381ae03440658e1317f2312c2198122800b015c002801522ca018ca628d4880c739ec66484751cea0e54741854924c901862028c4a800b00540769165113a01846a4818708ea015c73d81351d06332455f812d01ee01a40e590ff0212018c3ca81650a36080c5fc92eb20a251dc03884b1015247340698c4b000a021e2028e6c80c703b43c8851b07324bac2178e8480c3061c02b8e7b002a3a0c0b08e7f0a86049a02bcba104a500d60b08e7e802b240c01a801501762fe200ac03500ae005473640578826312c02ac0cf0369005600a8e6b00c638ec0958d49199203dc73d81331329012e15f8dc6802b00540318e3b025600d40b28d49199203dc73d804b1c264c143cc8823018e04d45d080551cea2c7406792ff18963a141d38ba280ab15a41f382191b99012e664805500c22ffc06d80868093102473a40359cf600d45fc812b1a92332407b80631c7604cc0248e6d00960e2c3b98059132a39aa024c12b1a9203dc00a80e500c638ec0998135082606dc02b87730396077c4ce8e84806b018c71d8e7b026604ac6a48015026a00d473681b7259a03cc66484011cea01fc1e88e6b019201643b9403580c638ec73d8133071600d402580491f361e540958d49232a3322024c12b1a92022c0318e3b002a04d40ed81df00b2384c7428049035239d2097c3331c2504aea62801480c72e8424d4049a57639aa00ac0152442018c6a48e3b1b1a01242a08903209239ec2a88e7f025604c40478cc902ce00dc20483e900ae30747098a6b1d0a077c1a54063802a3df2024c0151b1a023c0318e6d009251d46a48413189605348d2404980c639b420980631cda04bc73d81b71b1a023c02b8048825f363471d812f00c639b404792771a9205dc3d78feb082645c4625410f8826312a031c06324ee352466480f71b1a023c92d40639cf60e2c6c6804b002a023c664804928ea53546a440499992012473d40599c76075c08740499b1a00dc09892151c76363409882e502f900566c6808f08ea124424c8e7b1cda04c4025838b199200dc00a813717f201240318058821f043c6e340499cf60e2c0258d8d0262150482485511cfe069c20481d918960f241f192c31cd61df43fc8048834f412420481a683b338ec66480371cf629ac742939b03be455209bc0151c76332401b84911cf61264736838b00963634098808f026e15048248551081239fc62583e902c6352460e8e1314d63a149819288826f)) (q (ReplayFast.packedGroup 6 0x4dea0d8a550d5a070c1258a57026e29042928d07050d0946a0d8a550d5a182c0e1870b10fe3b141258a5728b227ea0e1c24b2836295409b8a410c9a070c506830d0231092ea0d8a55026e290412584fd04a1092e12d84750c9a506c52a86ad0c161c2c43f8ef3110e21243e4824b141a1bdc09b91432552279c1338add062607fc52489fb25b618643c0902d0f96095412c838d068e0a142bf425b945604dc520941b14aa1ab4305870b10fe3e04a328a3720e6287432382538e0215ca128d465146d092ea0d8a550d5a182c09b8a41063e070c385887f04a23e0434f86cd0606092c51541c389f213f40e18a3684a30c7c12892a91455094643f8f81063e506c52a86ad026e2904125830313f60aac361939709c228da125c14302b6137c51b4137826e092c3aa8a5484973bdc35681d114ae28dc125945510fe3b149e18a2b13f6341c79e922d1f26094c506424b84961ab40e8860b14ae18bc1868a0d0a2a094450e89fb0d0a13fc86d82538a421444a3c4137a83604dc0e88a5714aa283482789fa826f29540e88a5709e628dc00286ad0622274428a8187224628744fd813713cd094635684f3146e28ac34389b70a522874864851504970c444e84245a836295211ec311000908de1188f06846b061c775422d817205ba097c12f02dd01b60368244844b178c3eb8dd8843318c4a1e421586ba00ca103c6491e9108061d683ab0af107c687f85d8832b08c40f483df1e0e065491c41ef8e7e368c0678c2a83bf03e41f641d982523fec92b41d795322904533801914dd07564ec8bed1595074e27e86550e1507463a78187116106ee30a8eca836f27544e0831b137d06d63028217042a10820d7cccd058237220d3c2cb0d01064e18980ba82fb31242be812682ef0ecc27d842707ae10520a6c73b002102de103823d0bea02da0a5c1c11e6609d209dc13b2426082c0af81651f0e3dda09dd2130276082c3f6818702be02bc0b291db1eee1a947e1847112fe46a209dd213041604ec0af8f768277484c09d832902be3b3209dc18724261a7c105815f060a3dcc92883310a5a1bbc28a81d316aa07b41c1413789fe23aa09ac8df19cd04bea628170825b130425e80708053014c5ae8553005104ae6d78a588247284c2948a14823b0f143ab94ab088a110c02f411b81b6034c60141198ebe0012089c9d5139214a44e34111910a20cc44485230d6a12bc6938486821f0c5c15886bd102d0426868804482070eec21884cf2101040636286ec81eb327c2c0812681e70c34002409d8c7a0272077c0e905dd03ae37e8ace810b1d6415382a5010a024c2e686f481cb214c09340e3825a12d2070c6ab0585037e01883c281bb078423140d98e96218206bc3bf04c9035636081ae819317ac271407b80f62c8a063c63b0b4d02fe38284588037006c90b40bb867a009c19f409f81c2310a049c4cd099e01a2047c393020502163ac82a700be175c2668caf010a0bb4152846f16ce0d8c1518027199e29cc9b54085854e10e402f404b8c0a1072013c3391dce0ce40028027030e0ccc196808513fa0c444e08ecd1f5214540b0842b0095022e4fe89ed061e2702043cb0313da0c644eb408586720014013807f93fa0c344f6406586ca10bc9d7406194220c3452c404b99c60af472e4049813e24da016d4c50095009e0138333065a0ce40248e42804f03ac199832d067201240168061000a0194a6290ef004e040406283031bc2351c62182f304a22762032c339065a0ccc024802d00c22d1c68d4061a6123c149228fbb00b32b9c581402d86720014148804900c20ccc19c82c11b8201649868de1005a0b4c8778d1a80c734141128bd48093018415e804880c3018c030833306720b34660406380c60ce4654406380b20ce4002833319820aec6504061865a0ce46664059a3820a44923405798d6015c65382d118dd015e16782cd18d100a6540802880ab0bec0d4857680970c0c15a90ee80930ce400240478ace15c4a1640378d361a8425140299bd62a0469282d11c7d00561d69160800b00e473d80051a42015c674847f1cda043c01c8e7b000a348402b847f1cda33a402a80051a42332407a8121021200e473d80051a42015c23f8e6d0096005473a85491d060e546648121006e011c5d087951f3600a471d82bf03a2076c0ef8dc71bce384c74281930b4a10442c5840d04b6181a014c0051a42011c6648037024200e473d80151cea0e543ca8f9b00ae11fc73684750096412419980a903ba073c0248e84802b005400280391cf6348402c8e6d08fe312c664802906d9016601c80051a4233242008ce924bd00a602580391cf633240028d21095a497a00ac04b007239ec00a8e830a9239d4014838b010d00a601c8e7b0096005474185491cea038c2a58d8d000a33a46908cc901ea048401b8047080a39b402c89651cd600a43b2879b022101660028d21199203d4090918e80530e8c03f4015807239ec00a804b0072104c73684091cea412458e816101be00e473d80051a4211fc6648121006e011c6a4816517f201840428083074e019474280c5005201643b287ff038203241b9405980c60162042c061199200146908bb500ff072c02c813b00d1019612180051a42332407a8121006e011c1d38e85017e384c199826304c201640898e6880c300146908cc90242) (ReplayFast.packedGroup 6 0x9461288374871b143427843818aea0e9a173c82f11160e0215ccedf024d094610e84ff151908a60268229192a2f6c8ce8c2e8453013434b8bb3253a2c1a0ebc6310451075652081d5071a075c568920315d9036e30586f70d6616d431686ab096e519c7b6801f04a2251c2fd8893039e153c06d82e7057211dc6ab442b8d261a3c76444258c8e012425340d98a3e14fa023c535008210ec06c857700aa011a1f5c53b07d5108602493508823012489c440d9ec61d9c1c0418d831a43821f3ca131a5a27ba1eec6ab0d6e3ffa0e9ca3509fe286a0d8d09927b6425a024c31f005351a40938029081a270402481b10d961b14366869f03a612bc577831f0a3e4334768924506062ba4554821702a60f741f341d3938206c436286af0d3e0c7c181815b067e27ec4f986130d52148c0e9440d8d3e0f8a024c6cd00921b1418f825d017505660888ed880931b3400980290e9a27e2014c1b10d961b14366869d0d3e0c7c8669245060644440e480290e56012412e8159235d100e1a0923b049105660b181610d2e0d0497e846f1f4a30048518d990f5e3fac95090b480531a7c18f83031da2085c30285ff248a1b2c86681c90d9a44441f186c50d3a4bcc39e802902c2100c19d807d23ba134c0ac44038d3e0c7c181869d0d9a1b141f190cd2222491436581c91da2181410b92f30e7a00a42ff825d02b3146c337846e805349140a980330052097419b890707c205649fc84468053054c922802921ca12ca014c33b0052477456c94c102b10fe625781371ad50fce18382450632298467c834487cf056456b43dd8c2a1d420d8c6cd0d3e06c41ee947115060f8e18f90e287bb1a7c9b981b107ba4dec91a43dd87ba1b2c36286cd13ba289c5158cf914510f7636689f083630f7436586c50d9a1abc34f831f21c60f8c1f389c115122a1454381b126e6297a0d8c5b50c164f2432e81b1109225b443c854f0d290f9e36283e307ce0fb609b8a4e87cf0f741f1831f0d961b3434f86a907ce2c9400990cd1da249141818abd03ee085c0a1815b02a618c41f68b1e87cf0f7435483e3063e1b3434f83e707e62a8c5708631050216d4181918302b613f456d43f387ba0f8c1f3831f0d9a1a7c7689245060607dc10b814302b6054c51486a90d9a004c3168cf915760fb627e8dab02b2284a1f3c69f26e50f8e34f831f21c61b344e3874d047a0f76366834685c3149427e828682671aa435e90db0bf6251c128801f05c204cc2a7881086ff1d6479a41a3a352009c64440af8baa068c2c9406d8c46029405780b507ba01b41a9924286130c2499b8f73060617fc10b82b506fd0f7e502904f13e50f5e25483f287ab4d1c25443d1836a3dca1e5ce171a9639045968bfa878b133402f42ef951e2a5427e82ee8787069c6bb43bf81d20ea402f43bb8eba52aa1dac18702d50ec61518bd2827f0eb409f8068874f1bc427386ec872f2d5c093412ba83604aa08cd41b023101fea0d807e8117506c04541e7a836079a185d41b06150676a0d819c872b506c62f40eba83603aa1c6d41b0cd50876a0d821c8713506c58b4387a8362c321c1d41b0f410dd6a0d8a7886e7506c559405da83601721b8d41b08550dbea0d88ec86db506c54f4365a83640fa1acd41b11c10d5ea0d88dc86ab506c3af434ba8362b1a1a3d41b14590d16a0d89e8867f506c4fe433da83628e219cd41b14b10ccea0d8aaa865b506c5074319a836292a183d41b14a10bf6a0d8a1e85f7506c54b42efa8362a6a172cf7513d90b8e15a8032828f0cdc374875b0e921c0c17693e304b2051a030d41b00c10b36a0d89d913d6275c82789e882d3506c0b44295a83601745ab41478a1a016a077d13b028e03bc14a42cb855e1bdc449889110d61d9c2ef42c38af60c1c2be42c186222752142d41b1ad909dea0d933284eb1d3c4584199876e1c14310804512ea0662087d41b147228ec502810f13e509861d8848484b706c450442598a6e45fa0edce8f1d26152c6c840cd8c6a07fc12182f10dee27e46b488d111aa0ac40d886c10d5a0c348a08fd112d223f43f587e9024a076c3e4884922360964816878101f60334240838d20f9007630885010039040e2858102845307e43e38af1045109568ec82e882ef18340bb42518c5e217432940558afa15dc64b85fd027a0152125c3d5267e391a10cc8330faa506499280e080973dcc53a85ff0095006609b86a90c16006451d82190e1622243b4824b14423bdc09384270c0229349e68a2f29ba503a125c1370d52182c10c870b110a20cc68384550a163ffa10cd0bb04aa288200cc25104b604dc4f98019140a341c3548261142a092ca2a8311139208646d68623080d08664f982ad026e0b7c00c8a05118a18bc354860b1e9a251c44a88930b6616dc2dc862310a21f543ec8833239e101c16b82e3033e277c163821927ad098609b89f30032281431782611b5a1644132c5151391098609b86a904c2515444287d501c2067c76d42618622444c4e4425b8b5a095485d8d5a84ab140477b812684a304dc354860b0e1621fc76293c50a42092c8418a0528b227ca125c87f1d8a12dc18993c50a42221441986a9076a36b44f99337219a44c40ab81530d3e28cca0c86450b66070e13b85a8826f506c52a860b0d5a092c52b81c30e1621fc7628251141a04dc51b8fab1bc9)))) (q (q (q (ReplayFast.packedGroup 6 0x224c42887d922260bf48fe842703ba01ce03984bf068d01ce35e852725aa2ad4810810d05ad00c601780310dd602ea018c00f067201cc1a28637012200c40338347067e1af402381270a4e1c9c44a8851016e09ec04283071d261eec29f818d05f902de0188073012200bc05b8307050602a405d81e7077e484a05bcc890d0202ec21f805e80e701cc018409180620cfc007833906360d14039c02f00e60f1405d40738532030c1e64067897e00ba018c02f097e011c0938031068a00bc05d86eb05b60cb419f82b1001e0ce418b86bd068e149c38a88930fb244cc02ac1ab19e209da023c4c9005d00c6196833f008e298402e8030808f00bc05d86eb05da0cb40078339067e0c5c0778291016e0c1c1df82828063003c19c90c119ca0c1a017c067005e003c19c833f062e0cb4018831b068a0154189804700e649149244073a19a0bb436486a50dda12941d080bd047d01560178047001e0ce41a38055024e149c0339221067e0c5c18d832d068a4334182859909da2fda033c193005d0156017831301760bac176818707de52aa017c02f00aa10dc01e405580aa011c18c8127195e003c19c8507068e149c7db88911ec6019c19e907301b9019e286846c80ab00bc0078339008e0c6435c85b30bae0e841d58307007a049c7a79467112a09dc42891fd05fa40bc1db90a522c500f60c394aa805f0cfc023831900aa40e41a3800f06721ae437a85b30c664b740808fb7112a21242cf836b06d240b406a885106ae0d6404885cd0baa0c1c081802f024e00f4730916505ba214c211806700e61964604860f01a61f4a081c00f0a7e145c236409180aa40e41a3800f0672011c18c86f525ba04047db86f10d3616cc44a88490c66529413b864b0d72167c1b481ab11221f9c4288ef7024e04140488d0f060e47f408182fc81233bdc325840902163b0c53583cd28020242085c4e908d9041677b83c10c9613dc5f790711dea3df48f38cd90cce09a2080c347001e0ce429382b9025501560078339008e0c6416d82ed00be0ab402a85b31f660d14080810511261f64085410585da003c19c8047063218cc35c8f4f0e4e0c1c5a0811d27c609641b24101817a16cc0078339008e0c6435c834702023d3c183863d04e5040600783390c66225444888490fce52940d580c30526040202ac2ad00be0bb416d800f0672011c18c86b900aa0c1c7a7889311221f643f39133035609dc14980bd018604061e6809194c247e4196405580be0bb421f824e808f1b1c2e086ec80630cfc007833906260c6c0d88211068900be0c088448057172c2e4817f030601a2007c047109200ac183802f068a0cfc018800f06324f248938244801f00c402a8127008e21440158307005e0d1431886cb0c82433c31287490626003c5308091067a41c417e860d084e194c2d98ae3269d0246017802b060e099c080403180aa00ac18380310122190439d853b0a7a0cf4080c347002600ac1838127048a122417e83b70c82011c428802f068a1c0431081010b662a2c5308209041a130a080c02b060e049c24480dda0660bf2048c031067e011c424802b060e00bc1a28319279245f41224031867e011c424802b060e00bc1a286310e020c7c05187350e6602a40f38031063209dc36093c90b421e0412285b30ca20da408091cf0dde03746fa8013077e122c0a88329020a059a018c73301461cdc18f8055024e00c4002802b005e02a40f3830720a20d1c04882fd091242f412240918e020edc104931508020242023c047024e015601581d1060d011e02a832d00560c1c023842705fa0edc21187eb005e0d1419f8b2b0123146c865805c80ab00ac1838047084e0bf432780490c8e2054017833f063e4aa49cb8347067a48ac922824507e6511c858404790f2011c290805501220cfa0a7c1ab1ed209da048c02b063e486c31280910489015602385210a8221e43f5802f0056015419e8523068e1b347b3833f0e92091413380918706506202ac32d0a4200bc1a2833f208e1f2a023c047065a147c023832d0a82024402a837081230cf4023832d105600ac183802f068a18c41ab8359029e0bf482a904508a2113c0a1809110be0c7c76681e6829f011c19680558a2a0c7c9228cec808f011c17887eb005e0d1428d8055028608b402e8b2b067d01563f5802f068a1f2c19f4047a8ca0cf4017834503fe150441f882b00560c1c31882fd06e21834404904510be155c2ad80d1050252fc098814e806314ec19e402fa28600bc17e802b060e0d1c1909469024e3c0c122848928ca0cf2017c64904a500ae018802b068a00bc31d87010c2e1d34805829b064219fc8494031805654041a2402b8e9a185c01583e5277100ae3a68421065a0cfc18a8243005651940188347067a049c18c82770c6a011c0518f051bdd011e818901305fa16cc8398fdf294900c629e802f8056049c9718245006212bc0174031a5c6519419e802b1102091419f8d2710e20b7c35586fb024e0d1c291844b0eda1dd412e8bb8805f22041a3402b8e9e14cc31d85170a6a10ec0238055005600bc0188471288107c628b8531097607c48a7435f8eb6141a0dfc4bb216614241a98a3b25ce3d6ca3640b38d5640cc76d862106ce490c0598fff0b66170c9008a6126460d7c350869d23c62a2c0df834486eb347c71c82cf1ccd) (ReplayFast.packedGroup 6 0x2dc15f82bd1b8902de6658cb3049a3062057ce41188238141468d448153026c0108187006a46a409e818300d2020c0508be1000e00b405d86db0dca02bc0548b6929ed02a63538457015102be1eb8ba88137060c057809b018902be0038035030604f403481872352020c01381bd069e192c20b86051e7209c2054d19b08310286110906f0bee02ba041c187027a00d4010894d000e46a48c28155005a009c0c1806901761b9436d887d032e147c15b407f9cb6338415e8e7c806b00840038187005a133401a8355017500d60c1813d00c900860c38035099a00843a681a2806b001c0c3802d23521d2405d402180261c040038187004e00b404183ad074a0e7c26690b700420584a7b94f314fa328c0838035036a3b4201ac9f90e520574a0e81c5256202841378057152635a46de4021805a001c1d28013216e0e7c1d680210b2e318c8b289f91e162a4c00789cf061e282a010c049017e0f42003c021099a001c01086c503060cc4016813d033601a2003c0070662061c01a807f02ca02a44a682bd04062f8467340a980fe05940038331030e00b406c407f830e0cc4003802d02de143429f8be1164d008603f8027030e0cc4003813d2982196c01081a323c101fe0c38bad2352001c198802d00fe02dc05480d9929a080c5f08e60816f0c8485b81c68153061c2868165004e0cc4003813d2982196c010802d0a7e2f840548c8b01b1008600980b70a1a008203fc187027a196ca608331004e01fc06e8013182e143405b40dd80fe009c0168187027a196c6e88331000e39740b280d9806a02a45fa828f1a8d01fe0c391a9073e0e94198813d298200b48b28d1b1caa392c7268d871981008600984f1016d001e06c83310306061c013802d027a057c0b08a7d01ba03b48d494c10cb6068c1c283a50042374407d81010496284c0778d1b00fe04340038a1a81df03bc68b4101857a30948f04007981629a4054811b000d03ee0c38331006903be6ee8cbb17e2380c65880d3044630fc84f8243039e0a2c27a87ce81db1b4406e8a7d030e057c1988183004e00b401a80ed01de31e415e8d1a81df2c4c5bc80a9006a03bc64d80fb170e37846588c43243e427a07dc22301a608bc15e8ca919620b4460d82e9213e1f8412193ee81df2f4415e8bf481db061c198803501b2017206ec161030e04f40af80d906620c4c0c18027005a05cc00a80dd064209ac13680ed02aa03bc668887d099a024c363834903c206e411c82210a420a5c21184ab006a0db41c3855d15bd03be06e8321027a05840c3815f01b20cc48d494c103460e94010811917c606741868a0081db0374190818717c214fc198802d164d03760c1813d002a05840c380d9066200b419280dd11fe1ca206ec1c103922eb436386ee81b3061c18f80d7066200b406c81350069036618f818701b1035e290878317c103063ac83c2812304940908cbc805b061c04880ed07520cdc02f91a920a204f404883370a0a03b41d489a10652139c03480c10956017c8d48035005a10141248423111a4ed44f189d70d82049c4f5834513be18cc27e85250049030601a81eb0a0a1ee411f80dc805b139c2d78337015207ac0e580ed01ae05a401691190492278c5648db7043e275c16980c1186d035e19b81eb09ce03b474a8e871e1a37242ce821f031e1efc627925122322bdc02e40b78a7e2f844c840918122097417581830125024607780b7066e009c19484ab0306035c0f282eb006a024482880a90d0227941418dfd02d2147c016813712a20b4c5568aa5154e0ccc35886ab05c102460f281eb0d0205cc124840324a2446476e92a915ee23e40b4838706160db414182ef012103be0c1833720ca02dc01386810652035c0f581e505d61ee411f811901bb4e9402e40d7891e2eba06acce717ee4642061c21d04a20bea05bc1f3030604fa048c5250a39019e0078338808f1d7421d81870a2e03d426580d680630c3c3b5402f806200bc530801f048a0d1419f80a904fa09fc002821f05be0cfc007801f068a0ce418d82450d623d3444987d50fb220cc0238187024e019c3459133277209da033c6b11e9a224c3ec87d51a8212bc1568dd91be60b1a023c01f048a0d0c16d86ab055a3764a0c8d2716b60b1a018c345001e0ce419f831b003e0a1453081f9048a1ac437c835706b209ec01386ab05be0ab423081ad00620c9c7a68d411b022e1444a889302621f243ec883310d6095c6ec86d708f203ec065839920f900e6843851719b900c605d9245178606bc002402f868a003c19c833f0636007c53082450d620c1c0f38f4f0c1e02a444a8893004e2144419865708460b7c69384ab2956049c8b58327071d007e0078339005e00c4189804714c2019c183862f0c1e00e402e831d067e0d140f386bd245a07e4054801f112a0c9c01385b30f92015470d4067810a173430b9012808f00bc25f8067010a18741bf83191682011c0938031068e024468982fc8123003c19c83130a4e3edc4488f6320e60cf41e08f29197d019e023812700620c4c01784ab001e0ce4183862f0122019c1a386bb0a4e504444a889110a23d8c05b82fd084e1eec839915d25aa09ec19e84f902e60f0492a815b287d02de048800f006214541924091805e011c00783070436049c018831309560ce41218291067e02a4156922d112a)) (q (ReplayFast.packedGroup 6 0x145c1d8403b8e9a4b9201cc00d054a021401c803b0ac20a8c14d82a7004e2ebc880923d00a2491428f80d722324c34984853f03de049c01ac185006a014c2778056806b0cfc01a89fa80a302141528baf001a00ec151829b00a229041c381d5155e0b7c71a4051801a009c04282a5175e2b3491e829b054e01441ea809c80a300340138085054a2ebc91e910100760a8c14d818500ba01646228d1d1cca330c6c180cf253900ee3a68baf017500e615182a5054e003401380390a2e146c28680510e021d3431d8421007602ec03a8c0502ce29cc394930d259219d4114812680a300e4286851700a201fc5f0853f024e0034013924500e2022419a91110281022614d800d004e0a9415380bb03b601d498480d51a6d01fe01c850d0a2e0a8c14d800d004e2f8429f807f0cee01dc0ed812680ff0a6c006802705460a541c38cd680f336446668d2919ea0244675407781d608f452d405180f219dc19a80390a1a145c013807f17c20e5c0938051057a01da03fc0390a1a145c29f4079810a003400880ba80730a8c15282a7001a009c01c403b8e9a18ec0a680ba80732f4c23991af06c64b2c2b2805a801b0034045904d00f20204931807f00760cbc00280a300720a441518231064a04bc28a8517016e111c04a812680730034045904d00f2009c01d92630d22023c03f81e9065e001402e92010e0a0c7405b80890552032c01c8175024e1ebc7f5808d013e48e41fe92a11059027e0068027065e01fc0459263000a017418e81e9209a01e41548039024e02dc01d8095857a2c1a046c163032a03d2045c07f065e00140138167046201748ed930c811300ec19782fe801b023403f808b04620a4410d8027065e00ec6b88327012a33d40068bdb0ef230ba006c23104363f243d7800d17963adc16880a0801b1ec47f187af0f36029c0068089130e470404f409580fe022c118803b065e001404a80a901a20af45e840a9865e01fc0458231004e0254638822b04662dac2058da6812b5284046807f011608c4148821b00760cbc1938027012a02c45ed8d3d01f2492c7ea8986812b02545eb8f6f014347045f240959f921ec47f187af0f36029c926800d130e0b448e08d3e811b01fc04582310436009c197803b1ae233fc5ea80d102ea1ec47f180a7249a022467794a11841022e01d832f01160284002408b81160cbc01d807f000a025416891c101190256197800501522702045c095004e0cbc01d807f000a0c9c121831d04be098c05780ab0162022a055cd710156027c04540af9ae233fc6108bd5011252ca055c08b29660b440448be4812b0cbc00280ab00fe00ec1978005012a470405082d101190256057832f0076001404a80a1857a31e204ac07f014202dc01d832f017e025406092ed258e4eba060c0271ae22e940ec8fc91636306a05fc0bf032a2e948da81d9190102fe59b8c5716a502de013832f0076001415e8c9481633cb460940ab863a0172054c311067d01fe01d832f00fe23d4002408fa94202bc0b3408d857a32a203fc2bb000900ee193832f0076346c0138d8101e202a45fa80af1886032c0ba87b10ef64b3c660403b811a240c0468327065e009c6c080f101522fd40578c43019605d43d78feb0f6a1ecc730803b024e01fc2a38e551cba15ac1f482a515a500ee193832f0272009c6c080af1886032c07880b701561464058823505864b1c0d481e31c96398c6f0803b011d02de09c80e7065e0c9c013829f046202b49938dc1040239341e38e628157039c5e08c271a8d0236193832f004e360472c808d1cc2152c4228126811b0c9c19780271b0203c40548bf5015e310c06581750f5e1e9c05180ab1a8e52bc0468243064a0bc40a480f7198102ae19783271cb2009c6c080f101522fd40578c43019605d43d98fef02c639742a880aa815f098c92840ab81fe3df459e8475198239341c580e281530c9c19780a5004e02ac054816681570cbc19380271b0203c466940a9a942310a050c1e9046d026e0d48d0a8123422c74340878c9a0d52014c02921f1016602c808681074cf40b3407f9cc215346c0406994222754356803080972a84a0889f0806b27c44f989c109fa0562010c33f13fe3b1c4f840158c56294a003c015030e04f401a91a9030601a40108007004e00b405d86db0eb21b94937851b009646144a6851f02aa07d443e404b830e04f401a8015235200b400380bb0eb2060c937851b00d2072c368802101422f84880804b198e38e468f837518da0954967404b8042061c01a91a9027a060c03480150eb249bc28d80a117c20f240e586d1000e009c016807f197a332c6598c7701220b3c17487dd0fbe1e6c7f1804b179e057c0ef8c7e80ff00840c38035235204f40c18069002a1d64937851b01422f841e486e5000e009c01682bd1c8234647028e5f259e1e3c3ca87a70efe1fec0258bf302be2c146a28e4903420e4c792404b81a602aa00ac183027a00d40c391a90042001c013802d018200540b081650a1a02ec8c28be10dca14bc03f804b09d501fe1e58e66802b060c09e803500d2026c00a8187235206f41a780830831005604d8021030e00d48d4813d030601a404180a117c2009c060802d015200540f0852f0042061c01a91a9027a060c03480a117c2072c0038027005a02bc0af88d900fe08e417740af815e) (ReplayFast.packedGroup 6 0x27aa01ac00b13d6002c01a89eb0a52277201ac9df13ba149c2798126802714944ef400b802a0c7c9548013009243e49cb80351c2251c4005871d0c3e491401c8153011600dc03381370046278c16489dc806f00cc27c837307720d74200803707e100e618f861f060600a47b985f91d9a49141804035a6e60c7c30f80290d4a104401a840f08260d4430f8361005100d618f861f26e61924108831f04f201945c48029056a1a94922806f080e0df403f858906a100a615982e2801700a401c831f0c3e49140138015001600d40b8816b08e63e1c073815307c608545e040358a360c7c014807b02a600a401c831f066a009c00a800b248a00cc01a83e329e20d6c05681412552444201ac31f005200e4922851b00f6058c19a824325fa009c28f93091c221d3c8ee930d15b2045c5d98127255200d203dc0271d9a020a014c31f009243e418f80290072090c922801500f60a04024808506063dcc15a82170066022406f81c881130054014831f0486060c88c8e11011204da042c31f0486060c88c8085248a1d3c0a9815b02ae0584019808b03921654061835d001611ca045c153248a055c019804901bd021618f83e31d9a05840058f8680530c7c9228049005243e4121801500f6384409b871d00ce1aa492882810676008c20982db24264c5485489cc805300547088137010a00a4044c039002a01ec140874f0e3a049c03392a90d5214ec01180890b2a4f7c442888910661da40459027138e023676681632425022e38e80670d52353c51140898a761c74033812706e213f413240858296079419d407b80721d3c0078127002a182c318824300920c7c7088137248a1aa4212872f255244449cb80230fa201ec27e8b510e1616cc443888510a2204c41987bb07ce3d4c0428111144d021698a85ab06d207048bd81e5138e0c4454e407b802a04dc01186b7002628cc51182df01be4c541fc8e01241201ec1bc85b31761020635682ca80ff1a7c0e140038c1a000a03cc571070101de02383ec80eb0e24033407180220dfa032c323040d014e1d986370e4a22447b184dd0d261a3c0dd404182524a6a01ec4ff0c22112c37b82af061a1c4c442844d10d6161c5b181450191005600a8075060e1bdc032803d0e3a1d3ca348f5d28e2414c0208747062628a450589f90d5e291c527844b0562160c354805326a61a640ff86350fd222142f882f909b21c2a032c015060e18447c48a1a807b00540328a0b14a627e401e8a290a62435c52380710a22279201ec307002a00f43ad8a4f14a601d426a90dd1f12074a01ec0151f1201d426a830703a6286c0328a0b14a600544fc803d149e1aa486e88eb14522794031c5310a2100f600a84c9030e00f421e843700be015a029c01513ca1174529401b8a4a4454206887f11223e042d8871e802b018c03a84d500a6005495484530a42006c52386cd060e43b418f89e5019a282a029c30700ea049c029840d112213f403180770e1e21fc7c0807914a621047d388270626291c0a184eb0612018a03cc079288a282a03cc30700ea0b9c3f792a9064227e459589e480a7049c031807700a621fc03c8a53060e51141868a0a80a70c1c834805280f30c1c03a84fd1f023b1441388411f4e050c1798313148e0c24505406380ea0c1c514812700fe28a4093830700ea148c0318a4f20c6014a031c12700c6282c183807509fa45f4781831310f62792031c1271452018c183807500f201fe3f28a5280c70c1c30880630a2a286a03cc30700ea13f47088a4f0d5a0444385406380c60c1a03bc6ad060d01d603a9465146901d603b8d5500ea01de28f8a3480eb01d42e88a3480eb282c032c06514a501c67ba911d112616cc3ec8c8f06be293a032c9f9209e0c1a029c0531435018e029888280af0d0c00680ba80a73b6c81981ed06ce18841db851b008a119483d83f72172190c90086a1234101467f88c8e8073012418f9106806f058c23940178c16049c9ef870d09fa0e52008c00d00a202ec3398661007200dc0088027159a48f4096801705460a9c1bb83af123e0d8c34d8a70802300dc0428011001a02ec3ae8661004e2b3491e8037002e00e401d812d05460a6c153845302ce05ac928851b0a1a4cf47da809908de1a6c0fe839b093d00de00b82a5054e0034013803700ea02ec339816702d6146c33192c8806f01c401b8051866a005c00682a3004e059c0b5851b267a025c0028f7300b900de01c80271abd005e01c8a73054a0a9c006802700a6015c0388d5f007204b4539805100ae005c01b8071023e009c00682a7054a0a6c029803b08ea0a8c19a8c9f071e058c03b807f00c500de038811f004e003415382a50536014c01d8475054619dc21a840107f62f040ed803724724804031401780ae01c408f8027001a0a9c152829b007204b4539805300a2150401d84750546247c34d869f206e01949228ed1261a254c33b801700f2018e0db800500c6497c60d8bd119a63252032c2a3007204b40288027001a0a9c152829b14e6014c250853700ae01c401d8729261a357c96483350cea01dc1c74057854e02040324053811203fc31e805700ea14dc24c923d159a13448ff805281130204826407fa48a4c32028c051024d015e31e80ff00ea48f4566841d21ee4d2c0378053a48a10b2028c039025a0a9c01383bb0882))) (q (q (ReplayFast.packedGroup 6 0x13f42ee85e10c22182c00d8011061a280405c80ab011a163404c40138026147c01789f30a3e004c017812700061c7427e829d006a0c741828143224230c400a8d06806b000c356908913e2000c27e89d70c6e27043098311104a3bec0a186b9272627da017c0030d5a049c35e802f09fa0a74844911f02860c148ed8051006a2772028c00309fa1ab435e911f1286136c170863711d6006c18880a3138900d600189bf27e20c443198ed4805f000c356871d1392184c1888ed91bf2001443f89df1d8a00bc290851114c900be7d38f7b005e28ca009c1270026147c4f9829d0006145401a905f13dd004e35e8013006b082c28f870500061ab428a87ed06e20a1c008806f01ae069404f40138a3e000c35681270e3a148414e8a650a22004c7ba88910ece41a428a8a14805f01f4182831d080e433430f8153010601fa00ec003144200744f5402586a6030a00fc92d06ce02a2007c2af00ba0bda001c0670df20cfc001832d00ea0c5c03280350c5e049c01282fd0c1a01440ff800f067a0d941d9842b2155003e007800300ea007c01a802500ce0cfc35e8065065a0c5c7a7889510a2049c17e91fd0b6601444478143005e090c192862f0f7609ec0a3833b02e6354c029402f805e0dc2028c067067e1af4001807500ca0cb418b8f4f112a214401a8127004a0bf48fe862f0f760774213860d11221f9c8fc88930fb2202c158805505f201442f782050f9a0f6c1ec84f906a6430c255807280ab019c19f86bd000601d4032832d062e3d3c44a8851006a049c01282fd23fa18bc3dd81dd0b66109c30688910fce47e4405801f001e050ca5a939f067a00be0a3802e80a73b741a3402f8b9e0e32012c067067e1af4001807500ca0cb418b8f4f11221f9c8fc8a610a36444c11693f30689000e19f800305fa009401788931066019412294190b6640ca017c05b00ce3dd431c8344804b000c17e833f001e019c0178025006a091428980531eea4f141a285210a2204aa029c2df0d56019c35e889511262144419935707ba0c6422980b2806b1d6c00f4025804a000c0cc82fc804b0d1c00182fd00ce0cfc01783651ef6188444a88490c5e1c1431c802504163c9c18c82771a0640ca017c00323da0bf2012c067067e0d1418d88510f9218bc0078a61005e2a2c43280870b660152001c51f006a1834033862f07920cfc35e835906ae0cf41d98053024e0dc41b28427082a05dc0018f7b004a202c428889707224e7c8fe876901a619a2029c33d0766014c033803500c60d1ca0984f90769018e029830500ce0cfc1a2831b0d7a4e0c44a87c900a600d4298814f10ca298410591db1eee4e54155869f0d4a0b6418c4053806a019c19f86bd0286056c19e83cf068e0144029834506364e0c44a884903e209149e490d70631014e19f80350286056c0288067067a0f3c031834680a30cf4033812706ca34ec384403580ce0cfc0288035014e0d1418d809514c2147c1e48067067a0dc41b28052812b019c19f80a7068a0c6c35e8051006a0f24382820b012a0314057833d06e20d9413040a78196029c86640cb863a0c1430f924502a6032a028c065048a0044033833f0d7a00e404d80d106320d1418d805127050196042801e802b019400a404b8c9a012a023c047002900ee01d80148023004400a40dfa5920052038c07100290376809801481b7193408c40d9848e005206bd31f0029031e063801481ab4f4c00a40d187fe0052067cce5002903369d5801481970f4c00a40c99bc60052062c50f0029030e9d78014818319345aa40bf9306005205dc42f002902de3db80148163197c00a40af99320052055cc7b002902a63018014814f0cac00a40a3a14e0052050d38d0029027e1208014813b4edc00a409ba772005204cd3790029025e98d8014812b3ca400a4093a6020052048c5c70029023e8048014811b21bc00a408b9f8e0052044c5bf002902163ac80148107199400a407d8c7e005203dc63d002901be30e801480b7186c00a40398c2e005201bc74d002900d63ae8014806719f400a402d8d020052005c4210015001e30f9245006a00b40038ecd06063dcc01485f90601001e0b08929000e12ca016c51f005a491430f830302a600cc76885f921c60c02016c33b005a1d6c0328e110c3e4914382869f0d4a00a401c930d23ba01f49f180370a7e0c042f985f7013648ca01bc4bf006d00e619d802d0eb60194708851505420a7c02d848f285229ac00a803924c22b2c55c858d084e119a02dd1110126050434f86f30d7e53c201ac02d0eb6384430f92450e0a1b7437486e7066a0bb419b93e3006a1a94014803700b602345e19232806f0dec25240358e0a3b440bd923e805b00b48718037000900b605d869f0d4a00b41a08005006a0a8401bc345062226fa01ac2eb00ca00d400a8e1105523ea428a89eb006e0d12016c2ed030600b4376839d08dd019630f80110eb20d0405d818302fe0ef4016859b0322069c9fd8caf1da20f84014404989fa210201cc1270a3e0d1401a801513be13f44eb86bd1b2d00de4ef868513b500d600a8035006e012401c80650a421e0a032c0131581012600a8035006e00e42908783122224341a590d715861ab40c385d3154a36b456280db1f7d00e6292829d11420d1423a8f8921ae276c0f889e309fe367c09b40378016) (ReplayFast.packedGroup 6 0x10a007c003061a280a003c003000e1ab4000800f110a008c41981370016000c16f941926ae16cc311859307ea08648e0830d246d003e001800b28ca005a003c00101b21d2470380010e921b143768001000e002c3a48127000603640028395001e0bb48be832909fa00343628f0304361c046e98013002a006c92880b502c6030401f80e51622298c0268521170603e4020804e80372c4c36f8166802b049c57580f5081203046308779180d004e31480b90a3635747c1400f8d8a1d2437840078ba2000600780070002275400182c11db2221c00488850faa20cc0028013002a27fc156908f00d1005600186f71f5647b44f58a210502075a000c00f000e3e14093851f0002284402c801c8027003c4ff808514ae0384a0c819f0b66037a003c1270006003c51d84fd13fe004c003808514ae00544ea82c1225e221401c8218802b049c001800f147613f43568015144201ec7a98a1100c2189c88989ea802b01bc0938003001e28ec8828887110a202c41994190b660044001807b0066108c01292e6800f004c0938003001e28ec27e89ff119a021c443887f10163bcc0038a1100c22cac00489eb002a444c5108c0d084e28bc973835324c1005600789d5002a0424510401583f6003c001812709fa2334443860b181a3de45178539181d001e0078003024e28ec27e88cd110e202c00389d5058200545108c0d084e28bc9738c1106a627ac0bc8305219a055c0144015801e000c09384fd119a221c42887c7002a27ac3108406802b089c3468a8a800f003c0018127147613f40034013801e28ec4ff8003024e004c52b80050582018428a8a21220a221c442880b106650642d98015084e4b9c1a98c62802b004403780dc8027000c007801305820012009c1270006003c51d84fd002a284400980078c16233444388510a2a2884213801b04f6003414886570c62001a00dc00f1476049c00184fd119a221c405860b0a2a2884213939f014a484a009c00f002a2844105870513fe0ab4008806f01a201c44f58a4d017e04ec02b809d05b60c4c7d98013016e03a402f83a3011d00560798002802716cc016400f8e3a004c00a801f001e0e54087400f803e004c00186ad005e1c3c43f8ec5001e1c7400182cd20d60b92007c1270026006c00f802f0042000c356870f110a20cc00789ed279a280c6a780cf1419003e0018127209e004c00d801f005e009c356870f10fe3bcc76283c1279a27c414485e908f6003a010c0030e3a3b1c9e68a03209e0082013c01b279a000c013904f13e2049c001801f004e0abc356802f0e1e21fc7798ec5051217a41e0847b05ed009e00186ad024e006c0098035004e280201ac01300061ab400f8127005e1c3c43f8ec500361e8c4ec863705124f34501402f8036004c00186ad024e01741868035004f1c0c001906910fe3b141e093cd1406504414480970c6e276200fc01f0006049c2808013004e00bc82789ef003e0004013402f80020dba013c01f0026009c85d836e804f007c09380030a021ab41578027138a423c0184027855e000c82786ad00963b0a00fc003002a004c1ef401b802a000c00d8633005e009c27c804913920dc43098ed9110e214400f4049800600bc02482af209e1ab4846804b828600c44e040498006009c009802f00ba006c35c8633002a1ab44e18a0506de184c86f9070804f004c017805d0036000c356871d0e1e21fc7628f6b00b2049c00d80030d5a004c017805d0e1e21fc7628fa700920f0438185210c660a2435c85830c9601443038609004e280c4e382af0fb600c42248b18804f049c0018013003600bc02e86330d5a1c3c43f8ec505123e9c024805107821c0c7b583130a42221c42480150e3a3b740138bef00961b2400c80b10009009e32586b90c661c741b483770b4606ac13882790022009c05e840501b613145ab40518782000c356870f10fe3b147d385211de607dc107821300d6050c0078a030366000c356870f10fe3b147d385210782083c109806b0bf222144f6804b0d920864506404b88b64f2c90c4049802600bc02e80150e3a043a017c0150026000c1ef801b0d72004c0018127005e13e42808035061a0abc8c380490e060f0406a809713b50126001830d0d72160c356860b10d21f6c29093be806b0004500402f80361ae400980030d5a049ca6e8fa7050e2244008876720d24454186823b1401006e009802f0005005600980030d5a049c27e829d2112005402e840d11223e9c00d802f9412413c4fb402b8846373a00dc0030036413c20f8003005e022200dc03514050056093801300061ab414e84fd002a1c2c43f8ec5009200ac6c9804b0b66049c00184fd053a004c015801b00221ab400a870b10fe3b140248313110a20cc6c782db067605fc0c180ba8097049c009800309fa0a74015801b00f6004402886ad002a1c2c43f8ec500920c4c7d390890126364c9688e0f011603242048b9a8037006c001402b80a2000c27e86ad002a1c2c43f8ec500920c4c7d38053209e0014042862f0d0a0154015888d009500ae00280850b661b9c623827b00560cea02acda522262862029c00309fa1ab400a870b10fe3b147d39089140628240488f7b13d9014600184fd0d5a0054385887f1d8a3e9c844830d1406282401ad3ed00060284017c5c10037348c09b40158006)) (q (ReplayFast.packedGroup 5 0x25241608008801b11d40028a2111ca00042a080031dee435c51d85e71499002e3ad841a800b00047c480010a2e0004002800b1426003c03b875b0019003e00180050016284c00380011dee048ca0688910ece224c4198a1508961aec37b86a901023b6450089c50e0a082c31187ed13de457ca0c8a190b66474407e400b800a22dc45a80010006001c305853121ae07c450c80770b6a27bc6ad81330a224aca002c001000e000c005875b00320004005875b00ee1ac400186a91dee001c317860b0a821bdc27f94070d0a0ecca368521110e221440588511066372c00293690b7216dc00788bf002215e425584c709961b6400984290ca200545b18d6f0be202f405689dd03f2044a00ac0030d5200042a08dc28027368449986568023000c000875b00ee1aa4a3688871016108c2b792e706a611ca007c4bb216600ac2bc400b80023bdc0038003001601dc26481f10bb2003451189f109fe1a1469a85210ba615dc0c4818b086e01e402f834d20f2397457c8730801b00040038003030e18bc30585d3083614842118437087a503402f8895241e41e2005c6b100061aa400080070c5e182c2a08187001614847cb857b02fa12ac26583ef0396003427f940728da36c46f688bb117e221c44285b710a220cc4878114801b1b4400380190005002e00380030da21a1400c4007808e0002002c1870003049c0008007000a000c356800b001a45f4506813713f62744157803100763b640a18a2b07d6139451b400d8016000c1898321001a27444df89c3289e0362006c321001a0c4c00580031db221fc779800f23f203643a481cd13b1001600186a9024e001c000800b000a00444f689c1055e3b640188143255227c435a84e107d627ca008c001000e049c002800b00ba004400992a90029004e0098003062a26fc3098495095e4aa44ee40118006049c000800b000e450c00a801725a63b648828011006e026c02289c4802f049c000800b000e450c00a82ad00060014354805d110e221440587d510660384a0c8d4f033e16cc4e3803102860fac06f90330b2e288c1f3835316fd005600186a9002d004e00186a90016004c8a18015002f270c5018ed92136353a00ac0030d52178c4398d4f28a2271a009c2df055a000c354801305ea178c11287e910e61f546938d4f1be60b12009c2df055a1adc005800313b2270c76c88850fb21c8412d82d4800b002c02e8013006e0012009c3210626000c354800b28aa221443f88331de6004ca0c82ad0e4216d417a8a08802727b48fc89c0801f000c506914113cd001e000800b024e000c0038011006e031c00980cd28ca00141ca800f0a46) (ReplayFast.packedGroup 2 0x2061c003800304ea0002001c0011f12000428b8187000a000c51080090d5a295c2e9800b0a42108c0df8ef7145e418451d4009800a288400380030c22000428b818711ca23a42a086f70d52003477b8a2f14761ad422584ff076651b401e8f37110e21fc50881431016476c0b689ff00da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28671 : (runProg 6 (evenMask 217) (s28671,get4 s28671 0) p28671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h64 h74 h78 h79 h91 h94 h96 h103 h106 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s28671 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1039 53),(R (R Z4967 u15 15) u79 79),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2008 103),(R Z6868 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2749 117),Z7638,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3874,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1186,Z5157,Z1186,Z1186⟩,⟨Z2204,(R (R Z7067 u64 64) u74 74),Z2204,Z2204⟩,⟨Z2910,(R Z7766 u94 94),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z427 65),Z4180,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u94 94),Z5555,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2362,Z7204,Z2362,Z2362⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z797 78),Z4612,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u103 Z1808 103),Z6521,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2506,(R Z7443 u64 64),Z2506,Z2506⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3730,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,(R (R Z5001 u15 15) u79 79),Z1088,Z1088⟩,⟨(R u103 Z2029 103),(R Z6916 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7672 u64 64),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4053 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1222 96),(R Z5208 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2237,(R (R Z7094 u64 64) u74 74),Z2237,Z2237⟩,⟨(R u121 Z2940 121),(R Z7829 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4252,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1588 96),Z5794,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2401,(R (R Z7256 u64 64) u94 94),Z2401,Z2401⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z887 u50 50),Z4658,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u68 Z1854 68),(R (R Z6568 u64 64) u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2635,Z7475,Z2635,Z2635⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3762,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1128 u94 94),(R (R Z5039 u15 15) u79 79),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2070,Z6989,Z2070,Z2070⟩,⟨(R u117 Z2843 117),Z7702,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4088 u15 15) u79 79),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u26 Z1305 26),Z5285,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u106 Z2272 106),(R (R Z7127 u64 64) u74 74),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z595 u74 74),Z4390,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R (R Z6168 u64 64) u74 74),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2454,Z7337,Z2454,Z2454⟩,Z3263⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4906 u15 15) u79 79) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6700 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u114 Z2694 114),(R Z7521 u64 64),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3828,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1161,Z5071,Z1161,Z1161⟩,⟨(R u121 Z2126 121),(R Z7033 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2894,(R Z7731 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4115 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1403,(R Z5477 u91 91),Z1403,Z1403⟩,⟨Z2319,(R Z7167 u74 74),Z2319,Z2319⟩,Z3087⟩,⟨⟨(R u78 Z682 78),Z4498,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u114 (R u106 Z1746 106) 114),Z6332,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨Z2483,Z7414,Z2483,Z2483⟩,Z3317⟩,⟨⟨(R u68 Z999 68),(R (R Z4930 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,Z6803,Z1957,Z1957⟩,⟨(R u53 Z2724 53),(R Z7587 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3671,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1056 117),(R (R Z4974 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2012 103),(R Z6882 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2753,(R Z7642 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z176 1),Z3878,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1198,Z5162,Z1198,Z1198⟩,⟨Z2213,(R Z7071 u74 74),Z2213,Z2213⟩,⟨(R u57 Z2917 57),Z7783,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4218,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1499,Z5564,Z1499,Z1499⟩,⟨(R u78 Z2378 78),Z7221,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3175⟩,⟨⟨(R u96 Z803 96),Z4620,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1825 4),(R Z6536 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2598 114),(R Z7449 u94 94),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1100,(R (R Z5025 u15 15) u79 79),Z1100,Z1100⟩,⟨Z2046,Z6940,Z2046,Z2046⟩,⟨(R u117 Z2789 117),(R Z7677 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4062 u15 15) u79 79) u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1231,(R Z5219 u91 91),Z1231,Z1231⟩,⟨Z2241,(R (R Z7106 u64 64) u74 74),Z2241,Z2241⟩,⟨(R u57 Z2947 57),(R Z7836 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4334 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1638 96),Z5819,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2413,(R Z7264 u64 64),Z2413,Z2413⟩,Z3242⟩,⟨⟨(R Z911 u90 90),Z4700,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1862 68),Z6592,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2660 u113 113),Z7479,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3789,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1134,(R (R Z5048 u15 15) u79 79),Z1134,Z1134⟩,⟨Z2083,(R Z6997 u94 94),Z2083,Z2083⟩,⟨(R u117 Z2847 117),Z7709,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4094 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1343,Z5296,Z1343,Z1343⟩,⟨(R u106 Z2280 106),(R (R (R Z7136 u64 64) u74 74) u94 94),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u121 Z3028 121)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4414,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u65 Z1689 65),Z6224,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,(R (R Z7361 u64 64) u94 94),Z2459,Z2459⟩,(R u96 Z3297 96)⟩,⟨⟨(R Z969 u91 91),(R (R Z4913 u15 15) u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,Z6725,Z1924,Z1924⟩,⟨Z2700,(R Z7538 u64 64),Z2700,Z2700⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3835,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1169,(R Z5101 u91 91),Z1169,Z1169⟩,⟨(R u106 Z2173 106),(R Z7040 u74 74),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2898,(R (R Z7740 u64 64) u94 94),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4119 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1419 u32 32),(R Z5485 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2325,(R (R Z7172 u64 64) u74 74),Z2325,Z2325⟩,Z3097⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z4506,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨Z1765,Z6344,Z1765,Z1765⟩,⟨Z2489,Z7423,Z2489,Z2489⟩,Z3337⟩,⟨⟨(R u68 Z1008 68),(R (R Z4935 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1965,Z6826,Z1965,Z1965⟩,⟨(R u53 Z2729 53),Z7599,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1064 117),(R (R Z4978 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2020 103),(R Z6889 u74 74),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2761 53),(R Z7649 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3882,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u96 Z1210 96),Z5170,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2222,(R Z7079 u74 74),Z2222,Z2222⟩,⟨(R u57 Z2922 57),(R Z7793 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4223,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u26 Z1518 26),Z5582,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u78 Z2384 78),(R Z7237 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u1 Z823 1),Z4634,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1833 4),(R Z6548 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z7460 u64 64),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3743,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R (R Z5029 u15 15) u79 79),Z1114,Z1114⟩,⟨(R Z2055 u39 39),Z6953,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2810 53),(R Z7686 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4067 u15 15) u79 79),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1248 57),Z5233,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,(R Z7114 u74 74),Z2259,Z2259⟩,⟨(R u57 Z3000 57),Z7843,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4342 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1642 96),(R Z5989 u94 94),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u103 Z2432 103),(R Z7286 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3246⟩,⟨⟨Z935,Z4718,Z935,Z935⟩,⟨Z1871,Z6660,Z1871,Z1871⟩,⟨(R Z2665 u113 113),(R Z7485 u64 64),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3799,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1146,(R (R Z5052 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u57 Z2102 57),(R Z7015 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2878,Z7719,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4105 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1349,(R Z5424 u91 91),Z1349,Z1349⟩,⟨Z2285,(R Z7149 u74 74),Z2285,Z2285⟩,Z3052⟩,⟨⟨(R Z624 u14 14),Z4419,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R Z1706 u113 113),Z6284,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2467,(R Z7391 u64 64),Z2467,Z2467⟩,(R u96 Z3303 96)⟩,⟨⟨(R u4 Z978 4),(R (R Z4918 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,(R (R Z6747 u64 64) u74 74),Z1937,Z1937⟩,⟨(R u114 Z2705 114),Z7567,(R u114 Z2705 114),(R u114 Z2705 114)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3858,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1177,Z5111,Z1177,Z1177⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z7047 u74 74),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨Z2902,(R Z7755 u94 94),Z2902,Z2902⟩⟩,⟨⟨Z384,Z4154,Z384,Z384⟩,⟨Z1447,(R Z5501 u91 91),Z1447,Z1447⟩,⟨Z2344,Z7189,Z2344,Z2344⟩,(R Z3101 u122 122)⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),Z4590,(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨Z1789,Z6440,Z1789,Z1789⟩,⟨Z2498,Z7432,Z2498,Z2498⟩,Z3353⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1972,Z6835,Z1972,Z1972⟩,⟨(R u53 Z2736 53),(R Z7617 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,(R (R Z4997 u15 15) u79 79),Z1070,Z1070⟩,⟨(R u103 Z2025 103),(R Z6898 u74 74),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2781 117),(R Z7659 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3886,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1216 96),Z5177,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2233,(R Z7084 u74 74),Z2233,Z2233⟩,⟨(R u57 Z2929 57),(R Z7814 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4242,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1568,Z5691,Z1568,Z1568⟩,⟨(R u78 Z2389 78),Z7245,(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u65 Z849 65),Z4642,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),(R Z6557 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7469,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3756,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1123 u94 94),(R (R Z5034 u15 15) u79 79),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2062 103),Z6976,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2833 117),(R Z7694 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4076 u15 15) u79 79),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u26 Z1289 26),Z5257,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2268 u42 42),(R Z7122 u74 74),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3010 57),(R Z7850 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4364 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1652 96),(R Z6112 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2439,(R Z7292 u64 64),Z2439,Z2439⟩,Z3258⟩,⟨⟨Z944,Z4728,Z944,Z944⟩,⟨(R u117 Z1903 117),Z6677,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2684,Z7509,Z2684,Z2684⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3806,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1155,(R (R Z5056 u15 15) u79 79),Z1155,Z1155⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7026 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2884 u64 64),(R Z7726 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4110 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1367,(R Z5452 u91 91),Z1367,Z1367⟩,⟨Z2304,(R Z7161 u74 74),Z2304,Z2304⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z634 78),Z4484,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1737 u42 42) u50 50),(R Z6309 u94 94),(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,⟨(R Z2477 u64 64),(R Z7401 u94 94),(R Z2477 u64 64),(R Z2477 u64 64)⟩,(R u96 Z3308 96)⟩,⟨⟨(R u4 Z986 4),(R (R Z4923 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1947,Z6787,Z1947,Z1947⟩,⟨Z2710,(R Z7578 u94 94),Z2710,Z2710⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3862,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1181,Z5131,Z1181,Z1181⟩,⟨Z2193,(R (R Z7052 u64 64) u74 74),Z2193,Z2193⟩,⟨Z2906,(R Z7760 u94 94),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z398 1),Z4162,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1473,(R Z5508 u91 91),Z1473,Z1473⟩,⟨Z2348,Z7196,Z2348,Z2348⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4604,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u103 Z1797 103),Z6484,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2502,Z7438,Z2502,Z2502⟩,Z3372⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1976,(R (R Z6847 u64 64) u94 94),Z1976,Z1976⟩,⟨(R u117 Z2741 117),(R Z7629 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1041 53),(R (R Z4970 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2009 103),(R Z6873 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2750 117),Z7639,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3875,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1189,Z5158,Z1189,Z1189⟩,⟨Z2207,(R Z7068 u74 74),Z2207,Z2207⟩,⟨Z2911,(R (R Z7767 u64 64) u94 94),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z428 65),Z4182,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1496 u94 94),Z5557,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z7205 u94 94),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4614,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1815,Z6524,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7444 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3732,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1090,(R (R Z5021 u15 15) u79 79),Z1090,Z1090⟩,⟨Z2030,(R Z6931 u64 64),Z2030,Z2030⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7674,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4054 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1223 96),(R Z5213 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2238,(R Z7095 u74 74),Z2238,Z2238⟩,⟨(R u121 Z2941 121),(R Z7831 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4314 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1594,Z5800,Z1594,Z1594⟩,⟨Z2402,Z7259,Z2402,Z2402⟩,(R Z3234 u64 64)⟩,⟨⟨(R u114 Z894 114),Z4668,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u68 Z1857 68),Z6580,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2639,Z7476,Z2639,Z2639⟩,Z3428⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z1129,(R (R Z5040 u15 15) u79 79),Z1129,Z1129⟩,⟨Z2073,(R Z6991 u64 64),Z2073,Z2073⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7704 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4090 u15 15) u79 79),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u26 Z1310 26),Z5287,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2276,(R (R Z7128 u74 74) u94 94),Z2276,Z2276⟩,(R u57 Z3015 57)⟩,⟨⟨Z599,Z4394,Z599,Z599⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6176,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2455,(R Z7342 u64 64),Z2455,Z2455⟩,(R u96 Z3294 96)⟩,⟨⟨Z966,(R (R Z4907 u15 15) u79 79),Z966,Z966⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6704,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u114 Z2695 114),(R Z7525 u94 94),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3829,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1163,Z5072,Z1163,Z1163⟩,⟨(R u121 Z2128 121),(R Z7035 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2895,(R Z7732 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4116 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1404,(R Z5478 u91 91),Z1404,Z1404⟩,⟨Z2320,(R (R Z7169 u64 64) u74 74),Z2320,Z2320⟩,Z3088⟩,⟨⟨(R u78 Z687 78),Z4500,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u106 Z1749 106),Z6333,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2485,Z7417,Z2485,Z2485⟩,Z3319⟩,⟨⟨(R u68 Z1002 68),(R (R Z4932 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1961,(R Z6805 u64 64),Z1961,Z1961⟩,⟨(R u53 Z2725 53),(R Z7588 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1058 117),(R (R Z4975 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2013 103),(R Z6883 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2755 53),(R Z7643 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3879,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1203 u32 32),Z5164,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2216,(R (R Z7072 u74 74) u94 94),Z2216,Z2216⟩,⟨(R u57 Z2918 57),(R Z7786 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z493,Z4220,Z493,Z493⟩,⟨(R u26 Z1505 26),Z5568,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u106 Z2379 106),Z7223,(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u96 Z804 96),Z4622,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1827 4),(R Z6537 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2599 114),(R Z7450 u94 94),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,(R (R Z5026 u15 15) u79 79),Z1103,Z1103⟩,⟨Z2047,Z6943,Z2047,Z2047⟩,⟨Z2806,(R Z7681 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4063 u15 15) u79 79) u91 91),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1235,(R Z5220 u91 91),Z1235,Z1235⟩,⟨Z2242,(R Z7107 u74 74),Z2242,Z2242⟩,⟨(R u57 (R u26 Z2950 26) 57),Z7837,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4336 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1639 96),Z5821,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z7277 u64 64),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,Z3243⟩,⟨⟨Z917,Z4704,Z917,Z917⟩,⟨(R u68 Z1863 68),(R Z6597 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2661 u113 113),Z7480,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3793,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R (R Z5049 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u57 Z2095 57),(R (R Z7000 u64 64) u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7711 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4096 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1344,Z5297,Z1344,Z1344⟩,⟨(R u106 Z2281 106),(R Z7142 u74 74),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4416,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u65 Z1692 65),(R Z6253 u94 94),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,Z7367,Z2461,Z2461⟩,Z3298⟩,⟨⟨Z970,(R (R Z4914 u15 15) u79 79),Z970,Z970⟩,⟨Z1928,(R Z6730 u64 64),Z1928,Z1928⟩,⟨Z2701,(R Z7551 u64 64),Z2701,Z2701⟩,Z3545⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3837,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1172,Z5103,Z1172,Z1172⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z7042 u74 74),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z2899,(R (R Z7747 u64 64) u94 94),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4120 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1438 96),(R Z5492 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2334,Z7176,Z2334,Z2334⟩,Z3098⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),Z4508,(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨Z1773,(R Z6348 u64 64),Z1773,Z1773⟩,⟨Z2490,(R Z7424 u94 94),Z2490,Z2490⟩,Z3341⟩,⟨⟨(R u68 Z1010 68),(R (R Z4936 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1966,(R Z6828 u64 64),Z1966,Z1966⟩,⟨(R u53 Z2731 53),Z7601,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1065 117),(R (R Z4993 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2021 103),(R Z6890 u74 74),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2762 53),(R (R Z7651 u64 64) u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3883,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1211,Z5171,Z1211,Z1211⟩,⟨Z2224,(R Z7080 u74 74),Z2224,Z2224⟩,⟨(R u57 Z2926 57),(R Z7795 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z517,Z4224,Z517,Z517⟩,⟨Z1553,Z5583,Z1553,Z1553⟩,⟨(R u106 Z2385 106),(R Z7238 u94 94),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3183⟩,⟨⟨(R u65 Z840 65),Z4636,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),(R Z6549 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7462,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3749,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,(R (R Z5031 u15 15) u79 79),Z1115,Z1115⟩,⟨(R u103 Z2058 103),(R Z6958 u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2817 53),(R Z7687 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z264,(R (R Z4068 u15 15) u79 79),Z264,Z264⟩,⟨(R u121 Z1279 121),Z5250,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2261,(R Z7115 u74 74),Z2261,Z2261⟩,⟨(R u57 Z3001 57),(R Z7845 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4354 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1649 96),Z6008,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2433,Z7287,Z2433,Z2433⟩,Z3247⟩,⟨⟨Z938,Z4722,Z938,Z938⟩,⟨(R u53 Z1879 53),Z6664,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2666,(R Z7487 u64 64),Z2666,Z2666⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3800,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1148,(R (R Z5053 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7021 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2880 u64 64),Z7720,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4106 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1358,(R Z5429 u91 91),Z1358,Z1358⟩,⟨Z2293,(R Z7150 u74 74),Z2293,Z2293⟩,Z3072⟩,⟨⟨(R u78 Z631 78),Z4478,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1712,(R Z6292 u64 64),Z1712,Z1712⟩,⟨Z2469,(R Z7397 u64 64),Z2469,Z2469⟩,(R u96 Z3305 96)⟩,⟨⟨(R u4 Z980 4),(R (R Z4919 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1939,Z6750,Z1939,Z1939⟩,⟨(R u114 Z2706 114),Z7574,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3859,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1178,Z5112,Z1178,Z1178⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z7048 u74 74),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨Z2903,(R Z7756 u94 94),Z2903,Z2903⟩⟩,⟨⟨Z387,Z4156,Z387,Z387⟩,⟨Z1450,(R Z5502 u91 91),Z1450,Z1450⟩,⟨Z2345,Z7190,Z2345,Z2345⟩,(R Z3102 u122 122)⟩,⟨⟨Z758,Z4592,Z758,Z758⟩,⟨(R Z1790 u39 39),(R Z6445 u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2499,(R Z7433 u64 64),Z2499,Z2499⟩,Z3355⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1973,Z6836,Z1973,Z1973⟩,⟨(R u117 Z2737 117),Z7619,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R (R Z4998 u15 15) u79 79),Z1076,Z1076⟩,⟨(R u103 Z2026 103),(R (R Z6900 u64 64) u74 74),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2782 117),Z7661,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3938,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1217 96),Z5188,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2234,(R Z7087 u74 74),Z2234,Z2234⟩,⟨(R u121 Z2935 121),(R Z7817 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4244,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1571,Z5705,Z1571,Z1571⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z7247 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u65 Z851 65),Z4644,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1848 68),(R Z6560 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2613,Z7472,Z2613,Z2613⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3758,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1124 u94 94),(R (R Z5035 u15 15) u79 79),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2064 103),Z6978,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2834 117),(R (R Z7696 u64 64) u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z277,(R (R Z4085 u15 15) u79 79),Z277,Z277⟩,⟨(R u26 Z1299 26),Z5277,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u106 Z2269 106),(R Z7124 u74 74),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3011 57),(R Z7851 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4366 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z6129 u74 74) u94 94),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u103 Z2441 103),Z7295,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3259⟩,⟨⟨Z947,Z4730,Z947,Z947⟩,⟨(R u117 Z1905 117),Z6680,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2689 u50 50),(R Z7511 u64 64),(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3823,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1156,(R Z5058 u91 91),Z1156,Z1156⟩,⟨(R u121 Z2121 121),Z7029,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2885 u64 64),Z7727,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4112 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1394,(R Z5473 u91 91),Z1394,Z1394⟩,⟨Z2313,(R (R Z7162 u64 64) u74 74),Z2313,Z2313⟩,Z3084⟩,⟨⟨(R u78 Z635 78),Z4486,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u106 Z1740 106),(R Z6312 u94 94),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2478 u64 64),Z7409,(R Z2478 u64 64),(R Z2478 u64 64)⟩,(R u96 Z3309 96)⟩,⟨⟨(R u4 Z987 4),(R (R Z4925 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1948,(R Z6792 u64 64),Z1948,Z1948⟩,⟨Z2717,Z7582,Z2717,Z2717⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3866,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,Z5134,Z1182,Z1182⟩,⟨Z2194,(R Z7056 u74 74),Z2194,Z2194⟩,⟨Z2907,(R (R Z7762 u64 64) u94 94),Z2907,Z2907⟩⟩,⟨⟨(R u1 Z402 1),Z4164,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1484,Z5530,Z1484,Z1484⟩,⟨Z2350,Z7197,Z2350,Z2350⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4606,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u103 Z1802 103),(R Z6492 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2503,Z7439,Z2503,Z2503⟩,Z3373⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2004 103),Z6853,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2743 117),(R Z7631 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1043 53),(R (R Z4971 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2010 103),(R Z6877 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2751 117),Z7640,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3876,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1192,Z5160,Z1192,Z1192⟩,⟨Z2210,(R Z7069 u74 74),Z2210,Z2210⟩,⟨(R u57 Z2914 57),(R (R Z7768 u64 64) u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4186,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1497 u94 94),Z5559,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z7214 u64 64),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z799 78),Z4616,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1818,(R Z6529 u64 64),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7447 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,(R (R Z5022 u15 15) u79 79),Z1093,Z1093⟩,⟨Z2042,Z6934,Z2042,Z2042⟩,⟨(R u117 Z2787 117),Z7675,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z228,(R (R Z4056 u15 15) u79 79),Z228,Z228⟩,⟨(R u96 Z1226 96),(R Z5214 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2239,(R Z7096 u74 74),Z2239,Z2239⟩,⟨(R u121 Z2944 121),Z7833,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4322 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5807,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2404,Z7261,Z2404,Z2404⟩,(R Z3235 u64 64)⟩,⟨⟨(R u114 Z897 114),Z4670,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u68 Z1859 68),Z6584,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2649,Z7477,Z2649,Z2649⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3784,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1130,(R (R Z5041 u15 15) u79 79),Z1130,Z1130⟩,⟨Z2076,(R Z6992 u94 94),Z2076,Z2076⟩,⟨(R u117 Z2845 117),Z7706,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4091 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u26 Z1311 26),Z5289,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2278,(R (R Z7131 u74 74) u94 94),Z2278,Z2278⟩,(R u121 Z3026 121)⟩,⟨⟨Z618,Z4396,Z618,Z618⟩,⟨(R u1 Z1663 1),(R Z6193 u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2456,Z7350,Z2456,Z2456⟩,Z3295⟩,⟨⟨(R Z967 u91 91),(R (R Z4909 u15 15) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1914 117),(R Z6708 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u114 Z2696 114),(R Z7528 u94 94),(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3830,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1165,(R Z5088 u91 91),Z1165,Z1165⟩,⟨(R u106 Z2163 106),(R Z7036 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2896,(R Z7735 u94 94),Z2896,Z2896⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4117 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u26 Z1409 26),(R Z5479 u91 91),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2321,(R Z7170 u74 74),Z2321,Z2321⟩,Z3095⟩,⟨⟨(R u78 Z693 78),Z4502,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z6336,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨Z2486,Z7421,Z2486,Z2486⟩,Z3323⟩,⟨⟨(R u68 Z1004 68),(R (R Z4933 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1962,(R Z6817 u64 64),Z1962,Z1962⟩,⟨(R u53 Z2726 53),(R Z7593 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1059 117),(R (R Z4976 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2014 103),(R Z6886 u74 74),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2756 53),(R Z7644 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3880,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1207 u32 32),Z5165,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2220,(R Z7076 u74 74),Z2220,Z2220⟩,⟨(R u57 Z2920 57),Z7787,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z503,Z4221,Z503,Z503⟩,⟨(R u26 Z1507 26),Z5570,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7226 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,(R Z3180 u64 64)⟩,⟨⟨Z811,Z4624,Z811,Z811⟩,⟨(R u4 Z1828 4),(R Z6541 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 Z2602 114),(R (R Z7452 u64 64) u94 94),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R (R Z5027 u15 15) u79 79),Z1105,Z1105⟩,⟨(R Z2052 u39 39),Z6944,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2807 53),Z7682,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z256 78),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5221 u91 91),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2247,(R Z7110 u74 74),Z2247,Z2247⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z7839 u64 64),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4338 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1640 96),Z5852,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u103 Z2429 103),Z7279,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3244⟩,⟨⟨Z922,Z4714,Z922,Z922⟩,⟨(R u68 Z1864 68),(R Z6600 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2662 u113 113),(R Z7482 u64 64),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3794,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1137,(R (R Z5050 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u57 Z2097 57),Z7005,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2859,(R Z7717 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4102 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1346,Z5305,Z1346,Z1346⟩,⟨(R u106 Z2282 106),(R (R Z7144 u64 64) u74 74),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4417,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u65 Z1698 65),Z6272,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,(R Z7369 u64 64),Z2463,Z2463⟩,(R u96 Z3299 96)⟩,⟨⟨(R u4 Z973 4),(R (R Z4916 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1931,(R Z6734 u74 74),Z1931,Z1931⟩,⟨(R u114 Z2703 114),(R Z7556 u64 64),(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3839,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1173,Z5107,Z1173,Z1173⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R Z7043 u74 74) u94 94),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨Z2900,(R (R Z7753 u64 64) u94 94),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z378 68),Z4142,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1439 96),(R Z5493 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2336,Z7182,Z2336,Z2336⟩,(R Z3099 u122 122)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4510,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1787 u39 39),(R Z6361 u94 94),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2491,Z7428,Z2491,Z2491⟩,Z3351⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1969,Z6831,Z1969,Z1969⟩,⟨(R u53 Z2732 53),Z7602,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3721,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),(R (R Z4994 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2023 103),(R Z6893 u74 74),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2763 53),Z7656,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3884,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1212,Z5174,Z1212,Z1212⟩,⟨Z2225,(R (R Z7081 u64 64) u74 74),Z2225,Z2225⟩,⟨(R u57 Z2927 57),(R Z7796 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4226,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1564,Z5584,Z1564,Z1564⟩,⟨(R u106 Z2386 106),Z7242,(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R Z3205 u122 122)⟩,⟨⟨(R u65 Z843 65),Z4638,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),(R Z6552 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7466,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3750,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1118,(R (R Z5032 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u103 Z2059 103),Z6967,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2819 53),(R Z7688 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4073 u15 15) u79 79),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1280 121),Z5251,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2264 u42 42),(R (R Z7117 u64 64) u74 74),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3002 57),(R Z7847 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4360 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1650 96),(R Z6061 u94 94),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u103 Z2435 103),(R Z7289 u64 64),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3256⟩,⟨⟨Z940,Z4724,Z940,Z940⟩,⟨(R u53 Z1888 53),(R Z6669 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2671,(R Z7488 u64 64),Z2671,Z2671⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3801,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1151,(R (R Z5054 u15 15) u79 79),Z1151,Z1151⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7023,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2881 u64 64),(R Z7722 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4107 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1363,(R Z5430 u91 91),Z1363,Z1363⟩,⟨Z2295,(R (R Z7151 u64 64) u74 74),Z2295,Z2295⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z632 78),Z4480,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1734 u42 42),Z6304,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2472,Z7399,Z2472,Z2472⟩,(R u96 Z3306 96)⟩,⟨⟨(R u4 Z982 4),(R (R Z4920 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1942,(R Z6763 u64 64),Z1942,Z1942⟩,⟨(R u114 Z2707 114),Z7576,(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3860,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1179,Z5114,Z1179,Z1179⟩,⟨Z2189,(R Z7049 u74 74),Z2189,Z2189⟩,⟨Z2904,(R (R Z7758 u64 64) u94 94),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z389 1),Z4158,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1469,(R Z5504 u91 91),Z1469,Z1469⟩,⟨Z2346,Z7191,Z2346,Z2346⟩,(R Z3104 u122 122)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4594,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1791 u39 39),(R Z6453 u94 94),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2500,(R Z7434 u94 94),Z2500,Z2500⟩,Z3357⟩,⟨⟨Z1018,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1018,Z1018⟩,⟨Z1974,(R Z6838 u64 64),Z1974,Z1974⟩,⟨(R u117 Z2739 117),(R Z7622 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R (R Z4999 u15 15) u79 79),Z1082,Z1082⟩,⟨(R u103 Z2027 103),Z6904,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2783 117),Z7665,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4050 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1218,Z5190,Z1218,Z1218⟩,⟨Z2235,(R Z7089 u74 74),Z2235,Z2235⟩,⟨(R u121 Z2937 121),(R Z7822 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4248,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1581 96),Z5707,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7248 u94 94),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3211⟩,⟨⟨(R u65 Z854 65),Z4646,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1851 68),(R Z6561 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2623,(R Z7473 u64 64),Z2623,Z2623⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3759,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1126 u94 94),(R (R Z5037 u15 15) u79 79),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2065 103),(R Z6981 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7699,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4086 u15 15) u79 79),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u26 Z1300 26),Z5280,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u106 Z2270 106),(R Z7125 u74 74),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3012 57),(R Z7852 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4376,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z6148 u74 74),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u103 Z2444 103),(R Z7306 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3260⟩,⟨⟨Z950,Z4732,Z950,Z950⟩,⟨(R u117 Z1907 117),(R Z6688 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2690 u50 50),Z7513,(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3826,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1158,Z5059,Z1158,Z1158⟩,⟨(R u121 Z2123 121),(R Z7030 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2892,(R Z7729 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4113 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u26 Z1397 26),(R Z5474 u91 91),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2316,(R Z7164 u74 74),Z2316,Z2316⟩,Z3085⟩,⟨⟨(R Z651 u79 79),Z4488,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u106 Z1743 106),Z6320,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2479 u64 64),Z7411,(R Z2479 u64 64),(R Z2479 u64 64)⟩,(R u96 Z3310 96)⟩,⟨⟨(R u4 Z989 4),(R (R Z4928 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1949,Z6798,Z1949,Z1949⟩,⟨(R u53 Z2721 53),Z7584,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3868,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1183,Z5136,Z1183,Z1183⟩,⟨Z2196,(R Z7062 u74 74),Z2196,Z2196⟩,⟨Z2908,(R Z7763 u94 94),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z404 1),Z4174,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1485,Z5551,Z1485,Z1485⟩,⟨Z2351,Z7200,Z2351,Z2351⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4608,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u103 Z1803 103),(R Z6493 u94 94),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2504,Z7441,Z2504,Z2504⟩,Z3375⟩,⟨⟨(R u53 Z1036 53),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2005 103),(R Z6855 u64 64),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2744 117),(R Z7632 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1053 117),(R (R Z4972 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2011 103),(R Z6880 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7641,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z175,Z3877,Z175,Z175⟩,⟨Z1195,Z5161,Z1195,Z1195⟩,⟨Z2212,(R Z7070 u74 74),Z2212,Z2212⟩,⟨(R u57 Z2916 57),(R Z7781 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4206,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1498 u94 94),Z5562,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u106 Z2375 106),(R Z7217 u94 94),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3158⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4618,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1822 4),(R Z6532 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7448 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1098,(R (R Z5024 u15 15) u79 79),Z1098,Z1098⟩,⟨Z2044,Z6935,Z2044,Z2044⟩,⟨(R u117 Z2788 117),Z7676,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4061 u15 15) u79 79) u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1228 96),(R Z5215 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2240,(R Z7098 u74 74),Z2240,Z2240⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),Z7834,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4324 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1637 96),Z5809,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2407,Z7262,Z2407,Z2407⟩,Z3237⟩,⟨⟨(R u114 Z903 114),Z4672,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u68 Z1860 68),Z6588,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2659,(R Z7478 u64 64),Z2659,Z2659⟩,Z3441⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3787,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1132,(R (R Z5047 u15 15) u79 79),Z1132,Z1132⟩,⟨Z2082,(R Z6995 u94 94),Z2082,Z2082⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7708,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z334,(R (R Z4092 u15 15) u79 79),Z334,Z334⟩,⟨(R u26 Z1312 26),Z5290,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u106 Z2279 106),(R (R Z7134 u74 74) u94 94),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u121 Z3027 121)⟩,⟨⟨Z619,Z4410,Z619,Z619⟩,⟨(R u1 Z1672 1),Z6212,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2458,(R Z7352 u64 64),Z2458,Z2458⟩,Z3296⟩,⟨⟨(R Z968 u91 91),(R (R Z4912 u15 15) u79 79),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1917 117),Z6716,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2697,(R (R Z7530 u64 64) u94 94),Z2697,Z2697⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3833,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1167,(R Z5095 u91 91),Z1167,Z1167⟩,⟨(R u106 Z2164 106),(R Z7038 u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2897,(R Z7738 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4118 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u26 Z1410 26),(R Z5481 u91 91),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2322,(R (R Z7171 u64 64) u74 74),Z2322,Z2322⟩,Z3096⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z4504,(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z6340,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨Z2487,(R Z7422 u64 64),Z2487,Z2487⟩,Z3331⟩,⟨⟨(R u68 Z1006 68),(R (R Z4934 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,(R Z6819 u94 94),Z1963,Z1963⟩,⟨(R u53 Z2728 53),(R (R Z7596 u64 64) u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1062 117),(R (R Z4977 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2018 103),(R Z6888 u74 74),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2757 53),(R Z7648 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z188 1),Z3881,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R Z1208 u32 32),Z5168,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2221,(R Z7077 u74 74),Z2221,Z2221⟩,⟨(R u57 Z2921 57),(R Z7790 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4222,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1509,Z5571,Z1509,Z1509⟩,⟨(R u78 Z2383 78),(R Z7228 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u1 Z814 1),Z4632,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1831 4),(R Z6545 u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 Z2605 114),Z7457,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R (R Z5028 u15 15) u79 79),Z1108,Z1108⟩,⟨(R Z2053 u39 39),(R Z6945 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2808 53),(R Z7684 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4065 u15 15) u79 79),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5228,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2248,(R Z7112 u74 74),Z2248,Z2248⟩,⟨Z2999,(R Z7841 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z563 4),(R Z4340 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1641 96),(R Z5914 u94 94),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2430,(R Z7282 u64 64),Z2430,Z2430⟩,Z3245⟩,⟨⟨Z926,Z4716,Z926,Z926⟩,⟨Z1865,Z6656,Z1865,Z1865⟩,⟨(R Z2663 u113 113),Z7483,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3797,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1141,(R (R Z5051 u15 15) u79 79),Z1141,Z1141⟩,⟨(R u57 Z2100 57),(R Z7008 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2875,Z7718,Z2875,Z2875⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4104 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1347,Z5312,Z1347,Z1347⟩,⟨(R u106 Z2284 106),(R Z7146 u74 74),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4418,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u65 Z1700 65),Z6276,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2465,(R Z7387 u64 64),Z2465,Z2465⟩,(R u96 Z3300 96)⟩,⟨⟨(R u4 Z976 4),(R (R Z4917 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1935,(R Z6745 u74 74),Z1935,Z1935⟩,⟨(R u114 Z2704 114),(R Z7566 u64 64),(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3854,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1176,Z5108,Z1176,Z1176⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z7044 u74 74),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨Z2901,(R Z7754 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z379 68),Z4144,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5500 u91 91),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2342,(R Z7187 u64 64),Z2342,Z2342⟩,(R Z3100 u122 122)⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),Z4512,(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨(R Z1788 u39 39),(R Z6409 u94 94),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2497,Z7430,Z2497,Z2497⟩,Z3352⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1971,Z6833,Z1971,Z1971⟩,⟨(R u53 Z2735 53),(R Z7604 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),(R (R Z4995 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2024 103),(R Z6895 u74 74),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7657,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3885,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1213 96),Z5176,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2230,(R Z7082 u74 74),Z2230,Z2230⟩,⟨(R u57 Z2928 57),(R Z7807 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4238,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1566,Z5586,Z1566,Z1566⟩,⟨(R u106 (R u78 Z2387 78) 106),Z7244,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u65 Z845 65),Z4640,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),(R Z6553 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7468,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3754,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1121,(R (R Z5033 u15 15) u79 79),Z1121,Z1121⟩,⟨(R u103 Z2061 103),(R Z6970 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2821 53),(R Z7691 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4075 u15 15) u79 79),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5256,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2266 u42 42),(R Z7119 u74 74),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3003 57),(R Z7848 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4362 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1651 96),(R Z6100 u64 64),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u103 Z2438 103),(R Z7291 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3257⟩,⟨⟨Z941,Z4726,Z941,Z941⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6672 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2683,(R Z7500 u64 64),Z2683,Z2683⟩,Z3475⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3803,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1153,(R (R Z5055 u15 15) u79 79),Z1153,Z1153⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7024,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2883 u64 64),Z7724,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4108 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1364,(R Z5451 u91 91),Z1364,Z1364⟩,⟨Z2299,(R Z7160 u74 74),Z2299,Z2299⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z633 78),Z4482,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1736 u42 42) u50 50),Z6308,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R Z2475 u64 64),Z7400,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3307⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4922 u15 15) u79 79) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1945,(R Z6778 u64 64),Z1945,Z1945⟩,⟨Z2709,(R Z7577 u64 64),Z2709,Z2709⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3861,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1180,Z5130,Z1180,Z1180⟩,⟨Z2191,(R Z7050 u74 74),Z2191,Z2191⟩,⟨Z2905,(R Z7759 u94 94),Z2905,Z2905⟩⟩,⟨⟨(R u1 Z392 1),Z4160,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1472,(R Z5506 u91 91),Z1472,Z1472⟩,⟨Z2347,Z7193,Z2347,Z2347⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4596,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u103 Z1796 103),Z6472,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2501,Z7435,Z2501,Z2501⟩,Z3359⟩,⟨⟨Z1023,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1023,Z1023⟩,⟨Z1975,(R Z6845 u94 94),Z1975,Z1975⟩,⟨(R u117 Z2740 117),(R Z7626 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1087,(R (R Z5000 u15 15) u79 79),Z1087,Z1087⟩,⟨(R u103 Z2028 103),Z6915,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7666 u64 64),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4052 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1219 96),Z5192,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2236,(R Z7093 u74 74),Z2236,Z2236⟩,⟨(R u121 Z2938 121),(R Z7826 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z546,Z4250,Z546,Z546⟩,⟨(R u96 Z1583 96),Z5791,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u78 Z2394 78),(R Z7254 u94 94),(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R Z3232 u64 64)⟩,⟨⟨Z864,Z4648,Z864,Z864⟩,⟨(R u68 Z1853 68),(R (R Z6565 u64 64) u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2634,Z7474,Z2634,Z2634⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3761,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1127 u94 94),(R (R Z5038 u15 15) u79 79),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2066 103),Z6988,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2836 117),Z7701,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4087 u15 15) u79 79),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u26 Z1302 26),Z5283,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u106 Z2271 106),(R Z7126 u74 74),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z592 68),Z4386,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z6160 u74 74),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R Z2450 u79 79),(R Z7331 u64 64),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3261⟩,⟨⟨Z956,(R (R Z4904 u15 15) u79 79),Z956,Z956⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6692,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u114 Z2693 114),Z7516,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3827,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1160,Z5064,Z1160,Z1160⟩,⟨(R u121 Z2125 121),Z7031,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2893,Z7730,Z2893,Z2893⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4114 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u26 Z1398 26),(R Z5476 u91 91),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2318,(R (R Z7166 u64 64) u74 74),Z2318,Z2318⟩,Z3086⟩,⟨⟨(R u78 Z680 78),Z4496,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u114 Z1744 114),Z6328,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2481,Z7412,Z2481,Z2481⟩,Z3311⟩,⟨⟨(R u4 Z990 4),(R (R Z4929 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1954,Z6799,Z1954,Z1954⟩,⟨(R u53 Z2722 53),Z7586,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3873,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1185,Z5137,Z1185,Z1185⟩,⟨Z2198,(R Z7065 u74 74),Z2198,Z2198⟩,⟨Z2909,(R (R Z7765 u64 64) u94 94),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z424 65),Z4178,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,Z5552,Z1490,Z1490⟩,⟨Z2356,(R Z7201 u64 64),Z2356,Z2356⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4610,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1805,Z6512,Z1805,Z1805⟩,⟨Z2505,Z7442,Z2505,Z2505⟩,Z3376⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2007 103),(R Z6862 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2745 117),(R Z7633 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28671 ok28671)
