import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s37036 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457327) (lf 8191291198819703324692) (lf 90117)) (node (lf 1351717) (lf 1035951068523839584) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 1135030259721961526) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 138001997414448) (lf 1892455) (lf 1892455))) (node (node (lf 1646745) (lf 3342685) (lf 846761396502233114) (lf 1646745)) (node (lf 12550791339) (lf 123151745204252) (lf 12550791339) (lf 12550791339)) (node (lf 1728707) (lf 9150593984532266614870) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 639588116121894924) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 117656804573212) (lf 846767993437683750) (lf 12013707411)) (node (lf 103916265447603) (lf 1008900880974069804) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691900407449987498008) (lf 1022398488803180558) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 7986798679) (lf 999876089398935564) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073868939) (lf 9060335670) (lf 999900278654746680) (lf 120409073868939)) (node (lf 68723570860085) (lf 9371954891426951331886) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321435) (lf 137999044558874) (lf 15101321435) (lf 15101321435)) (node (lf 3195139) (lf 990869989521604622) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1138823) (lf 3178809) (lf 8191102048734865047574) (lf 1138823)) (node (lf 8412490009117514285188) (lf 1144039658738401380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302214723) (lf 9298122885732774887482) (lf 5302214723) (lf 5302214723)) (node (lf 66527500755045) (lf 1022439173552586808) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624369291) (lf 3506535) (lf 846764694902800416) (lf 13624369291)) (node (lf 95119165653132) (lf 981902372551442460) (lf 95119165653132) (lf 95119165653132)) (node (lf 16443449493) (lf 9371954915616207143002) (lf 16443449493) (lf 16443449493)) (node (lf 958515) (lf 8117234002149041668108) (lf 958515) (lf 958515))) (node (node (lf 12147925139) (lf 783720902222528556) (lf 882796790993633318) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 9150593961442522431532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930329) (lf 1130522263255973902) (lf 136904298930329) (lf 136904298930329)) (node (lf 66527500640313) (lf 7305586271203111387150) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129505521677) (lf 139647037456438) (lf 1044938474622795836) (lf 51129505521677)) (node (lf 1135011022429913260) (lf 9297996781644673400884) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690018337) (lf 137999447212064) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244301) (lf 693635709696950292) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3260741) (lf 846759197478977558) (lf 1220741)) (node (lf 1035920284480454790) (lf 837764092583575580) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 120960239354052) (lf 9298276008120105762874) (lf 120960239354052) (lf 120960239354052)) (node (lf 16712016041) (lf 138003473989694) (lf 16712016041) (lf 16712016041))) (node (node (lf 81605370723237347941498886) (lf 3252619) (lf 990879885126254624) (lf 81605370723237347941498886)) (node (lf 1071952929991475342) (lf 1117018059967332380) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 52232641470487) (lf 9298276029010826690656) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056419) (lf 8117261023746805940236) (lf 2056419) (lf 2056419))) (node (node (lf 2214797335) (lf 837765197128482862) (lf 1044936275599491120) (lf 2214797335)) (node (lf 66524279136281) (lf 9150395804158429397038) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610245001371) (lf 1022431474555158548) (lf 122610245001371) (lf 122610245001371)) (node (lf 1024123) (lf 8560009904213916385294) (lf 1024123) (lf 1024123))) (node (node (lf 14966546583) (lf 1144016568860000314) (lf 1044957166320730174) (lf 14966546583)) (node (lf 13624729795) (lf 9150593965840568942644) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 1022424878559035428) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211543) (lf 8117288049742616723476) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598041) (lf 3342673) (lf 6125057707475405668378) (lf 598041)) (node (lf 15637749927) (lf 1135002771930857500) (lf 15637749927) (lf 15637749927)) (node (lf 1513262256791076936) (lf 1135030259721961550) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1958059) (lf 1022435876628267088) (lf 1958059) (lf 1958059))) (node (node (lf 5436088337) (lf 3408255) (lf 936838887815643172) (lf 5436088337)) (node (lf 3959840787) (lf 6862999537914772619308) (lf 3959840787) (lf 3959840787)) (node (lf 122609976631447) (lf 1022405085738827788) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040053) (lf 6936723446222775697420) (lf 2040053) (lf 2040053))) (node (node (lf 12416458905) (lf 1144009971319816199) (lf 891820483057057840) (lf 12416458905)) (node (lf 94905178124558541550665770) (lf 1116988373153202222) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843421) (lf 1022424877619511318) (lf 1843421) (lf 1843421)) (node (lf 139104999932092) (lf 891790796242944014) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 10625756950164750401552) (lf 1135024762163740679) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98531217821732469624815622) (lf 123151745400886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892579) (lf 1022425978204897318) (lf 1892579) (lf 1892579)) (node (lf 3326241) (lf 999880487445331988) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 8117261029244364079126) (lf 155655)) (node (lf 55528894341157) (lf 1117015860944044039) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 1135033558256894006) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563297027211302) (lf 124809334456368) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1006739467) (lf 3473761) (lf 936833390257618970) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 102259816349724) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134419) (lf 9298185951520720978006) (lf 14430134419) (lf 14430134419)) (node (lf 17114718439) (lf 8117206980551277395980) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 126452897726492) (lf 990883183661023270) (lf 14161207443)) (node (lf 103915996995733) (lf 1144008871808450604) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272279) (lf 1022405085873045518) (lf 15101272279) (lf 15101272279)) (node (lf 16712130791) (lf 6124985643284297842702) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477275) (lf 119855827861558) (lf 7969885253729721565240) (lf 33537319477275)) (node (lf 33538661785629) (lf 9150620984139798331438) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699612375) (lf 1022435873004388378) (lf 140202699612375) (lf 140202699612375)) (node (lf 3482023) (lf 8191246159524894654478) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3309881) (lf 82467533226006) (lf 1204363)) (node (lf 1368103) (lf 1144040758115811430) (lf 1368103) (lf 1368103)) (node (lf 1663115) (lf 9298140900131284402234) (lf 1663115) (lf 1663115)) (node (lf 15638257893) (lf 1022424880169648188) (lf 15638257893) (lf 15638257893))) (node (node (lf 24740957921293) (lf 3391851) (lf 999887084515098656) (lf 24740957921293)) (node (lf 1433647) (lf 1135024762163740700) (lf 1433647) (lf 1433647)) (node (lf 1098999269854691524) (lf 9298194960918998990938) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 811059) (lf 5903633720499123699724) (lf 811059) (lf 811059))) (node (node (lf 10256632912558071889926) (lf 963864887183458348) (lf 990883183661137958) (lf 10256632912558071889926)) (node (lf 34638441930775) (lf 9150611975841031946284) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133398278171) (lf 1044959917650018318) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775325369) (lf 693632411162066958) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51131384569877) (lf 981886982408585274) (lf 891820483057057854) (lf 51131384569877)) (node (lf 69823216672815) (lf 1135006070466002996) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332555800657) (lf 1022435873407041568) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211535) (lf 7674539170375017906196) (lf 3211535) (lf 3211535)))) (node (node (node (lf 122887) (lf 3211591) (lf 990874387568115734) (lf 122887)) (node (lf 2751782949) (lf 1135001672419213340) (lf 2751782949) (lf 2751782949)) (node (lf 120960239304844) (lf 1008923970718318670) (lf 120960239304844) (lf 120960239304844)) (node (lf 893003) (lf 1022425980218163268) (lf 893003) (lf 893003))) (node (node (lf 11745239183) (lf 3449251) (lf 8117504229121800667168) (lf 11745239183)) (node (lf 26941189365801) (lf 1135033558256893980) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215151126) (lf 9371981942711529554020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 720652909414711308) (lf 1859763) (lf 1859763))) (node (node (lf 3825410069) (lf 981880385338818606) (lf 936852081955274800) (lf 3825410069)) (node (lf 11511308765289750265880) (lf 1008901980485500974) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224362949183415074970) (lf 1044959918052671508) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072827) (lf 747675606690611214) (lf 2072827) (lf 2072827))) (node (node (lf 122056529363094) (lf 123154362794062) (lf 8191345279398627213400) (lf 122056529363094)) (node (lf 1459205866317692932) (lf 9371972909123995729972) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 123710025113761) (lf 1022438072698765348) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326231) (lf 738671706910261268) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187975) (lf 3178841) (lf 6936723453919357091866) (lf 1187975)) (node (lf 1044936279962468516) (lf 98961281417244) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1513262256791027728) (lf 1117019159478976590) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2056363) (lf 1022438076188426328) (lf 2056363) (lf 2056363))) (node (node (lf 14026940559) (lf 3539327) (lf 828752495550857252) (lf 14026940559)) (node (lf 12550824099) (lf 9371756731943835041836) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 1022418279878557708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549813) (lf 76969975087116) (lf 16980549813) (lf 16980549813))) (node (node (lf 32437539397651) (lf 1008905281503756340) (lf 972886377069330480) (lf 32437539397651)) (node (lf 94905178124557991190806554) (lf 8265105211006091182126) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690034775) (lf 1022435872735952918) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523604031) (lf 1044913185855242254) (lf 8523604031) (lf 8523604031))) (node (node (lf 15100813457) (lf 1144031962157006934) (lf 15100813457) (lf 15100813457)) (node (lf 963880284776317062) (lf 1008923970718318646) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 57731139018789) (lf 1130522264866586662) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 8191183112428646236180) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3424565) (lf 6125057705276382412822) (lf 548875)) (node (lf 99517145063587) (lf 1144037459580928096) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027399365) (lf 1144052852273938486) (lf 14027399365) (lf 14027399365)) (node (lf 128108608413863) (lf 1022420481854636088) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9597722763) (lf 3391845) (lf 6125057710773940551712) (lf 9597722763)) (node (lf 33538393350157) (lf 1135009369000722460) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564352197) (lf 9371981935014948159574) (lf 14564352197) (lf 14564352197)) (node (lf 15973810384) (lf 5903624713299868942348) (lf 15973810384) (lf 15973810384))) (node (node (lf 1220629) (lf 138546786828293) (lf 828753595062485030) (lf 1220629)) (node (lf 101716973625493) (lf 9298122878036193493036) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930391) (lf 124804099604494) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781975) (lf 7969660050658608447502) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237069845) (lf 125353386082358) (lf 8191345261806441168952) (lf 51129237069845)) (node (lf 12685107381) (lf 9372062977818008420398) (lf 12685107381) (lf 12685107381)) (node (lf 1144037465621479638) (lf 1044959918455324698) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178761) (lf 8560289127390813863950) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3473723) (lf 999881586956959766) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1144050653250650117) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027415693) (lf 9150593969139103825978) (lf 14027415693) (lf 14027415693)) (node (lf 15638257833) (lf 1022439173821022268) (lf 15638257833) (lf 15638257833))) (node (node (lf 9887652997286160605188) (lf 3285391) (lf 7231970441589584003104) (lf 9887652997286160605188)) (node (lf 34637904994319) (lf 1117012562409111580) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098999269451923604) (lf 9372081016405773746266) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2056437) (lf 8191029985643268849676) (lf 2056437) (lf 2056437))) (node (node (lf 10256777044238822162438) (lf 1035922481221517356) (lf 846777889042399280) (lf 10256777044238822162438)) (node (lf 93696104730989123407855654) (lf 9298194935630231552044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357895706) (lf 1022407285298987028) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136904835801273) (lf 6051252710184853962766) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85837127663781805736230924) (lf 1026922978682372154) (lf 990900775847247934) (lf 85837127663781805736230924)) (node (lf 1540280) (lf 9298122882434240004148) (lf 1540280) (lf 1540280)) (node (lf 53332555735073) (lf 1044959918857977888) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326223) (lf 8559982885914686996500) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1171591) (lf 3408207) (lf 720660605996105754) (lf 1171591)) (node (lf 3288670245) (lf 837765192095219740) (lf 3288670245) (lf 3288670245)) (node (lf 52232104534087) (lf 1135024762163740750) (lf 52232104534087) (lf 52232104534087)) (node (lf 909355) (lf 1022439174357893188) (lf 909355) (lf 909355))) (node (node (lf 1140973581) (lf 3391869) (lf 8191345248612301635616) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 1144052852273938460) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748119) (lf 9298276032309361573990) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389599349) (lf 7969714092754625363980) (lf 8389599349) (lf 8389599349))) (node (node (lf 5973155865) (lf 1026916381612605486) (lf 1044938474622779440) (lf 5973155865)) (node (lf 16711622837) (lf 8264979110216524578862) (lf 16711622837) (lf 16711622837)) (node (lf 53332555816989) (lf 1022408384944848918) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 7674593210272011567118) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 139647037456462) (lf 1318945) (lf 1318945)) (node (lf 15369543875) (lf 9298276004821570879540) (lf 15369543875) (lf 15369543875)) (node (lf 1013431976714764448) (lf 137999849750566) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375389) (lf 747678906165018644) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1187973) (lf 3293529) (lf 828746997589999642) (lf 1187973)) (node (lf 3959808043) (lf 1026919677798285340) (lf 3959808043) (lf 3959808043)) (node (lf 1712273) (lf 1144050653250650190) (lf 1712273) (lf 1712273)) (node (lf 7315693613) (lf 1130525567025397852) (lf 7315693613) (lf 7315693613))) (node (node (lf 936836693155233932) (lf 94567060045852) (lf 8191201135623248773156) (lf 936836693155233932)) (node (lf 33538930286629) (lf 1116987273641377836) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 1022424876948422668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 1044912086343614476) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 1035926879268028468) (lf 990910671452045360) (lf 50031738724379)) (node (lf 1126003273486450858) (lf 8265123225404600696878) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 69825498701911) (lf 1044959918186889238) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204511772894) (lf 7674674275065304383502) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1335331) (lf 1035947770123173978) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 1144031961552699446) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 134705812644005) (lf 1044959919260631078) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260711) (lf 936830091722735636) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 8191093041535610290198) (lf 1138821)) (node (lf 125905692598437) (lf 1117018060839911524) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638077641) (lf 1135009369000886330) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 1022425979412856888) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403045515) (lf 3359079) (lf 747685502295261216) (lf 10403045515)) (node (lf 95119232770189) (lf 123151745400860) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443482329) (lf 8412724223781565628506) (lf 16443482329) (lf 16443482329)) (node (lf 1900752) (lf 6789068428839538032652) (lf 1900752) (lf 1900752))) (node (node (lf 10182836929063844724740) (lf 139646903238684) (lf 8560118003799113007142) (lf 10182836929063844724740)) (node (lf 6936804533563976614036) (lf 9150566939844758159404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272217) (lf 1022424877082640398) (lf 15101272217) (lf 15101272217)) (node (lf 66528306077785) (lf 6124994650483552600078) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 18143888187405) (lf 136348502523958) (lf 891816085010497596) (lf 18143888187405)) (node (lf 12685058221) (lf 1135006070465806388) (lf 12685058221) (lf 12685058221)) (node (lf 6510338141) (lf 1022418281220735008) (lf 6510338141) (lf 6510338141)) (node (lf 3293449) (lf 7969669061156398088212) (lf 3293449) (lf 3293449)))) (node (node (node (lf 172037) (lf 3350935) (lf 7674674279463350894614) (lf 172037)) (node (lf 127005338443943) (lf 1144052852877934716) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832771269) (lf 9371972912422530613306) (lf 14832771269) (lf 14832771269)) (node (lf 15638241481) (lf 124808529051710) (lf 15638241481) (lf 15638241481))) (node (node (lf 774698310208405636) (lf 3424627) (lf 8117414157129253093408) (lf 774698310208405636)) (node (lf 96218744414351) (lf 1035951066443415580) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232775721031) (lf 9371972933313251541088) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056439) (lf 6789095450437302304780) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 1144008872278605868) (lf 936849882931986480) (lf 14429642899)) (node (lf 1515577) (lf 9372080991117006307372) (lf 1515577) (lf 1515577)) (node (lf 122610379350219) (lf 1022420479438716948) (lf 122610379350219) (lf 122610379350219)) (node (lf 9187586568371679461560) (lf 720654009865863182) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805764239) (lf 1116994971229945914) (lf 999913472794427454) (lf 10805764239)) (node (lf 12617973920) (lf 9298140896832749518900) (lf 12617973920) (lf 12617973920)) (node (lf 6510288929) (lf 1022418281489170468) (lf 6510288929) (lf 6510288929)) (node (lf 3277077) (lf 6936696429023057936404) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204817) (lf 3178833) (lf 7969714100451206758426) (lf 204817)) (node (lf 7046832169) (lf 1008901980485435420) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644900102929465358) (lf 1135026961187029070) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 109412288176133264657432618) (lf 1022438074980466758) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731789) (lf 3506557) (lf 7305658340891777351716) (lf 2214731789)) (node (lf 3691421747) (lf 8412499018511429255212) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 1022395190134030348) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 6125057699778824273932) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 1135002772535476270) (lf 118753161887792) (lf 14563877015)) (node (lf 16711622809) (lf 9371783754641110941742) (lf 16711622809) (lf 16711622809)) (node (lf 15101305051) (lf 1022418280549646358) (lf 15101305051) (lf 15101305051)) (node (lf 8389369917) (lf 828740400520232974) (lf 8389369917) (lf 8389369917))) (node (node (lf 10625756950164750401552) (lf 1035945571099918422) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1630279) (lf 1116994970222805046) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 1130506871703568422) (lf 1859683) (lf 1859683)) (node (lf 3211553) (lf 81368021598228) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1253521) (lf 3440987) (lf 999883785980215322) (lf 1253521)) (node (lf 11611234467) (lf 1144013269854748700) (lf 11611234467) (lf 11611234467)) (node (lf 6107619411) (lf 9298140915524447191126) (lf 6107619411) (lf 6107619411)) (node (lf 7449927759) (lf 5534662810227242549260) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 8925921308) (lf 999889283538468900) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 8412553061706957799468) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348761) (lf 1022438071088152588) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147447) (lf 846753699920838668) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 1144013269854748677) (lf 891813885987242040) (lf 14698111123)) (node (lf 1126002723126591642) (lf 8412724199592309817390) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825364451407) (lf 124804904910874) (lf 69825364451407) (lf 69825364451407)) (node (lf 8523849825) (lf 846754799432466446) (lf 8523849825) (lf 8523849825))) (node (node (lf 12013838499) (lf 1144034161046044762) (lf 12013838499) (lf 12013838499)) (node (lf 5973286983) (lf 1144034160575987766) (lf 5973286983) (lf 5973286983)) (node (lf 1099005867797004452) (lf 15234220080) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3457325) (lf 7305793440084505690132) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 8191345242015231868948) (lf 155653)) (node (lf 29140078338083) (lf 1035951068658057312) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973352521) (lf 1144037459110920246) (lf 5973352521) (lf 5973352521)) (node (lf 57731273252903) (lf 124808529051696) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1646761) (lf 3318163) (lf 7674692296060883664922) (lf 1646761)) (node (lf 11745452171) (lf 136347495350300) (lf 11745452171) (lf 11745452171)) (node (lf 1728659) (lf 9298167937122211463254) (lf 1728659) (lf 1728659)) (node (lf 1958119) (lf 6789041407241773760524) (lf 1958119) (lf 1958119))) (node (node (lf 14161191059) (lf 123154362794012) (lf 91263626248230) (lf 14161191059)) (node (lf 101716973740197) (lf 1026915279751987244) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691900403601495359512) (lf 1022399588314824718) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986798647) (lf 8191345237617185357836) (lf 7986798647) (lf 7986798647))) (node (node (lf 981886983751221386) (lf 117656670355510) (lf 1044936275599540280) (lf 981886983751221386)) (node (lf 33539064438813) (lf 9150611976940543574062) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862871) (lf 1022424877887946778) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227907) (lf 999877188910563342) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204359) (lf 3211577) (lf 8560036930209727168534) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1117019160351539302) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 9371909862027747311674) (lf 6107553867) (lf 6107553867)) (node (lf 57731273498697) (lf 1130525564609478712) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7453250302387237781643) (lf 3539303) (lf 87965091364896) (lf 7453250302387237781643)) (node (lf 103365704237196) (lf 1008923970718318620) (lf 103365704237196) (lf 103365704237196)) (node (lf 16443482309) (lf 9298185953719744233562) (lf 16443482309) (lf 16443482309)) (node (lf 974947) (lf 8191020978444014092300) (lf 974947) (lf 974947))) (node (node (lf 12147957909) (lf 810742499852582956) (lf 891803990382592038) (lf 12147957909)) (node (lf 9002857885867424645268) (lf 9298167914032467279916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9150593986187843141784) (lf 1022438071222370318) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 113643491687329514818043960) (lf 8117243010447808053262) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51131384602653) (lf 102263507501114) (lf 8117459208518689669180) (lf 51131384602653)) (node (lf 34638576148527) (lf 9371783757939645825076) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338129) (lf 1022424878290599968) (lf 6510338129) (lf 6510338129)) (node (lf 3260685) (lf 6789095454835348815892) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1351813) (lf 3293509) (lf 882787994900611094) (lf 1351813)) (node (lf 1035923583082487942) (lf 1008900880973791260) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114362766885004) (lf 9372062984415078187066) (lf 114362766885004) (lf 114362766885004)) (node (lf 9150634525732254580904) (lf 124809468690494) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9961593105863934074886) (lf 3375481) (lf 999887084515213344) (lf 9961593105863934074886)) (node (lf 130853629149326) (lf 1135032458745249820) (lf 130853629149326) (lf 130853629149326)) (node (lf 47834326425623) (lf 9372063005305799114848) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056403) (lf 8191048000041778364428) (lf 2056403) (lf 2056403))) (node (node (lf 3825410071) (lf 837765197262700590) (lf 103358254252080) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 9297969756748374245422) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029675210) (lf 1022435872601735188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1040507) (lf 6125057700878335901710) (lf 1040507) (lf 1040507))) (node (node (lf 14966546575) (lf 1144016568994218042) (lf 8560280150977884684358) (lf 14966546575)) (node (lf 14161600707) (lf 9298167918430513791028) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 1022425978070679588) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227927) (lf 8191075026037589147668) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598057) (lf 3424599) (lf 738675005445144602) (lf 598057)) (node (lf 12416524453) (lf 1144009971319816220) (lf 12416524453) (lf 12416524453)) (node (lf 12396644407632502259728) (lf 1144037459110920270) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859787) (lf 1022438075651555408) (lf 1859787) (lf 1859787))) (node (node (lf 5436219409) (lf 3441023) (lf 990882084149395492) (lf 5436219409)) (node (lf 12550840499) (lf 7896017206044386557996) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068487) (lf 1022407284762116108) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712114357) (lf 747674508118507532) (lf 16712114357) (lf 16712114357))) (node (node (lf 14563942553) (lf 1144009971924451374) (lf 972885277557686320) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 1135002771931119662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386013) (lf 1022425977131155478) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054572732) (lf 972855590743572494) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1319065) (lf 1135024762902249558) (lf 1319065) (lf 1319065)) (node (lf 98531217821735768226848774) (lf 136347495546934) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859779) (lf 1130512369261789222) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 1044916484390125588) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548871) (lf 3260721) (lf 720658406972850198) (lf 548871)) (node (lf 88253503491431971867082756) (lf 1117015861950873696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399367) (lf 1144040757645852726) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777095) (lf 124809468690480) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812045835) (lf 3490145) (lf 990876586591371290) (lf 1812045835)) (node (lf 1417261) (lf 981886979388424220) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 9371972927815693402198) (lf 14698569923) (lf 14698569923)) (node (lf 16040911023) (lf 8190993956846249820172) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 136347495137285) (lf 999890383049981990) (lf 12013756563)) (node (lf 99517816152213) (lf 8265105209906579554348) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384969) (lf 1022407284896333838) (lf 14564384969) (lf 14564384969)) (node (lf 16712130775) (lf 666610813397794830) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129505521691) (lf 123154228576310) (lf 8117459206319666413624) (lf 51129505521691)) (node (lf 68723570810925) (lf 9298194936729743179822) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967070935) (lf 1022438072027676698) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 8191291195521168441358) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3359035) (lf 882787994900496406) (lf 1335435)) (node (lf 56628540153895) (lf 1144040758250029158) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698504387) (lf 9371927876426256826426) (lf 14698504387) (lf 14698504387)) (node (lf 136904835916005) (lf 1022431477239513148) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 80999653353768227677749252) (lf 3441003) (lf 1044923081459892256) (lf 80999653353768227677749252)) (node (lf 26941189349391) (lf 1144031961552699420) (lf 26941189349391) (lf 26941189349391)) (node (lf 990910679371776148) (lf 9371981937213971415130) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 679987) (lf 675616913140924428) (lf 679987) (lf 679987))) (node (node (lf 10256777027746147745798) (lf 1008900883457245228) (lf 999890383050096678) (lf 10256777027746147745798)) (node (lf 31339772698647) (lf 9298185928430976794668) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909905995) (lf 1022399588717477908) (lf 52232909905995) (lf 52232909905995)) (node (lf 136905641238745) (lf 693632412101591054) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51131384569869) (lf 1008908580038639674) (lf 972885277557686334) (lf 51131384569869)) (node (lf 1432213954964668462) (lf 1144013269854961716) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 6510321753) (lf 1022438072430329888) (lf 6510321753) (lf 6510321753)) (node (lf 3244303) (lf 7969687075554907602964) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3227975) (lf 999881586957074454) (lf 188423)) (node (lf 3288670247) (lf 1144008871808172060) (lf 3288670247) (lf 3288670247)) (node (lf 52232238784583) (lf 1026938369496236110) (lf 52232238784583) (lf 52232238784583)) (node (lf 892971) (lf 1022431477776384068) (lf 892971) (lf 892971))) (node (node (lf 11745222795) (lf 3187075) (lf 8191291205416773091360) (lf 11745222795)) (node (lf 26941189365777) (lf 1144040757645852700) (lf 26941189365777) (lf 26941189365777)) (node (lf 103367511432038389123694614) (lf 9298276031209849946212) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1728691) (lf 6789122472035066576908) (lf 1728691) (lf 1728691))) (node (node (lf 5972893717) (lf 1008901982968873006) (lf 972880879511109680) (lf 5972893717)) (node (lf 11511308765289616048152) (lf 1026916379263418414) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956382669815962) (lf 1022401787874983958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089211) (lf 6789149494732342476814) (lf 2089211) (lf 2089211))) (node (node (lf 122056529363086) (lf 125353251864654) (lf 122056529363086) (lf 122056529363086)) (node (lf 11953940559313576148996) (lf 9150620987438333214772) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709890961569) (lf 1022439172210409508) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162395) (lf 7231862348601457147924) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253511) (lf 3211609) (lf 747682204699901978) (lf 1253511)) (node (lf 1400875) (lf 963869282075574300) (lf 1400875) (lf 1400875)) (node (lf 1712329) (lf 1135033558256894030) (lf 1712329) (lf 1712329)) (node (lf 1663147) (lf 1022439175700070488) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 3309953) (lf 8117396144929766834212) (lf 10805715085)) (node (lf 12550824083) (lf 837764092583657516) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 1022420478901846028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007269) (lf 972854491231944716) (lf 2007269) (lf 2007269))) (node (node (lf 50029725442067) (lf 1008905281637974068) (lf 999907975236206640) (lf 50029725442067)) (node (lf 103916399648939) (lf 9150548926545760272430) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690034767) (lf 1022438071759241238) (lf 53332690034767) (lf 53332690034767)) (node (lf 115457101795695841518534718) (lf 828740400922951694) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1843361) (lf 1008926172358901850) (lf 1843361) (lf 1843361)) (node (lf 1035937878814244998) (lf 1035945568885194806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 107598678076773038304280644) (lf 1022438072832983078) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326245) (lf 846758097967349780) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286739) (lf 3473717) (lf 738672805482364950) (lf 286739)) (node (lf 99517413499043) (lf 1144037459715145824) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270277) (lf 981886979388588090) (lf 14564270277) (lf 14564270277)) (node (lf 131407143297191) (lf 124806918291512) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403029131) (lf 3424613) (lf 738678303040503840) (lf 10403029131)) (node (lf 33538124849165) (lf 1144016568389681180) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564352149) (lf 9298276023513268551766) (lf 14564352149) (lf 14564352149)) (node (lf 1949928) (lf 6051198665889813790732) (lf 1949928) (lf 1949928))) (node (node (lf 29139004497941) (lf 138547391594524) (lf 7231952430489609371686) (lf 29139004497941)) (node (lf 134702591025317) (lf 9371909854331165917228) (lf 134702591025317) (lf 134702591025317)) (node (lf 136903762043081) (lf 1022418280012775438) (lf 136903762043081) (lf 136903762043081)) (node (lf 1144050661371723990) (lf 8117234003248553295886) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 33537051025421) (lf 126452763508790) (lf 8560280143281303289912) (lf 33537051025421)) (node (lf 12685107373) (lf 9372080992216517935150) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 1022407286104293408) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 5903633724897170210836) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3506491) (lf 6936804516513626652694) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 1144050653720461432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832722117) (lf 9298167921729048674362) (lf 14832722117) (lf 14832722117)) (node (lf 136904835915977) (lf 124807723647038) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731940491) (lf 3482023) (lf 7305757417884556427296) (lf 9731940491)) (node (lf 34637770711055) (lf 1135026961187029020) (lf 34637770711055) (lf 34637770711055)) (node (lf 1098999269854576788) (lf 8486529217773582450784) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2007267) (lf 5903651734897633214476) (lf 2007267) (lf 2007267))) (node (node (lf 10268893331) (lf 1116987274514333740) (lf 101159230963760) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 9371981911925203976236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584816600607743361050) (lf 1022408384810631188) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1121531563521933528) (lf 6125039686479826386958) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805797015) (lf 1035930177802911802) (lf 999907975236206654) (lf 10805797015)) (node (lf 12617973920) (lf 9371909858729212428340) (lf 12617973920) (lf 12617973920)) (node (lf 6510321697) (lf 1022408385884373028) (lf 6510321697) (lf 6510321697)) (node (lf 3178773) (lf 6125039689778361270292) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1237127) (lf 3440975) (lf 6936696432321592819738) (lf 1237127)) (node (lf 3825541157) (lf 95662746484764) (lf 3825541157) (lf 3825541157)) (node (lf 43435743043599) (lf 1144031961552699470) (lf 43435743043599) (lf 43435743043599)) (node (lf 811083) (lf 1044959921273897028) (lf 811083) (lf 811083))) (node (node (lf 2214731791) (lf 3416479) (lf 6789149506826970382372) (lf 2214731791)) (node (lf 1369121227842846736) (lf 783720896786710572) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610110881991) (lf 9372063008604333998182) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131109) (lf 8117288045344570212364) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893333) (lf 1035923580733145134) (lf 107756703432752) (lf 10268893333)) (node (lf 136901614280873) (lf 8412553062806469427246) (lf 136901614280873) (lf 136901614280873)) (node (lf 68725718605853) (lf 1130494776001740822) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389566573) (lf 7969741115451901263886) (lf 8389566573) (lf 8389566573))) (node (node (lf 53328528777241) (lf 981902375571374166) (lf 53328528777241) (lf 53328528777241)) (node (lf 1646789) (lf 9372062981116543303732) (lf 1646789) (lf 1646789)) (node (lf 1013431976714698912) (lf 1022418281623388198) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391773) (lf 7231871355800711905300) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1253509) (lf 3342681) (lf 846761396367917082) (lf 1253509)) (node (lf 3959775267) (lf 1035926877187244060) (lf 3959775267) (lf 3959775267)) (node (lf 15101206729) (lf 1144052852273938510) (lf 15101206729) (lf 15101206729)) (node (lf 8389500973) (lf 1044959922884509788) (lf 8389500973) (lf 8389500973))) (node (node (lf 1204243) (lf 95666437472284) (lf 936838887815757860) (lf 1204243)) (node (lf 33538930286613) (lf 1135001672419295276) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777753) (lf 1022425976460066828) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 828739301411323916) (lf 8523817079) (lf 8523817079))) (node (node (lf 10404224881745549475850) (lf 1116991672560844852) (lf 999920069864292400) (lf 10404224881745549475850)) (node (lf 1126003273486450842) (lf 9150566940944269787182) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825498701903) (lf 1022405086678351898) (lf 69825498701903) (lf 69825498701903)) (node (lf 140204511707358) (lf 7969822180245194080270) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 2617548835) (lf 1117012563415990362) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1008926169741606966) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 124806918242352) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309863) (lf 972858889278570516) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 6936723451720333836310) (lf 1204357)) (node (lf 125906229469349) (lf 1135032459349426276) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638143177) (lf 1144016568389845050) (lf 15638143177) (lf 15638143177)) (node (lf 9076843046387410583718) (lf 1130512370469748792) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11476787339) (lf 3408231) (lf 6936723457217891975200) (lf 11476787339)) (node (lf 103915460059277) (lf 136347495546908) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832836757) (lf 8486511200076538052698) (lf 14832836757) (lf 14832836757)) (node (lf 974965) (lf 6936642381429482881036) (lf 974965) (lf 974965))) (node (node (lf 10182836931263069331460) (lf 139646432673799) (lf 846767993571999782) (lf 10182836931263069331460)) (node (lf 9002857885867424759972) (lf 9298140892434703007788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885001) (lf 1022425976594284558) (lf 16711885001) (lf 16711885001)) (node (lf 8121032793) (lf 675618012652552206) (lf 8121032793) (lf 8121032793))) (node (node (lf 33537319477269) (lf 138547391594550) (lf 936852081955291196) (lf 33537319477269)) (node (lf 16980091061) (lf 1144013269854765108) (lf 16980091061) (lf 16980091061)) (node (lf 53332690051105) (lf 1022420480244023328) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326217) (lf 8117243013746342936596) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3547567) (lf 7969822184643240591382) (lf 303109)) (node (lf 127005338427555) (lf 783720896249823260) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027366541) (lf 9150620990736868098106) (lf 14027366541) (lf 14027366541)) (node (lf 15638241449) (lf 124809065988158) (lf 15638241449) (lf 15638241449))) (node (node (lf 1171471) (lf 3473779) (lf 8191201133424225517600) (lf 1171471)) (node (lf 131403384938639) (lf 1117015860944044060) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232775720983) (lf 9150621011627589025888) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 6936669403027247153164) (lf 2023651) (lf 2023651))) (node (node (lf 963853893275631750) (lf 810743599364210734) (lf 972878680487821360) (lf 963853893275631750)) (node (lf 31339772813353) (lf 810743594062610478) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610379350171) (lf 124804502372372) (lf 122610379350171) (lf 122610379350171)) (node (lf 1121531562716496056) (lf 7231844330904412749838) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14966595735) (lf 1135009369605242938) (lf 990910671452045374) (lf 14966595735)) (node (lf 4765294659) (lf 9371927873127721943092) (lf 4765294659) (lf 4765294659)) (node (lf 6510223393) (lf 1022420480512458788) (lf 6510223393) (lf 6510223393)) (node (lf 3293461) (lf 720657308400746516) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335889) (lf 3244369) (lf 8117288053041151606810) (lf 335889)) (node (lf 7046897705) (lf 1026916379263352860) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929432590) (lf 1144034160575987790) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958115) (lf 1022439174492110918) (lf 1958115) (lf 1958115))) (node (node (lf 3288473613) (lf 3539325) (lf 8191102056431446442020) (lf 3288473613)) (node (lf 3959857203) (lf 9150368781461153497132) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 1022398488668962828) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 738667308863750156) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780629) (lf 1135002772669693998) (lf 120952453578800) (lf 10805780629)) (node (lf 1116994424494424216) (lf 963865983540903982) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101305051) (lf 1022420479572934678) (lf 15101305051) (lf 15101305051)) (node (lf 114852565098911132447113276) (lf 846754799298150414) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1297089471455658008) (lf 1117010364392734806) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 56630687948871) (lf 1135009369000722486) (lf 56630687948871) (lf 56630687948871)) (node (lf 827491) (lf 124805710331942) (lf 827491) (lf 827491)) (node (lf 3244321) (lf 936830091722620948) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384593) (lf 3473755) (lf 828746997992718362) (lf 1384593)) (node (lf 12550774955) (lf 102258474139676) (lf 12550774955) (lf 12550774955)) (node (lf 6107586627) (lf 9371927891819419615318) (lf 6107586627) (lf 6107586627)) (node (lf 7449927727) (lf 5682236762817187397644) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570224147) (lf 9060139036) (lf 8191246171619522560036) (lf 5570224147)) (node (lf 93091568025198314593337364) (lf 9150422824656682041388) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769369) (lf 1022439170599796748) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523800679) (lf 8191201122429109239820) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627467) (lf 1144013270325116980) (lf 936849882932035640) (lf 12550627467)) (node (lf 1548349) (lf 8486511175887282241582) (lf 1548349) (lf 1548349)) (node (lf 69825364418639) (lf 1022418280818081818) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523817057) (lf 8117414147233648443406) (lf 8523817057) (lf 8523817057))) (node (node (lf 11476983971) (lf 1144034161180262490) (lf 11476983971) (lf 11476983971)) (node (lf 7047028807) (lf 1026943867054456886) (lf 7047028807) (lf 7047028807)) (node (lf 1044961022799544484) (lf 16844832816) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522861) (lf 8191237155624174780436) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 548869) (lf 3178801) (lf 6051225692985136201750) (lf 548869)) (node (lf 55528894275619) (lf 1117015860944044037) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047094345) (lf 1135032458745249846) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798918) (lf 118753900298288) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7379454317793767374980) (lf 3375457) (lf 8117414153830718210074) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 138546787041308) (lf 12550758563) (lf 12550758563)) (node (lf 14698602707) (lf 9371954913417183887446) (lf 14698602707) (lf 14698602707)) (node (lf 2089199) (lf 639588117061419020) (lf 2089199) (lf 2089199))) (node (node (lf 10403111059) (lf 125353386082332) (lf 891803990382477350) (lf 10403111059)) (node (lf 101716973740181) (lf 1116987273641574444) (lf 101716973740181) (lf 101716973740181)) (node (lf 103972048137830297584074776) (lf 1130485979371716622) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986667575) (lf 5534689832924518449166) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236565) (lf 117656804573238) (lf 7305793459875714990136) (lf 18143888236565)) (node (lf 68723570860077) (lf 9298185929530488422446) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321431) (lf 1022425977399590938) (lf 15101321431) (lf 15101321431)) (node (lf 3260675) (lf 1044913185855356942) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335431) (lf 3227961) (lf 828744798566744086) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1135033558861054054) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 8265123232001670463546) (lf 1663171) (lf 1663171)) (node (lf 66527500754985) (lf 1044959920468590648) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1155085) (lf 3211625) (lf 972865486348222496) (lf 1155085)) (node (lf 846771849111306380) (lf 1035945568885194780) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832672917) (lf 9371972930014716657754) (lf 14832672917) (lf 14832672917)) (node (lf 974931) (lf 8559955859918876213260) (lf 974931) (lf 974931))) (node (node (lf 810731505810817156) (lf 94566925910060) (lf 936839987327385638) (lf 810731505810817156)) (node (lf 31339772796951) (lf 9371954890327439704108) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 1022439170734014478) (lf 1794139) (lf 1794139)) (node (lf 136905775456473) (lf 8191029986742780477454) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537050976269) (lf 102263641718842) (lf 7969930291925018607676) (lf 33537050976269)) (node (lf 69823216705591) (lf 1008905279020580916) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 1022425977802244128) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326221) (lf 6936669407425293664276) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1613957) (lf 3342661) (lf 936831191234363414) (lf 1613957)) (node (lf 1035923583015338118) (lf 1035922479140667420) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120960239353996) (lf 9372080998813587701818) (lf 120960239353996) (lf 120960239353996)) (node (lf 909421) (lf 138003608223806) (lf 909421) (lf 909421))) (node (node (lf 9961593105863866925062) (lf 3408249) (lf 1044923081460006944) (lf 9961593105863866925062)) (node (lf 130853629116558) (lf 1144039658134208540) (lf 130853629116558) (lf 130853629116558)) (node (lf 52232641372183) (lf 9372081019704308629600) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 8559982881516640485388) (lf 2056371) (lf 2056371))) (node (node (lf 5972893719) (lf 95666571952174) (lf 882808885621522480) (lf 5972893719)) (node (lf 11511308765289750364184) (lf 9371756733043346669614) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9224371956933029675162) (lf 1022438071625023508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007707) (lf 738668408375377934) (lf 1007707) (lf 1007707))) (node (node (lf 14966513807) (lf 117656804573262) (lf 8117540284307098763344) (lf 14966513807)) (node (lf 8338874188302428700867) (lf 9371954894725486215220) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 1022431475628900388) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277079) (lf 8560009907512451268628) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760605869320014184452) (lf 3473751) (lf 8191093043734633545754) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 98959670804508) (lf 15637749925) (lf 15637749925)) (node (lf 1513254010252492816) (lf 1135032458745249870) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1859755) (lf 1022439175163199568) (lf 1859755) (lf 1859755))) (node (node (lf 9731956877) (lf 3473791) (lf 999889283538354212) (lf 9731956877)) (node (lf 12148170915) (lf 8264952087519248678956) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 1022408384273760268) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 828739301008605196) (lf 16980549861) (lf 16980549861))) (node (node (lf 14564139161) (lf 98964972421172) (lf 999906875724562480) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 1144009971320078382) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2072797) (lf 1130512368188047382) (lf 2072797) (lf 2072797)) (node (lf 2089087) (lf 990869989521489934) (lf 2089087) (lf 2089087))) (node (node (lf 15100813465) (lf 1144031962022789206) (lf 15100813465) (lf 15100813465)) (node (lf 127008023060679) (lf 138546787237942) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859747) (lf 1022431475763118118) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 828743699457835028) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 7969714098252183502870) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1135030260326170720) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270279) (lf 1135043453861691446) (lf 14564270279) (lf 14564270279)) (node (lf 135805324288199) (lf 138003608223792) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1812062219) (lf 3514795) (lf 999883785980330010) (lf 1812062219)) (node (lf 33538393350181) (lf 1008908577555300380) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698569875) (lf 9150621006130030886998) (lf 14698569875) (lf 14698569875)) (node (lf 17114718383) (lf 5534689831825006821388) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 136347495137287) (lf 1044926379994775590) (lf 14161240211)) (node (lf 103916265447589) (lf 8412679162496524402732) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711885015) (lf 1022408384407977998) (lf 16711885015) (lf 16711885015)) (node (lf 17114783975) (lf 6789068429939049660430) (lf 17114783975) (lf 17114783975))) (node (node (lf 15944730714125) (lf 123154362794038) (lf 8191246182614638837816) (lf 15944730714125)) (node (lf 68723570810909) (lf 9371981913024715604014) (lf 68723570810909) (lf 68723570810909)) (node (lf 17114587355) (lf 1130524463084568602) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 8117540248023215046670) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3391803) (lf 891795194289455126) (lf 1597579)) (node (lf 56628540203047) (lf 1135043454465704056) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504331) (lf 8412724206189379584058) (lf 14698504331) (lf 14698504331)) (node (lf 16712016103) (lf 1022435875286089788) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887580933094851559428) (lf 3457387) (lf 8117396142730743578656) (lf 9887580933094851559428)) (node (lf 34637904994343) (lf 1008926169741606940) (lf 34637904994343) (lf 34637904994343)) (node (lf 1098999269854691476) (lf 9298276025712291807322) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 111830139851395718072385586) (lf 675616914080448524) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517546404981246148614) (lf 1026915281966759980) (lf 1044926379994890278) (lf 84023517546404981246148614)) (node (lf 30239992635415) (lf 9371972904725949218860) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961290) (lf 1022401787740766228) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905641238713) (lf 8117261024846317568014) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127663781805736280084) (lf 1008908580172857402) (lf 999906875724562494) (lf 85837127663781805736280084)) (node (lf 12685090977) (lf 8265105214304626065460) (lf 12685090977) (lf 12685090977)) (node (lf 53332555800609) (lf 1022439171941974048) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260687) (lf 8117261028144852451348) (lf 3260687) (lf 3260687)))) (node (node (node (lf 319495) (lf 3260743) (lf 8191246163922941165590) (lf 319495)) (node (lf 3825541159) (lf 810743593928343580) (lf 3825541159) (lf 3825541159)) (node (lf 44535523106831) (lf 1035945568885194830) (lf 44535523106831) (lf 44535523106831)) (node (lf 909411) (lf 1022435875822960708) (lf 909411) (lf 909411))) (node (node (lf 783705509597364358) (lf 3219847) (lf 8117540257918819696672) (lf 783705509597364358)) (node (lf 11215841098488869093392) (lf 1135043453861691420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110882003) (lf 9372063007504822370404) (lf 122610110882003) (lf 122610110882003)) (node (lf 9224480056518695862450) (lf 6936696424625011425292) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825475609) (lf 1008901983103090734) (lf 990895278289027120) (lf 3825475609)) (node (lf 12416622761) (lf 1116988373153005614) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 1022405086409916438) (lf 1810525) (lf 1810525)) (node (lf 2056411) (lf 6936723447322287325198) (lf 2056411) (lf 2056411))) (node (node (lf 122056529330318) (lf 138547391594574) (lf 122056529330318) (lf 122056529330318)) (node (lf 1459221259681832964) (lf 9298194940028278063156) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 123709890896033) (lf 1044959919126413348) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244315) (lf 8117306064141126238228) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1384583) (lf 3227993) (lf 8117315074638915878938) (lf 1384583)) (node (lf 3154485291) (lf 981883680853491740) (lf 3154485291) (lf 3154485291)) (node (lf 1843409) (lf 1144040757645852750) (lf 1843409) (lf 1843409)) (node (lf 1126030763894587562) (lf 1044959922616074328) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 14026940557) (lf 138547525812229) (lf 8191183121224739258404) (lf 14026940557)) (node (lf 837768498751226002) (lf 1008900880973873196) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076770979996205891734) (lf 1130506869958737932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443547829) (lf 990868890009862156) (lf 16443547829) (lf 16443547829))) (node (node (lf 32437539397643) (lf 1026919680013271092) (lf 1044943972181000240) (lf 32437539397643)) (node (lf 103916399648923) (lf 9298122879135705120814) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701915) (lf 1022439171270885398) (lf 69825498701915) (lf 69825498701915)) (node (lf 1148555360443678942) (lf 7231952417295469838350) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15100813465) (lf 1026940570734198874) (lf 15100813465) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 1117010363385823286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280612) (lf 1022439172344627238) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162407) (lf 7674692292762348781588) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548899) (lf 3522869) (lf 6936714444521079078934) (lf 548899)) (node (lf 125906229436579) (lf 1035953267547095140) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012101) (lf 1008908577555464250) (lf 15638012101) (lf 15638012101)) (node (lf 135805189808295) (lf 138001057824824) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476770955) (lf 3457381) (lf 6789140497428692369440) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 117653516173340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832787653) (lf 9372062999808240975958) (lf 14832787653) (lf 14832787653)) (node (lf 15973810384) (lf 6124985642184786214924) (lf 15973810384) (lf 15973810384))) (node (node (lf 83417800140907063963435012) (lf 138546786828295) (lf 7674674288259443916838) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 8265123224305089069100) (lf 103915996881045) (lf 103915996881045)) (node (lf 136903762043033) (lf 124804099719182) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 8191020979543525720078) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069837) (lf 126452897726518) (lf 8560289150480558047288) (lf 51129237069837)) (node (lf 16980091067) (lf 1008905279020384308) (lf 16980091067) (lf 16980091067)) (node (lf 53332690051161) (lf 1022408385615937568) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227913) (lf 675621311187435540) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 828744798969462806) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 1144050653854679160) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13624713357) (lf 9371954898024021098554) (lf 13624713357) (lf 13624713357)) (node (lf 136904835915945) (lf 124807857881150) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11610988683) (lf 3359091) (lf 7674692299359418548256) (lf 11610988683)) (node (lf 91277957943850287122169894) (lf 1144034160575987740) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 9150612004428334268512) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 6125012663782550487052) (lf 2007251) (lf 2007251))) (node (node (lf 118207768879251) (lf 1135001673023848492) (lf 882806686598234160) (lf 118207768879251)) (node (lf 93696104703966975552176150) (lf 9298276000423524368428) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825607806998102042) (lf 124804502257684) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1121531563521933496) (lf 720654008926339086) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805797007) (lf 1035930177937129530) (lf 1044943972181000254) (lf 10805797007)) (node (lf 1540256) (lf 8265123228703135580212) (lf 1540256) (lf 1540256)) (node (lf 6510288977) (lf 747687706351681572) (lf 6510288977) (lf 6510288977)) (node (lf 3195157) (lf 720657307461222420) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1368199) (lf 3457359) (lf 720660606935629850) (lf 1368199)) (node (lf 7046766629) (lf 963865983540641820) (lf 7046766629) (lf 7046766629)) (node (lf 52232104501263) (lf 1008926169741606990) (lf 52232104501263) (lf 52232104501263)) (node (lf 811051) (lf 1022431477910601798) (lf 811051) (lf 811051))) (node (node (lf 3288473615) (lf 3441021) (lf 6936723459416915230756) (lf 3288473615)) (node (lf 1369121227708629008) (lf 6862972516317008347180) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 135804653084887) (lf 9372081023002843512934) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131061) (lf 8191075021639542636556) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780631) (lf 1035923580867362862) (lf 108856349278256) (lf 10805780631)) (node (lf 136901614280857) (lf 9150422825756193669166) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725987057693) (lf 124804636475414) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389566557) (lf 8117315068041846112270) (lf 8389566557) (lf 8389566557))) (node (node (lf 53328528777233) (lf 1008923973335646294) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369576645) (lf 9372080995515052818484) (lf 15369576645) (lf 15369576645)) (node (lf 1013431976446263456) (lf 1130504672680280102) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490077) (lf 828743699055116308) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1384581) (lf 3359067) (lf 84666556481562) (lf 1384581)) (node (lf 3959775243) (lf 1116991671687872540) (lf 3959775243) (lf 3959775243)) (node (lf 15101206673) (lf 8265123247394833252438) (lf 15101206673) (lf 15101206673)) (node (lf 1957999) (lf 1044959923018727518) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 95666571690012) (lf 972867685371592740) (lf 1543675923)) (node (lf 31339638464533) (lf 1144008871808253996) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348809) (lf 1022431474018287628) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147495) (lf 8117396131735627300876) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404368996933625331722) (lf 1135006071070359604) (lf 846777889176649784) (lf 10404368996933625331722)) (node (lf 1126003273486385306) (lf 9298140893534214635566) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 52232909938767) (lf 1022407285701640218) (lf 52232909938767) (lf 52232909938767)) (node (lf 1148555360443678942) (lf 8117396132835138928654) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11208532131) (lf 1135026961791287386) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 1117012562409111606) (lf 4899528773) (lf 4899528773)) (node (lf 134705543946405) (lf 124807186710576) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326247) (lf 990873288056487956) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 747680005676646422) (lf 1335429)) (node (lf 125906229502117) (lf 1135032459483644004) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560262142083443769540) (lf 8265105217603160948794) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870067985174806694) (lf 1022435875017654328) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624270987) (lf 3424615) (lf 747685503234785312) (lf 13624270987)) (node (lf 103915460010125) (lf 138546787237916) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443449541) (lf 9150593986731289870426) (lf 16443449541) (lf 16443449541)) (node (lf 958563) (lf 666609714825691148) (lf 958563) (lf 958563))) (node (node (lf 99516071190675) (lf 139647037456412) (lf 8117414160427787976742) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 8412724198492798189612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711884953) (lf 1130512367651176462) (lf 16711884953) (lf 16711884953)) (node (lf 8121032761) (lf 6789077437138304417806) (lf 8121032761) (lf 8121032761))) (node (node (lf 51129505521685) (lf 138547525812278) (lf 990895278289043516) (lf 51129505521685)) (node (lf 16980091053) (lf 8264979113515059462196) (lf 16980091053) (lf 16980091053)) (node (lf 53332690018385) (lf 1130506871300915232) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178765) (lf 5903651739295679725588) (lf 3178765) (lf 3178765)))) (node (node (node (lf 565253) (lf 3178821) (lf 8117396137233185439766) (lf 565253)) (node (lf 783718705347707014) (lf 810742494416699420) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14832771213) (lf 9298194943326812946490) (lf 14832771213) (lf 14832771213)) (node (lf 136904835899593) (lf 138003205521470) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961448974183116652550) (lf 3506547) (lf 891800691847708704) (lf 9961448974183116652550)) (node (lf 96218677297294) (lf 1135030259721961500) (lf 96218677297294) (lf 96218677297294)) (node (lf 48934106488855) (lf 9298194964217533874272) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 693631312589963276) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 95666437537838) (lf 990893079265738800) (lf 1253401)) (node (lf 31339772813337) (lf 6862999539014284247086) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733373595) (lf 1022424877485293588) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121530463204868280) (lf 7969714093854136991758) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14966595727) (lf 1135009369000722439) (lf 999917870841004094) (lf 14966595727)) (node (lf 5570601027) (lf 8412724202890844700724) (lf 5570601027) (lf 5570601027)) (node (lf 106389051217826615441096736) (lf 124805576114212) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3326229) (lf 7674566191972782178324) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598033) (lf 3260753) (lf 8191075029336124031002) (lf 598033)) (node (lf 11342766245) (lf 1035923578652311580) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644899552838074382) (lf 1026943867054456910) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056431) (lf 1130525565549002822) (lf 2056431) (lf 2056431))) (node (node (lf 5435957261) (lf 3359103) (lf 846766893926055972) (lf 5435957261)) (node (lf 3959873587) (lf 9297942734051098345516) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 1022399588180606988) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980582645) (lf 7231862344203410636812) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393365) (lf 1144009971319816197) (lf 122052099424304) (lf 12416393365)) (node (lf 1531963) (lf 981880382318821422) (lf 1531963) (lf 1531963)) (node (lf 1810651) (lf 124804636590102) (lf 1810651) (lf 1810651)) (node (lf 139105000128732) (lf 78069486714894) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1297089471455658000) (lf 1135024762163740677) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 98530627489893313900199942) (lf 1144016568389681206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843875) (lf 137999849865254) (lf 843875) (lf 843875)) (node (lf 3277089) (lf 972858889278455828) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646737) (lf 3490139) (lf 8117396139432208695322) (lf 1646737)) (node (lf 11611234443) (lf 5234933788) (lf 11611234443) (lf 11611234443)) (node (lf 1761491) (lf 8412724221582542372950) (lf 1761491) (lf 1761491)) (node (lf 8523735119) (lf 5903597691702104670220) (lf 8523735119) (lf 8523735119))) (node (node (lf 10134659219) (lf 102263641554972) (lf 8191327236412815376420) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 9297996777246626889772) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691900407449987498056) (lf 1130525561656688652) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8523800663) (lf 972854491232059404) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111115) (lf 102263507337270) (lf 972878680487870520) (lf 14698111115)) (node (lf 33539064504365) (lf 9150593962542034059310) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025195735) (lf 1022420479841370138) (lf 123710025195735) (lf 123710025195735)) (node (lf 8389599329) (lf 8191201123528620867598) (lf 8389599329) (lf 8389599329))) (node (node (lf 12013854883) (lf 1026943869269082208) (lf 12013854883) (lf 12013854883)) (node (lf 5436416069) (lf 1035951066443415606) (lf 5436416069) (lf 5436416069)) (node (lf 9003056068993060733092) (lf 124807723647024) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408175) (lf 8560172037099036901396) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90119) (lf 3211569) (lf 6936669408524805292054) (lf 90119)) (node (lf 55528894308389) (lf 1117015861816655968) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047159881) (lf 1144039658134208566) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798886) (lf 124809065988144) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1138699) (lf 3408225) (lf 8191201130125690634266) (lf 1138699)) (node (lf 12550758539) (lf 139646432886812) (lf 12550758539) (lf 12550758539)) (node (lf 14430134467) (lf 9150611998930776129622) (lf 14430134467) (lf 14430134467)) (node (lf 1958063) (lf 7969633027961332547596) (lf 1958063) (lf 1958063))) (node (node (lf 12013723795) (lf 126452763508764) (lf 972868784883105830) (lf 12013723795)) (node (lf 103915996995749) (lf 1135001672419491884) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691900407449987383320) (lf 1022401787338113038) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17114800375) (lf 5903624714399380570126) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143888236557) (lf 119855693643830) (lf 8191237175415384080440) (lf 18143888236557)) (node (lf 68723570860061) (lf 9371972905825460846638) (lf 68723570860061) (lf 68723570860061)) (node (lf 17114603743) (lf 1022431474957811738) (lf 17114603743) (lf 17114603743)) (node (lf 3416479) (lf 8191237152325639897102) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3277113) (lf 846759197344661526) (lf 1597575)) (node (lf 8412526040113757855876) (lf 1135033558995271782) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794251) (lf 9150566947541339553850) (lf 1794251) (lf 1794251)) (node (lf 13282196222757367775272) (lf 124807186726972) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 24740957888523) (lf 3359083) (lf 990879885126139936) (lf 24740957888523)) (node (lf 103365704188044) (lf 1117010363385823260) (lf 103365704188044) (lf 103365704188044)) (node (lf 16443482261) (lf 9150621008329054142554) (lf 16443482261) (lf 16443482261)) (node (lf 811091) (lf 5682272791614206427148) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 837764097616855084) (lf 972868784883220518) (lf 1237015)) (node (lf 34638441930791) (lf 8486529189186280128556) (lf 34638441930791) (lf 34638441930791)) (node (lf 52233044189211) (lf 1130525561790906382) (lf 52233044189211) (lf 52233044189211)) (node (lf 136905775456441) (lf 6125012664882062114830) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237020685) (lf 963872583899070522) (lf 8191345264005464424508) (lf 51129237020685)) (node (lf 69823216705583) (lf 1116991671688085556) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338081) (lf 1022431475360464928) (lf 6510338081) (lf 6510338081)) (node (lf 3162383) (lf 693635710636474388) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3162439) (lf 972859988790198294) (lf 1105927)) (node (lf 1384489) (lf 1116987273641295900) (lf 1384489) (lf 1384489)) (node (lf 120959836651660) (lf 981902372551442510) (lf 120959836651660) (lf 120959836651660)) (node (lf 893027) (lf 127558583386174) (lf 893027) (lf 893027))) (node (node (lf 9731956875) (lf 3424633) (lf 7969930276531855818784) (lf 9731956875)) (node (lf 1071952929991475342) (lf 1117019159478976540) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038939215151174) (lf 9298194966416557129828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 6125039685380314759180) (lf 1859795) (lf 1859795))) (node (node (lf 2214797333) (lf 963865986829303854) (lf 891816085010481200) (lf 2214797333)) (node (lf 94300641405253634983526424) (lf 963865983540707374) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956933029609626) (lf 1022439171136667668) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007675) (lf 8191093037137563779086) (lf 1007675) (lf 1007675))) (node (node (lf 87971266216078) (lf 119855827861582) (lf 8191327260602071187536) (lf 87971266216078)) (node (lf 1613893) (lf 9298185932829023305780) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 1022435873675477028) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293463) (lf 6125057704176870785044) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1106053) (lf 3490135) (lf 747682203760377882) (lf 1106053)) (node (lf 15637881001) (lf 837768490630152220) (lf 15637881001) (lf 15637881001)) (node (lf 1513262256791076880) (lf 1144039658134208590) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2056395) (lf 1044959922079203408) (lf 2056395) (lf 2056395))) (node (node (lf 10805715087) (lf 3506559) (lf 6936804524210208047140) (lf 10805715087)) (node (lf 12148170899) (lf 9297969755648862617644) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 124803965386764) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072821) (lf 846753699786522636) (lf 2072821) (lf 2072821))) (node (node (lf 1269787) (lf 837768495663366196) (lf 1044942872669356080) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 8043744282121173909550) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1826911) (lf 1022431474689376278) (lf 1826911) (lf 1826911)) (node (lf 8523800687) (lf 999877188910448654) (lf 8523800687) (lf 8523800687))) (node (node (lf 1319057) (lf 1144031961552699399) (lf 1319057) (lf 1319057)) (node (lf 127008023044291) (lf 139646433083446) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 1022435873809694758) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 8117396136133673811988) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286731) (lf 3375413) (lf 8117288050842128351254) (lf 286731)) (node (lf 95119098552483) (lf 1135030260460388448) (lf 95119098552483) (lf 95119098552483)) (node (lf 15638012103) (lf 1144050653250650166) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288167) (lf 127558583386160) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5033385995) (lf 3375461) (lf 8191345245313766752282) (lf 5033385995)) (node (lf 26941055082509) (lf 1116994970222805020) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832836819) (lf 9298194958719975735382) (lf 14832836819) (lf 14832836819)) (node (lf 16040927441) (lf 5682263784414951669772) (lf 16040927441) (lf 16040927441))) (node (node (lf 7748434236364146507923) (lf 136348502523932) (lf 6936804525309719674918) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 9150548925446248644652) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384921) (lf 1130494775464869902) (lf 14564384921) (lf 14564384921)) (node (lf 17114783959) (lf 666610814337318926) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537051025429) (lf 125353251864630) (lf 8191327247407931654200) (lf 33537051025429)) (node (lf 68723570745373) (lf 9298276001523035996206) (lf 68723570745373) (lf 68723570745373)) (node (lf 17114587351) (lf 1022439171539320858) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 8191345238716696985614) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3440955) (lf 972859988790083606) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1135043454599921784) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832771275) (lf 8486511182484352008250) (lf 14832771275) (lf 14832771275)) (node (lf 15638257865) (lf 1022438074309378108) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887652990688889487364) (lf 3506539) (lf 846764695037116448) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 1026940568519524380) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098997070428668052) (lf 9372063002007264231514) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023669) (lf 8117243009348296425484) (lf 2023669) (lf 2023669))) (node (node (lf 10256777044238889312262) (lf 1026915282100977708) (lf 7305793449980110340134) (lf 10256777044238889312262)) (node (lf 34638307581975) (lf 9150620983040286703660) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961242) (lf 1022405086275698708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641107641) (lf 8191048001141289992206) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85837127663781805736280076) (lf 1026922978548154426) (lf 972886377069330494) (lf 85837127663781805736280076)) (node (lf 12617973920) (lf 9150548929844295155764) (lf 12617973920) (lf 12617973920)) (node (lf 6510321745) (lf 1130525562998865952) (lf 6510321745) (lf 6510321745)) (node (lf 3293455) (lf 8191048004439824875540) (lf 3293455) (lf 3293455)))) (node (node (node (lf 581639) (lf 3342663) (lf 6125039693076896153626) (lf 581639)) (node (lf 7046766631) (lf 95661135872028) (lf 7046766631) (lf 7046766631)) (node (lf 52232238784527) (lf 1117010363385823310) (lf 52232238784527) (lf 52232238784527)) (node (lf 909387) (lf 1022438074846249028) (lf 909387) (lf 909387))) (node (node (lf 1187857) (lf 3375485) (lf 8191327234213792120864) (lf 1187857)) (node (lf 1369121227842879528) (lf 1144050653250650140) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 119311441748167) (lf 9372081021903331885156) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 720652910354235404) (lf 2007157) (lf 2007157))) (node (node (lf 5972959257) (lf 1026916381478387758) (lf 999902477677985840) (lf 5972959257)) (node (lf 12416622745) (lf 1135002771930923054) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057755) (lf 1022407285433204758) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056379) (lf 747675607630135310) (lf 2056379) (lf 2056379))) (node (node (lf 122056126677134) (lf 138547525812302) (lf 122056126677134) (lf 122056126677134)) (node (lf 1614019) (lf 9371981916323250487348) (lf 1614019) (lf 1614019)) (node (lf 123709622460577) (lf 124805710217254) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277083) (lf 747678905225494548) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1646727) (lf 3277145) (lf 8191102050933888303130) (lf 1646727)) (node (lf 3959791659) (lf 1008905279020367900) (lf 3959791659) (lf 3959791659)) (node (lf 15101206673) (lf 1135043453861691470) (lf 15101206673) (lf 15101206673)) (node (lf 8389501029) (lf 1022439175968505948) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027071633) (lf 94566925828124) (lf 846766894060372004) (lf 14027071633)) (node (lf 1482805) (lf 1026915279751790636) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 124803965501452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007221) (lf 999876089398820876) (lf 2007221) (lf 2007221))) (node (node (lf 50029725442059) (lf 1026919680147488820) (lf 972891874627551280) (lf 50029725442059)) (node (lf 103916399583387) (lf 9371909855430677545006) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690001999) (lf 1130525562327777302) (lf 53332690001999) (lf 53332690001999)) (node (lf 140204511772910) (lf 7305739393590442262542) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 15100813457) (lf 1026940570868416602) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575462789254) (lf 1135024762163740726) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 107598678076771388835266596) (lf 1130525563401519142) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227943) (lf 8117414150532183326740) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 738672806421889046) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 1035953267681312868) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564335817) (lf 1116994970222968890) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 1022424879901212728) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624254603) (lf 3506533) (lf 738678303980027936) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 119852807864348) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14832836805) (lf 9372081014206750490710) (lf 14832836805) (lf 14832836805)) (node (lf 1949904) (lf 666609713886167052) (lf 1949904) (lf 1949904))) (node (node (lf 10182728842672787832836) (lf 138547525812252) (lf 8117396146029278461990) (lf 10182728842672787832836)) (node (lf 134702322458773) (lf 8412697176895033917484) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950553) (lf 137998239252494) (lf 16711950553) (lf 16711950553)) (node (lf 8121131065) (lf 6051207674188580175886) (lf 8121131065) (lf 8121131065))) (node (node (lf 51131384569883) (lf 136348368306230) (lf 882808885621538876) (lf 51131384569883)) (node (lf 139100906021045) (lf 1116991671687888948) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051153) (lf 124805307564064) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260681) (lf 675621312126959636) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106501) (lf 3162431) (lf 7305739397988488773654) (lf 106501)) (node (lf 96218610196643) (lf 1144052852743716988) (lf 96218610196643) (lf 96218610196643)) (node (lf 14832722061) (lf 9298185936127558189114) (lf 14832722061) (lf 14832722061)) (node (lf 16712016101) (lf 138001997414462) (lf 16712016101) (lf 16712016101))) (node (node (lf 11611021453) (lf 3391859) (lf 7969840204539308245024) (lf 11611021453)) (node (lf 91277957943849737030778894) (lf 1026943867054456860) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232775721043) (lf 9298185957018279116896) (lf 52232775721043) (lf 52232775721043)) (node (lf 2007219) (lf 693631311650439180) (lf 2007219) (lf 2007219))) (node (node (lf 14429659287) (lf 1135001673158066220) (lf 891813885987192880) (lf 14429659287)) (node (lf 93696104730988573316399126) (lf 9372062976718496792620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610379350227) (lf 1022418280415428628) (lf 122610379350227) (lf 122610379350227)) (node (lf 1121531563521802424) (lf 6936696425724523053070) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14966595739) (lf 1116994971095728186) (lf 972891874627551294) (lf 14966595739)) (node (lf 1507488) (lf 9150566944242804670516) (lf 1507488) (lf 1507488)) (node (lf 53332287299617) (lf 124805575999524) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227925) (lf 6789122476433113088020) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1630343) (lf 3490127) (lf 7674566195271317061658) (lf 1630343)) (node (lf 3825606697) (lf 981880382318559260) (lf 3825606697) (lf 3825606697)) (node (lf 100949364644900102929465414) (lf 1117012562409111630) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 614443) (lf 1022435875957178438) (lf 614443) (lf 614443))) (node (node (lf 5435957263) (lf 3473789) (lf 747687702258040868) (lf 5435957263)) (node (lf 1466419) (lf 8264925065921484406828) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 9372081032898448162936) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566565) (lf 8560009903114404757516) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 1116988374025961518) (lf 114354578505776) (lf 12416393367)) (node (lf 16711622825) (lf 9297996778346138517550) (lf 16711622825) (lf 16711622825)) (node (lf 1567320846489067548) (lf 137998776008726) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8389501021) (lf 8191102044336818536462) (lf 8389501021) (lf 8389501021))) (node (node (lf 1297054836503805968) (lf 1026938371845161046) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1876165) (lf 1008908577555300406) (lf 1876165) (lf 1876165)) (node (lf 1013430876934635680) (lf 1022420480646676518) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178785) (lf 846758097833033748) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646725) (lf 3391835) (lf 990876586591256602) (lf 1646725)) (node (lf 11745468587) (lf 1135006070465789980) (lf 11745468587) (lf 11745468587)) (node (lf 1728595) (lf 9150566962934502342742) (lf 1728595) (lf 1728595)) (node (lf 8523735143) (lf 5460875833932270125068) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 98959536390151) (lf 990882084149510180) (lf 1812111379)) (node (lf 33538661720085) (lf 8264979109117012951084) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 1022435872064864268) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 8191183108030599725068) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 1135006071204577332) (lf 882806686598283320) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 9371927869829187059758) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 1022408385213284378) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523849849) (lf 8191183109130111352846) (lf 8523849849) (lf 8523849849))) (node (node (lf 11476967587) (lf 1135026961925505114) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 1135026961187029046) (lf 5436416071) (lf 5436416071)) (node (lf 1099005867797004484) (lf 138001326243888) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3440941) (lf 999880487445446676) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 7674593214670058078230) (lf 1597573)) (node (lf 6641602578041397330052) (lf 1144039658604183652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663051) (lf 9150548933142830039098) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1022438074040942648) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3457383) (lf 828750296124882976) (lf 11476885643)) (node (lf 103365704237220) (lf 139646433083420) (lf 103365704237220) (lf 103365704237220)) (node (lf 14564237461) (lf 9298167939321234718810) (lf 14564237461) (lf 14564237461)) (node (lf 958547) (lf 7969660049559096819724) (lf 958547) (lf 958547))) (node (node (lf 10268876947) (lf 783720902088310828) (lf 8191201136722760400934) (lf 10268876947)) (node (lf 9002839869819446395028) (lf 8486511174787770613804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930377) (lf 1022435872199081998) (lf 136904298930377) (lf 136904298930377)) (node (lf 8120901689) (lf 675618013592076302) (lf 8120901689) (lf 8120901689))) (node (node (lf 33537319477261) (lf 139646903238710) (lf 999902477678002236) (lf 33537319477261)) (node (lf 139100905971885) (lf 8412553066105004310580) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338137) (lf 124805307678752) (lf 6510338137) (lf 6510338137)) (node (lf 3195149) (lf 6125012668180596998164) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3195205) (lf 8191183113528157863958) (lf 1155205)) (node (lf 8486285992611741450374) (lf 94561624227868) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832672909) (lf 9371981919621785370682) (lf 14832672909) (lf 14832672909)) (node (lf 16712016073) (lf 124809334456382) (lf 16712016073) (lf 16712016073))) (node (node (lf 9961593089371192508422) (lf 3539315) (lf 972865486348337184) (lf 9961593089371192508422)) (node (lf 130853629149350) (lf 1144037459110920220) (lf 130853629149350) (lf 130853629149350)) (node (lf 52232641470535) (lf 9371981940512506298464) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023603) (lf 7969687071156861091852) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 95666571755566) (lf 999900278654697520) (lf 1677910037)) (node (lf 66524279136309) (lf 8264952088618760306734) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245066907) (lf 1022425976996937748) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056315) (lf 8117288046444081840142) (lf 2056315) (lf 2056315))) (node (node (lf 10403111055) (lf 1135009369739460666) (lf 1044953867785797694) (lf 10403111055)) (node (lf 13356277955) (lf 8486511179185817124916) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212121) (lf 137999715647524) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162391) (lf 7969714097152671875092) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335897) (lf 3293521) (lf 8560009910810986151962) (lf 335897)) (node (lf 12416524455) (lf 1116988373152940060) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 1117015860944044110) (lf 1712209) (lf 1712209)) (node (lf 1958091) (lf 1044959921408114758) (lf 1958091) (lf 1958091))) (node (node (lf 3288604689) (lf 3383707) (lf 90164114620452) (lf 3288604689)) (node (lf 3959840803) (lf 9371729710346070769708) (lf 3959840803) (lf 3959840803)) (node (lf 122609976631495) (lf 1022401787203895308) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114405) (lf 8191093036038052151308) (lf 16712114405) (lf 16712114405))) (node (node (lf 14563877013) (lf 1144009971790233646) (lf 127550328651824) (lf 14563877013)) (node (lf 34638710399003) (lf 1008901980485697582) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353243) (lf 137998776123414) (lf 16980353243) (lf 16980353243)) (node (lf 139105000128700) (lf 882783596853985294) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1297089471455625232) (lf 1135024762768031830) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98531217785703672605851654) (lf 119852807864374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876195) (lf 1022424878693253158) (lf 1876195) (lf 1876195)) (node (lf 3293473) (lf 990873288056373268) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1384601) (lf 3539291) (lf 8191183115727181119514) (lf 1384601)) (node (lf 11745452195) (lf 119852807667740) (lf 11745452195) (lf 11745452195)) (node (lf 1794259) (lf 8486511197877514797142) (lf 1794259) (lf 1794259)) (node (lf 8523735087) (lf 6124958620587021942796) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403094675) (lf 9060335644) (lf 828753594659766310) (lf 10403094675)) (node (lf 93091568025198314593222676) (lf 9371783753541599313964) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12691792317210438467608) (lf 1044959917515800588) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800631) (lf 990868890009976844) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698373275) (lf 102263641554998) (lf 990893079265787960) (lf 14698373275)) (node (lf 33539064504349) (lf 9298167915131978907694) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862875) (lf 1130506870898262042) (lf 140202833862875) (lf 140202833862875)) (node (lf 211114689232992) (lf 972855590743687182) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 8338730055520019054755) (lf 1026943869403299936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 1117015860944044086) (lf 5973286981) (lf 5973286981)) (node (lf 1099004218327990436) (lf 124807857881136) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440943) (lf 8191246162823429537812) (lf 3440943) (lf 3440943)))))))
set_option maxRecDepth 524288 in
private def p37036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27b65108daf0d621ae439a86410c7e197434b8bc713da07441dc4bc79436287404280ef077129c65e3838714e136be5108dae9bd30e2c57c4daf86b21ae43588737170b058c1dc4a218d721ac451087370a3a484c5108e71170a197434b89ed8d621ae439a863f0c821cdc4f68d2181de0eda4f6c74d0e964b344f687791a4214442e785c51bd236ba909c1d114420eda4f7c65d0d2d27b64f789ed010937a62bb8579189534864fe89ff010928867388b8525aa099c31f862d0e620d64970865d0d2e28843bc8d2124264b4c23689fc9a4319a432e874f00d211d407492df058637ec68b824316f20abc6ee4a218e9619a432e8a21259a11d40748cb9058616e41218b871a4238f41598de8a5c30d6496a863f04ce39c45c2874b0cd219743a783ad1b421a5c9708c39259a301c07483a305862e1a970cda10e9e1de423692df985a0e945fd52dd9a1e37441588ddca5a7197433482bf010a4b4c028895125b737ec6ee82af1a2d205e8f08816a5a71d2c1ac92cd0e9e481c96989b1074e254296cc5070f2f01943cb886ea5af100c0a785b70a0e11a443688c110b54b5632e8692a5a719a432e922d010a4b4602882c68fcb23043f252cd943e28840424e718cba360631b8692980b03a40424b85970a1d34651874f186e2b0c0b8874b199e30146c04d8d8a1a13aa43ec6fd0aee11e4297887d111a20cc47383650ca21daa5c2cd8d170a1d34651874b199e39142bc8c64970b36345c2865d036e368473885c10d2d39c63a6874b196e16e471e8e418a1a16426c6c74f186e1d2c6678c05874a30125c2c74d19461d3c61b8ac302e21d2c66786690cba4b3465b856d0aa239c46c68e41074e2e140e182c2a59f15e462852cd8cba4a82965c68705854b261b292c50a6912ce128820a895712ac35a84b2a58f0bac174927aa4171d2c90552c5906a20ec43f52c38e961c34344876ea4c71d3493152618e924982431c8c910c5215e4468856a58320ec41a52bf90364af6459889ea577161c8ea526b8cb249ac41852b987420ed2933c747074a499a95bd1fb119d4ad623c85690a5949c62ee9270a567198c3638548a5630f6c30252af8d6e0ba425483cf00694ab620a8084a51321dc4549288a557109c23f855d0a911f2e46587caa5531f74953c79700c9473e3a7866b050a0a1c8e7482591822092952c8711053220c41452a38c22190a950c46d0d2d4a7e0f583b4a53b1d3c3b9421987620ed410c816106b54a5e2b19296a5371a1c34b5297872a4a5a94cc8ad0cb14a5e3a78760a4fb1a1c15f48d18e9e1b2c17482eb24fa152a1bcc74f0a8a1b2c1bc47878f0e23421bac74f05020dd294ac2810cd9222e1eb844090eb237c43a478b8f16222a3b9c6850ee5120e37384ac890312042418034a5271d3c3ba52918e9e0de2277c74f0ee113a627786bd09d14a3e2ee86088edb1c3c3b6528d84c209742fc528b8bc2179411f52898a5a1a9c32c478f8f1e229c32c52878c521a4a942c74f06e94a0e3c5887ca503234c43b527f885a49f62158034a4f710a42128034a3ef47dc43b5279a4e6238a93bc5e30bca00d293ac4850b16152a416c74f0dce0e543af480385020b0a3fec5dd0cb222a43c387fd1136238415b860908aa1daa3c4c5dd105a20c43c387890ffa226c45682b70c12114c32c478d8f1a200a3ffc7ff24e7232444e51d7a3ae1962938c3db0c11219644f88b310c9496e3b5925b056949be298926d8cb221ec935c8b3115949a6330865d06e147ce8f9876aa4cf0b741b0526584e20b741b452638dce157c3ae52618ac61b9c3ae525f90ea497646f88ce900322cc400525b900222cc4725259847a1a2c120525780aa08f43459214a4ab0d24929c065104e1e5e4588796a4a30efc1f5524f808609740fa822286330c6435b8322a49b1ed4925c8cd0fb1492606c81d6a48f040c08086cca48b0b8c1b852438d7e1b2c27344cd899a135436652418082057404244e38c22103c271523f8bc2184c336523d83ea088291dc31d06321b8c376923984ca190a91bc6ef063948d66d283f71b4d48ce8e583ef246310242058440a45f1d3c13d866c89c70154271522d80aa097c042522b81fe0492914c2570685489e07f815d0249489613b9223884e19b2271c24100660fb226fc4e309be1b32910c057081e021290fc5e10e961c34366521d853a02e290dc0ff0622049290cc29f017300fc05c47e3919a1f8a003c055000d485612e9214a42f0eb48a1521580aa07d4120521380aa097c003c241003a0212000c011000e000403283dd0f22211e4658846a4231d2c383920aa41f1d04906853106c621d4350878f119e1d6a906c741105620cc3c7878b119e21f429785310d3e19243ad520b8d1a1dba904c7490dca1d7a903c35706b20212902c8b9119220ba901c17f23e9480628b85d0a3ff1c2c28984e6a3fb05e40be8034a3f7237c41551f98e9a11fc2a151f78f0e23828e6d1cd0a9547d63a7827b07260dd28f9d1e306c947762ed86db0ce247728f8c7490dce0e743af51ef85c60c828f6c5df0bed47ae23f91e98e9a109c2a451e786a20c728f2c5df07ae17fa8f1c8e123c3234c41651df85b60d828eec2090bdd476e3d388cb10b1476632c88e123af234c45451d58e961dca8e9c2dd06cd474646f88dca39f15248e6c48b091a00d28e5c3c107e1) (ReplayFast.packedGroup 6 0x187c02285f71436176c0208043222625d4371835106320c7c4cd837b07320e4416b8703045a24d44dd860704da1d1c1d18ffca227114c3168a250cf6187c02285f71436176c01f8043041224d415082a704d609ec1bd89bb0e8e0b6c4cd8703045a0e8c86cc6071ffb37641b04ff98cc21a5a7e9c80110613b8690286ac9cbb08246dd445388a638f632d86929c6f066448949fb93f60192711c06513f602c270dc041008a3f4c7fc86031ff9383646f882b06c1380601f80431bc71a4c33082a088a71b8422949f58086011486991190bd2444a4efc6830c31114e1558453146e2546383889d8d0a1dba229c9cd08a615cc2bd8a0d13be1c2c288873288a7114c39fc6870d25114e33e895908a6266c37f873e88a701142fb8a1b00ce007403a893508a628943848683047a1862229c6710032019c03880cd12b2007403a8601047e22744cd8077003e019c30083eb0df609b433e8743007e010c1d4822d08a6496c146828f1dc1227603a8067003a180411f8077003e0fac37d867112b209b400c8071019a19f43a1804306f6266c1d4822d08a61e24104926712ea0e444dd44538df619f43a183a9045a3d0c86c84530ff917de2ef85f68e7f00fc02182a706f60e644ba82a10e8609ac13d89bb074e1dac16d88e123c20d82358c89d1192214a2fbc6df0c6e17da155c2ab007e010c02292d50c5a187c4a8874d0e961cfc33486670cba1d3c4f7845f054211b4223854d13ea1d2c495866f0082010c36286b11bc637be1a8831e93eb176c4fa8a371376289449a8a0d139a09bc37d86770ce215b4211928911a6214444d88e108b2181c3b580bb056608a416089589bd314342734de38dae176c3a5873f1ba20e2c104875b1aa617b26eac8b3112924ae49c8779125537464bd877912d1368628b84ae9acb19dc302479591821e540324d5790c2076441c87e09aa7224c46488d49a4f055c04242ab855627ba4f6c51d0e6d26d696f8504932321a43dfc8cb0f7d14862908084928f4af443d494591a622dc356493f889a12f44e242ab92a227b496a862d13220aac2388d270cba0154334805105821d3c49f89b512aa26541d192da927f1b0c02986b900ae13b432e80550cd20144160874b0e9e251c6a98963128624fc1d289449aa7197402a866900a20b0436180530d72015c27689470e961d3c96e822d134225fc1d389459c7a251471b494780aa1d2c3a789e9134e26146f489469a4f1ae435892070e6d34760ec92d30f85341643587b5919a1ed24a2c65d00a219a41608053097a0f6c6ab8d051aa60abc4a24d0f8d5a1d6c92e88b499fb2ba41c08afe93f736bc3c9452b8fb60782155c62d0c821cc415580ed08ea03a428680cf00d21d343a5859107de4bac67e8e231c1a3974693808904ae013c19282a9055e090c6f7432585a6203444187af01790aae398862d0c82187c334865d055614842e285111b424884029805100aa0b04192852b1aae35bc6828d65055e11544a2452b80a227ec68e852b1a4d27ee19280550cba19a402882c113f614ac71192f51c1914ae262852a93f7015432e866900a20b0470092f51c3514ae3a6874b138a27a42bc89d2864b015402880531a1e354c6f18def098a11544e242ab8dae19bc2ed874b0e7e19a432e850d0a3a0214029805100aa27ec16092f325ee4be433d8703045a181c6878dd51ba2354c44d889d05620aac19288d3119222a445b88e30cb21ab423c852b0ed627a297cca2b0ef2280a97bc98d0ef226824fdc74d0e9627ac3bc89faa5eb0cac157893ea5e7258c3bc894ca5e303d409552eb8e964bac977d2ef0ad215ac2b68c52a5df4bbc631857519094bbe2bb857918914bae3a6874b25d63284976cc550af631d2975c74d0e962884925cc7b0ade316a510c5710ae6311a4f6d2d50c82264432e869713da2882738ccc5193e15dc641479fa4961e7a6d0c5211a4311d40424a218d721ac439b8a210cd219746fd83b702c603bc042805100aa0b0c68b8ddd055e256a510ca211a4202140b183b693db197434b899113da2884334865d1b420b0c07492069b431d2c3a78da11ce23114974c3a916ad39c61d283a3172536863a5874f14e32f6c5388c1094431d2c3a78a39137e0e944ce49eda5aa1cc432e86970c5a19044a885e7132219a41a8835914423684903922d00a2289c4ce82c113da256a6d0c65d0d2e19a407680ef08ea03a4150924f1bf60afc71e8ddd1b42345c2dc82af16fd28862f382271ce224dc5108976a5cf1bec3818c1097330b6c16e8b98a5cb232440c52e38db64b8646488b90d5921b6460886c8f4f232c3d352df90da4b4e46087daa59f4b4c9678c78a5a715dc2bd8c58a4271bec33b84ed09d6159c1ec876b24f218126f4c3a713d9376695e88309b7f0e8c60848658e02131c43286049b5f23343cf4b9f874a29c61d38b4e944308246df4a1d870a0e0449149ed845a37724a8c65d1b02264432e89510c821a4a4c8c6b90cba1ac431f869112df105c399495193da36bc51086690cba1d3c34b86930c5a1cc450e895112de03b41518351132237a45cf4991870229c24b7c35112de481c4d7838112d925be4d8838112dd2546334865d2426001c6ec92d300a2285c4c882c1045a2542969c6c30d62481c9208045095d484e07783b4943b286c50e8e7188e202125e3c0ef0109)) (q (ReplayFast.packedGroup 6 0x19cc3a0803f008a26bc4a0897d1366176c36b826d045a19ec38186071132226c46f88d3119e22a484849cd9262249448f89270bba19ec381822d04e24362229c2ab064618244c5895108a624ec4b3897b04e2374440a88cf11be20ac9338964902b01142fb896d0dae19bc3a08a1c88a70aac4a883230c12262c3a080450bee1b642298673102a253c4d78a1f074e3ecc3bc882b1c3627f240ac323055618244c5845312a2019c00e80750412273411e8a011282257c1d288149403404413690e9041219cc36c87410086435c1168a2913661de49338ecd1401273615583230c12262c22989cd127920561458814939b0aac4a889cd20c142463ad86590a9a107c223506184120c8c145898b102b010c1d090ee88a725443048741008a17dc229894f135e24b450f8e01074e19fc802861f1f66285441885dd0df622cc44f8607045a263a229c951007e010c40a8453123e257c15086610d2e1de4236894a88a71824229901187460ea44e0445380ce01d400e823d21d2182401f804308a5205649e89510c1220544e6c97d074e267a40ac66f0db225443048741007e010c0228815054219ac80889cd1f654046304897c9f8f07ac1db445388a6205470082a10c3e198434b846d0cfe1bfc2ed87411db23ecc41887791166280444f8f43845a181a76cc77913553b364158e1b91be233c50ec8bf0eb5262e01f804306f60a9c50e89670716249a483c14924a922fe2a68819808201148ef48158db21d0402285f70082247c493892d1f6619bc41588df119e20623fdc6b509a21cda229c0450bee287c80284531451182630486e305c61fda304c06700ea007411e90e9008600fc96d80450bee25443fd8609102a0e2c49d897b12e20ea411690d705263b8a40ac0410086247c49c892312620ea411690d705ee3f42304c06700ea007411e803f00860114304898b0dfe205449d896d12e219fc13683a90bb608b489090d71dc617a414786070ffe0ad240ac06700ea007411e803f008620544a78a15075208b486b8ee3051e440a40ac67304120b6436c86ff00ce01d400e823d00e6006c02189070752205417c8327065240443b487790276436c2c2894a902b176c3a08041008a205441d88db117e1d6c356854d08ee1b8425849078086435c3bc8907045a252c70d88f2920f280470d89069317010401f804312be25ec50f8a29041208b486b90d51f8e3b6448c818d0332418484881b3075a404419490d28c131d04020803f0086247c49c8923125a24c433f83a90dfe1b64337822d21ae3b8c7e886090eb6069c47747fb808600fc96d898f12ca267c49e89250cde0824136838b0ff60a5449e806700ea007411e80710032010c76682ad056203347a147fb87161b5c33787410ff620ec46d875b0ef215348d0898a9d9b1de44c588f91c3707ac76648198eb624ac2a691de8c130b642ed88d711aa22cc464889f10321824303833107b2187c2f482f51c3543a62f090e8a5b709ec15052d38bb6223c2f6926b8c3e1a4a80ad0e7202a0cac86a47f991661fe28efc5170955468601f804508da11228cbc18d1ae5413e8288fb5031a3b227d9c27123bd3b1e8278ec7031a3eca874c62d0e12277a802c62d1ffb1a0c3494fc98dc21cd2766c041007e010c9694ebb88f215dc2974def9bde468242ac8b310a937be2f491969b6b2e64766818d20a52e660c281991d75114e33785db0db21d0401f80451382114c4af827105b60d8420f89cd9056237c467875b0a9a111a45bc4cf0d99114e4e0895f04e20b6c1b0867b24d50c8e02285f71436176c229861f0c5a289419186b30d92199432d87f712ea1b6c45b9205242224d451b867104121bec33b85ed111e237c44c860704520afa45bc32308a618b45128067003a010c03a8959047e266c7fe822d1b651fde02080431bdd0c8e229862d144a187c02285f7143601cc0388041007e010c03a8077173222dc3439205126a484434b8a37139a1fdc4ba86e306a20c8c4cd800707220b144dd8913074a435c7e48edb21d2063419581b5037240123fbc6770df61d0c33885db0db617b44478893112a237c46488b3105622643fb88130c0e08a415f826b050226ec16d837d25b527365129211146e19dc37d874300e601c4020804300ea01dc10489750dc60d4418c831f1336001c1bd83910d7e0afc4dd873704d6499c1d285cf106a283441d88e9139a15cc3b548b788a618b4512861f008a17dc50d85db0082019c00e804300ea0aac4ac823f0cf63ff44cd8703045a36d430388991136237c469888f116e4bac3718351063e0b8c4dd83a321ad4bae3168a2513361c0c30f80450bee286c2ed8041007e006c00e804312ea1b6c16c85ed0d5a19c423b893505421b84257827b0e4a4b7617686cca5b70d9c14b82fd031a244a7fec4530c5a3ff45124e378e8e09c41d183609733114c3168a250c3e01142fb8a1b0bb638dc3439205126a19c49088a370df619dc96a89750db608242f6888f112a237c45988991026181c11483b5076e0afc1bd833905020be45cc89baa5ab0d441db52d39f92425c0cc8edaa5130be492ec8951166204a8d5d1ab235212f48215205807e010c889c277054138de229862d00ce007403a8959047e444c229862d144a010401f8043133608b47e38ed91c6e4242889c4530c5a28944ac8ffd8cf6) (q (ReplayFast.packedGroup 6 0x22c43d1480b9162202a3d6c8b10f592136458885c909722c4426478391821e0a3f7c8c10fdd1f0e46087c28f6f23043db483b9182212a40fc83b103d219e44688668fab22343ea488391664a62440c8c9118d20464648810907320e4440484590722112439c83910e5218641c8860909f20e4427480d910620323f9c8830fe51fa644187e8915f220c4754781919a1e0241fc8cd107d20de46588368fdb232c3f646ad917a1ab2455c8bb0d591e6e45a86ac8cb322bc32c479991561962032c79b00c91e4e3cc80648f231e4c03247858f22019200bc785002d1e0e3c180168f031e0400b5121874e19fc3a1817104e247ca41ac835107623a43b5487791c2234c43b853486c31d1c1b043698e8e0da21b1c74706c50d9e3a383668eb71d043ad476b8e861daa298c7450a6114d63a285348a5b1d14296452f8e8a14ba299c7450a6517b62ed85ec8bdf176c2f743c180ae0f024a8c74b12a122763a5889c8fef1b8c3fb49df8bc2277a155c7490555436e13b92ca8ee71d2c3b9476d8e961db286cc25d24ad435602a9258a1a7177c94650b780ae4942848c74d24e941863a79244a023097491e50018082489a271c26109c53ffe020922a9e87024c90e423d80aa08f211fc055047d090602a8240848b015412243ed80ae0fb21f8c05707e10fae02b83ea87d3015c1f443ef80ae0fba76cc05723951dc63a587708edf1d2c3b747758e961dd2121c0550485088602182208a8f1d342a345458e9a15122a5c74d0a95150e3a685428a931d342a441ff8bca07fa1e2c5e3078904960208124819b0144066461d8bc2187209dc053027517e62ef85f88bfb177c2fe461b8bc2186a30cc5e10c31185e2f08616843f010c10f42278086089a111c04304450896021822486e31d3c1b843738e9e0dca1bbc74f06ed17ee2ef85fa8bff177c2ff47638e921d8a3b0c7490ec11d7e3a4875e8ebb1d243ae49238e82248a766c74d25553b063a692b29c1b01549454dd18a2e175a6d0c5170e7528063838fc893fb0ca489649ed87da178c1e186cc939b1b3408789b2890f121c24480349397272c85a85b5216d272e2dd85b9234926ce3328663014649da4d1d10122620cac81349938cee181a4c5c27701d203b4160921505410f061e083ea92fb1acc35d873292cf014402a82c092571b7c31b8732925319c4104829492471d143a18cb091f3015c27448dd8bca199411182a0917f1b844f648b98df61bf4647489f913e15cc2b88c50913f31842bd8c82912b227c44a48ad8e161b84454c50d0e6d229e23e84ae913f15cc2b68c58912b31842bc8c9e8e7b1b846d0473b8e761abc39e451f8a3e175a290ceff1fea0664860451f8a3e1482449c18503323b0224ac6e1092a1b32415c6e108fe1b3240ac815033a06847514815a006066478146099d9e3eec0d390c08a53400478a844d1ffd114e7c191b9089a46ca191cf2f1e2a063474540678dc2146c399400780ee01d4021804100e201cc19180670e7e18b4229800706f6262c1a88318800f0aac03b807500e201cc033873f0c5a114c30f9211240a0c8c3a080450bee14a437183510fee0b5c35f86cb0e6e182433988150ce601c403a807300ee001c90886870e821b5c449826f112a20ac933836711f2059c0b882c5057e0edc44f898690571b5c3a08041008a20ac46f88cf140122563a08919112a1d6c46788df10560d9c0b38171058a0afc1db89f9113f19ac0de854a912b010402289fc912701dc03a807100e6114c90889c1008201146d08ed88c131d0402285f71262249c4968939124a177437d86770dae0e9430488d711aa233c45988c911be227c45c88dd1aca1ab43b584bf125614444944529855601dc03a807100e6019c39f862d08a6187c90883230e8201142fb88a90ce614a440ac9af131e285450f826f074a1c0c93385dd0cee20c441a88b31076227c45688e91aca19643b58451139514a6038807500e61cfc3168077000e1a1c229861f24220afc135866b112a229c2948965074a499c45f8835102a20ec46d45298dae176c339874104120b6c49185ed25a60e9444988df1326232441588b50df623541b386ad0eb6059c29484770a9a15244c348a78dae176c3398741133e25ec51482d90e0608242f692d31126237c464882b116a23548e986ad0eb6059c29484770a9a15244fc48958dae176c33986870e82259c4d989c112fa082437d867705b217b496989a3112a237c4598899114e23744098d650c0e196417c8451064e1daa45fc6730e821b5c45f8dd1124709bc10482db1c1a4b4a45fced9138122a603b807500e201cc033873f0c5a114c30f9211240a0c8c3a089231262249c49c86d90bba0b6c37d8677124a0e9430488d711aa233c45988c911be227c45c88dd1aca1ab43b583d9097e11dc2b3892b1252144438584e68c1301142fb892d0cde1d043ad88bf1255114e3438281000e0afa033c323008a17dc0208067003a010c03a82ab0c12114c37183510fee0c6416b86bf0d9608f41bd83990e6a43a430f89cd12a228744548e1b127a0e944af4e1b874e0e8c4cf4a1d924a247c1d18926939b1d040208045139a19cc454826f06c220ac41888df1166233c44f8e1b143a253a70dce1b131e28544a0c5dd1281386e3a08041008a287636b8a018eb627f62a684b0928319ec3818f429153) (ReplayFast.packedGroup 6 0x1c943665423832a4ec2a10c02f005204d4243541f8276507608481070d99506e1ee87b1909e1ec241dc0d7015a1e8441d844d07b9506613f823b282f1a2c15f541581ea0462a09c65f0885504621b866ca81f0ba41428376a7bf0fd41dd811727be0f22a06c6030461502e0ab825f06b55026197860304651fd6301823107c6213c3fa54078f7e04a2a02c03701ba1e12a01c60b07d5500630684d907d94ffe06c8037009603d43c893fd8f6a4fe29fdc66b08894fe60cc8116a7ef03dc0c28116a7eb1cc420d85ff0c85081e10383caa7e71bb42ff53c1881e4f029f8c84f0f914fbe1dd83c8a09b013c025904c85a31e4c40682d0a7db0f2442287a4a7d701fc29141f783ee19b29f4c0790a454f9e0948013045d4f9620783eea4af109c92b53e38d5e1af425653e18cbe11129efc8450f792d9e0b1852296b72d6c2b4856f16b92d6e5b3856b16b54f761fd8794a7b71ba43b153d9886219b29ebc2530076012c0a192a6a7ab052c07a84bd02594f4e29186e10e121b32248c491093a1b329e8c10b01260db40c153cf85ce0d6a9e6c7b70f554f2e08586cca79300c41f453c781ea045a9e2c30b02490c5e132802f248e0c5c9e1c5f104454f0630883eaa77f136c09d53bd8dd617fa9ddc60d0c854ee6398835aa76f03dc0c68116a76b13941f453b38c520faa9d8c089017e02b46d787a8a75f05941db53ad8e620eda9d5c0f902ea04ac3e187cca753098c11053a78c02190a956c04525594e962b68b66a7471bdc27b8569098d4e863778481095d4e7e6a985eaa73b023405f446788060ff48b1446188c20174233539b9cae379c3018e6c890f121c2755399821e00d275dc4091d754e5e0f9820aa72b19bc3398b0ca7271ed43e053918cfe1daa9c7c78726954e36140920b27171afc948538986e64a1435f86610edd4e1e1409290a70b4a9c4378502a707198494853818dde1b329bfc39d0ebd23ae33f88eaa6fb082436d85eca6f70b649705379870223029bbc393264d4dd6374875ea6e7187c2f653718dce1d7a934c39524d21d7a9b7c6f525c14db6374839b0ebd4dae325875aa6d309dc161536784ee19b29b2c47d0d994d8e10482f8a6c30db43665337870e05c499b535f8ca614b29a5c6d90ce64d2a9aec61f12814d6e0488034a6b30e448ea866120c14c2e36f930a90fb05c443e53578e124d421d9c39107654d561a883b2a6a71c2c9a852ff8db24bfa9a8c6e306a21cda9a7c7110c314d36381822d12824afe95f8330a6970e2c3ad53498bba1c0c970534785c60dca7d9c6811f654d161409318a6871e6c46752a9a552075a9a0c33911594cfe3ca87aaa67b0efc257533b86a20ec28f3c6e323cd4ce616e8362a66f48341b1533581d6110a999c25f048549a635786b724d21dba998c22d22354cbe23e84aca65b0f3c254532b85c60c72994c21d0bfd359616d8366830311fc766855d03023592993c27b06e14c9617186cca64709bc1b3532184f64c6298fc285050e120298ec09501714c6e213921a8c371c2430d53198722418298bc70d262b1a243ba53138c3e1cca984c02b05d9186e315861aa1a7109c1eb928d0b8a110230dc6170c361a2c869930904794c4623f84a8a61f07e410f530d81d20b0a985c7090c561ccc39a84f306ae131c1ec86170c364354984c1f50bf14c1e1df83e8a48b157423f928d248a0f5c20d852302be12c2982c8670d594c0e130823c860b491c1828124a6031c1c3b852ff871a1d6a97ec3c9108a019297dc6e50eb94be636985eaa5ef217446143d587aa47b297ad2830d594bce3878770a5e313cc39152eb80620faa96dc1ef240d4b5e2868732a5a70b0c162827f04814b26263886310f14ad60ae8124a5670a041b852b1a48e0492957c7932557203416952998ac2175a92fd25f0eb54a3623f855d25170f5c2545275825a49963df8784a4b7158444552598e0e1dd292bc55d23f1495634691d4a4a31bac922c3d723d948f6387920aa46709c41c3875b256e0d92915c85510f5489e2b2875ca43715642a152138dba1cd28f9c4230a59477e3c9880d05a9474e2428542a39b19bc3ad51cb84e20da28d2c85310c6131a7d9c26d11053aee1df83ec8ffb1a043fe4e238e86484a6b2c2eb255d1e263408788864b03541924b99806e388a4c9c747259123ae3a1925a91bb177c46e48658bba219243ec74710f9237e3a691cc91a7038496b48cd8e024ac2465c057246523262ee89928ff71af43fd482b8e9a20aa449c19d1125231e0cd8b9891831d1c7d948bd80964bc245dc5dd1ac922d63a18eba91671d1495a44b3807612ca458c3a324c922660ae921a86cb1d1c1b245eb8bb617aa08ac039022918162ee8604841b00ec106420b8076082a1e4c03d07910f2e01e83ca815f00dc05740ab806e02aa056c037015902c601b80b0825b012c096412b809604aa098c04b026104be025812e8253012c09441198072046205ec0490179030602480c0817f012405f40c580920312061c049018508c6026823084670134119422f809a08ba08dc03902350f3601e83cc846b013411a41178072045a448c74723a50f7e02783de87c3013c1f043dd809e0f721f1c04f07c5181e2ee86068fa7234c3e9488d91a622423cdc8df0f35217646f8898802f22c400b4841916221023f8c8b10fe11f9e45887e68f47)))) (q (q (ReplayFast.packedGroup 6 0x55540f390a0aaab017c02d8185022a1ed43ec81d6aaa7018c02f80f32aa3103c20a9147228a04643dc884127dd553e084802f283a0c4c9e1554d84824402aa5c0dd0159552604580acaa8f0fdc1ee4d1d82823474095554584ce0212aa1c497228955060a1825b02520d24a9fc8290f8d536e09f94ed29b554f62dd81d8aa771f640f0553988fe1512a9bc4170b9e148aa9ac09324314f7602793dcaa671b8c17184ccaa63006c0118084aa5f07e4176552d80320084042431386260c0c366552b928a226c9475529882e134c1f45527824a1b8492355258e161c241f65523809e54861dd92fcaa3f0c0c111551d84ce190aa8dc30f25694fde0a393f6aa330c3c8004095812a025c3365517807207843ec87db0f6a1e540048116aa2b113c05f45578eb2155aa89c2b3017951ce12e9472aa23113405f54d78072535aa87c0390296100ca6b550d8776180c1ef550b81ca02e2a84c47d09e1541e01f80eb010954161fa83bb07ba0f2441f8848aa0703dc0c893deaa030fcc41e93eea9ff12f409554fd81ee0bd408a54fb851e02baa67c24d299d53e6207861107814b7e96f84fea9ef17c492754f58f2620a41a154f384a60ca41a154f1805a0332a77c47d0a1a1b8425754eda726045aa75c0df29114bd697a8532a49b07649268116a60f102498354e9807a0ffc95354e7811a02f2463c8c71d1e062474d54e58d664dfaa6ad4d5033e062466f54e3897a35c273ac88d1135168673685a11ce9538604c927685e30bc46dc8e1105ee34daa6fc6c70d660f1c25754dd827e536e07a8128a99f0c9c1a14e67a99e394c1fe8e66a9b30bdc9cb54d7a54e1ee408b54d59afa061c67554d18cca1b242ef85e50d660a8c14f947d29a1534e04580aaa9a30c741114d3986520cac6ed42f1a9a234e41788d30a9a30bcc17a8dbaa99f10142008e4aa99b52cc55d54cb862252d2a64c0910199531ea638e0f049637c2a63c259049e373aa4ec40d29395316a628da91b5a16746d354c5a98a39842d08e64a98b16dc2d28e6aa9871f1409554c19b4606146c154bf9cde062c6c74d438282051c6b494b71a8552f6095899109fd52ee7ff806b28f952de0a994b6a9731e9c05e479f8f3e0762a5bc0fd024952d62ef85e5290552ce2ef85e11572188455b4325809a0abc19254b18bd2368aa57c141025552b642087c4a957013c0258d62a9531aec36385e10bc60fac276549fa93e16dc2d88e68a93f398c2d68e60a937526ca4f54a78bbe17941328222a94b15a4a51c4790a5d52862dd8e4a91bb01c403d80ed11b9527e6d385b51b5152762f085e309a60fb2168c2af05a1526e2dc85bb1cc152661338692a92f0cac6a6547d808251f2a4acdcd1a920bd47125493887612a2a48c8e1291f47841b1548da91a33e40cc8d44a91b06740d08cdaa917522c6d58cf90332061c6a290f11b15522ea458ce10316067466f90f119b5522e0d08195034e35cc8788d2ea9131e54a3b548782ca021413182a092df1aec359841912dd52160be817924ed520e1318222a5db1d9497792eca90336646c982f51a5d51fe72d8e6b097a35b2a3ec0ff012649daa3dc6b30eb951e62118530a547103c95147978f2e13fa952c349254a140a9dfc159277d4a8e13092a2a8ef1f6c0ef547584be0902a39c1f5043d489e3739226a8df51bc158947185664402a37d46f055a3d6c0e1914ea8df447c0e18f4ca74711e49d1546d8446493c1328618a8d70ba41428370a8d3056c09254678c3a4c0c30b54658bfe09948f641819d9a157400f82e30d961adc0c083cf096243c60af8ffe9df73bec878828f229d4cd60779334a8c7014c02881ce91a305fc29fc8d10a7d5186213855b0a8d14fe0bf853f2521234636588d08a7f19ac142828711bd147e29f929d0a3e298aa2fd207010a190439d545d8cbe1a5aa2dc4270a8551661318226a8a71ddc52f52db8a1a4d4a29fd45314c64b6c52a853f0b0a29629b9c69904024dcaa2bc5e10e224e02a2ac4af087e12b2a29d2db14aa4dd6387889c872f0e5c9ba538188fa4e0296dc5670a3e298c2c3858d14b2295c52992db24d2298296dc4790a9e47cc43c886308f225449618a5f14ba0f6c9d1451f8a3e514a479c1b70769147e9308a6111e623d423685610eee4b6c52f807d010607ac28f54538a7e2962466c46d0d311b762ee88cc8a7f1dec3bc8a5f14c20e5436e875e8a6f1b2c29b853f239e4a423cdc2d90e0a1e6a468c54b085a2342a28c48509cd14ae3ca852aa89f05fc1b9544d8dc2489a96dc75111e623d43bb877914be29642b0846d0a2e175c0f681ef25b650a439d531b884e42428f2c6eb23c9231646285ec8afb15f498d544ba4c22982a24cdaf100d510e31486830d2151061328226949b0b643cd45638d9e510452c944314b61b5c36d8a61149a158c1cd8762a887510c530944124c22962a23c85508ad510ea208a590da2297c28b86d9149a50ce31b9432a883510453086d714b6510c53186d114be1c1c36c8a4d0d9e0d4431b8734a88b09bc1b05443a8821de453054418d9e489a51dc26f147550fe1eb85f6a87b187c928543b83ea08f2a1cc3cf078950de2f984aea86b087414f543386a21ceaa18c47d0a45231644688c4a85f05fc766542d87ae12c2a15c941045a228c40f8336a85319040038084a84f041c08494258e56) (ReplayFast.packedGroup 6 0xa667eb8df51bee0c5c8a393bb228a0c4c09f83ff2296006c079803107fa4524a94914f081e48ec85087a92442138c3e08df51bee4ff4773840f005e00c41f5860b2766088414c93d88f530ff48a4805d027e03a40768f5b1dce066404493fd0fb21ea43e081d9017e15bca57523b82c603bca9844e382c642840b280f3024e52bc09484b509c6268a189c317228e0c4c207803127650c4e18b9147081e3f5c09f804b024e00e403180f3005e088c17782e7282a1ecc3dc87bf254e0c4c91d8611134604a2189c01b019e48840178223081e00c46fa8df706aa190c306831309120fa29d0c0290046006c01793a0a777103c0148023003600bc2f9848104460b9c37792370d9a1c9c9dd43179fae04fc025803900c603cc0148023003600bc30a831722962e148a285f30902088c17786ef023212b4a2a87b908723b9c95393a781ba45225c2c13f01e600bc1dd85f5282a0bbc11185e707960cec41e45f581e61ecc19dc7bf29fd0c5e30a83171fae00bc20d833b228a49d45c285f5044549d6011801b019e02140b291310652450a5c2c5e7077604fc025803900c6019442283ca8c2b0fe41fa914b0676451218bcfd7027e012c01c8063062e452c20d833b228a0eec5c284c5229e49d403288450c2a179c1e54615805e185411152758046006c067808502c6428406c80e101a63b9c8a48f5b038610f4839950322992e1693a841b0096018c0798023003604b43e292a7019e2e1404252758836012c03180f302ca1cc4a9894f7019e12d493a46159fae0c5c8a585f585ce106c0148023003600bc6fa8df709021bbca12831d29ee515c321433b805e17cc11182e7279e48da18bc13f01e600bc9ea87c10f6a0c5c8a285f304460bbc08c4317a7aa1f043da813f274e50542f382ef0445081e20a95012289018e017824700c617d481382072262094c12d90dd22a21854207841b082a451c8a59145062e3f5caac82ef0676088c2f393a6862f081c898825b22a2094c86e824d2202091c0178df51bee0c5a30ac2072262096c8a8825321ba09348808247005e37d46fb8615062f0c5c3078240a74f0eec9ea94ad07954b7e0b195068c2b081c30a82e7246d1856011801b005e00a42408fd7040e44c412d915104a643741269101048e088c9e185f3095e090494f82072262094c86e825b22a217cc8a285e70046006c01780290902093488080631bea37dc30086110c1e18ac8a386cd0776042c1e59073107a211442387bd07c24fdc25a8b672141081e103915104aa437401782470c2a49441114615848e00bc1039151049e4404120825521ba008c00d80290902018c02f80f31bea37dc17782e702420c4ca2b8fd70c2a04648a387b30f72210496f914b02ca4a7c9e9841327de451296fc7bf0bea409c02f80f329fd081e011801b005e00a42408247006237d46fb92df1fae081c8a3840f2aca440412490dd274e1bbc189860d0e4e5004a1b8642a74f4ee411193c3286d4b7e0ae81212ace1b841ad42078046006c0178029090217d48138247022255a417793b9229612f496f9145095e1cb49e186eb06b6437404093a7040d4b7e12393b922960444011801b005e00a4240806300be016c0798df51bee4b7c38a86e10e4e140c25686cd10d6042c3da90730c36045a96fd3b922960d6c0b092df214155a608885f5204e017c12380f302321ecc3df9569228a4f3ca7f914aa79f10546fb81650e6253dc24e93b9279e0c84a2b956b8be6190aab4c5f5204e556602f94150f722104aac556782ba491c393835aa77305949dc42078776018c25e83e110921ed441f8206aacb184412052df8b724b7c0ef55638b6e55868a4840b07d1557e11e9100aab3018c9f7420780c6017c1039414aaab0634aa45553881e0fb2a7bc165083626d694f85228dc71c6c281461b831a10fc77345f581fa3f5c0829073048e37d46fb94f72262055c371835b2aa6452caaa91452ab226d40f38247004600bca9892ad0812454412a824f21ba440411182410bea186aaaec023003610445e349b58e2a018c02f805b214206142dc89b503c15566aaa91451bee37d412394f72262055c371955322960ed4aad81e7228e1024a9855559bee37d412394f72262055c371955322960d6c38a806300be5554850955d0a0e167caac555daaba451ca7b91310dc6055c1239555214203f47eb8df71bea554c8a5810520e6018c02f805b004621ac43787b5109a4edc7739507081645242da8468aabb53dc89881570dc6091caaa90a11bee37d4aa9914b06b61c54031805f0776556c281886b107e0f22aadc4b92ab306ec8a754f7848e00bc6fa8df7049a094c12d910121ba4544120860f283a1bbca7b5557830a4282aaac0fd1fae0414839818500be016c0eb87d90f6a4fdaaa9c35b0e525546397941c8dc7055c371915105de03f47eb810520e6091c07980230036554a46fc0eb01711b8e37182ef01fa3f5c08290730212091c07980290046006c0178df51bee0954127825b21ba440489890d9047a0c4c38686150e22451caaa9143214206e40dd81eb1eb60b0c8a787690cd6115446f92ef18b51b8e123802f0dc64544127954c8dc70bbc07e8fd700c6017c12380f31bea37dcaab941d0dda1b8caa88642aaaf0bbc07e8fd7020a41cc083824701e6008c00d86af063a055caa9d553010a)) (q (ReplayFast.packedGroup 6 0x42c2fa9515229d17d6206816309a6171c9e983ec8463058c011801b006237d46fb8109020e08c48a3840d09b602141f681e927a508c609991510c1a45241ef82311fad119e06794d684630414839803900c608c40dc8f5b01ae4f743d5939c87bf3f5c09e8061028e04fc0a581492142409c8a59131020a41cc1ef8ee7031a022c2fa91450c16451c1dd84672292183620b923a8c1737d46fb840d09b6138caa889b48beb041c6fa8df708261244271c72909ba26d2233d3ed2a950f7e7eb813f204e052c8a5814721420164030813d02664544011802f2a0e10342098417228e45148a4823107be211c42c846487bf0eeca8683df220218041204231889611348a78207838a3d6a099cfd70046138c099814702964284233914a8267138c30a8207026643747eb803900c603cc011801b0bea08c48a5841b0c1602144da80cf01ca03b425a8f5b229253b445e9027020a136c8399147011a0fdc99f95108c1703cc0ac8165204e44c417a81150f7620a43f342318bea138c30a82071fae018c079801b022e1ecc3dc87ed10821834305914507fe53a49f783cd0792451c2f38015081e4884951864322021804118823305521cac85080d329923d6a395c15502c2268a306c06301e6033c076950f2291182e07981170f7a21cc30a8063004610fc21d914d2292543c20185a9019e038427f92ad214212d40aa9027097a4c1c8a345f58e2a081c09990dd1fae018c07981170f7620a4305914b0e6217d2305cfd70266437410380f3022e1eec414860b09e6138c0148023003600bc24094548c171c54031872d0beb44c417a834a89c73f5c10386151dce182c271914b0296493407981170d5e018c018860d0e5617d4a6b83f925bf0fa48a345f5aa62452c0a580d901a242847ad815525be17d48a3524d80c603cc1f98419274e535a395c4b51dce081c0798fd70c16138c8a5814b022e1ecc3df860d2a6204d409590268c1b03cc30a8063019e543c238914889c7185403180f30046006c20d872b093a45143069027027e045c3d987bf09c602144da80cf096a535c1fe9149247652bc85044e3827e018c0b184e32142451c1fa93fe8c1b106c30a806301e6008c00d8159010a033c30694d707ea451c41dc4db1369183608290730116006c20d802302b20214030814702924284898923b01ce53dc8a48f5b096a136c8a383bb1075182e7eb8df51bee182c09f814b0292409c8a59131284e4934a0e460b9dce081c7eb80f30046006c01881170c1a033c06c80dd01a242848a48f5b083248ec042914b02aa17d48a3860b25bd17d62fa9026a5bf008c00d803107d206f4a10460d9dce081c7eb813321ba1854079806329ae0fcc08b87bb10521ee43d18023003600c46fa8df7015a022c04490731eb60414086810b204e1b34306914b2802451c1fb914901d202140b2913105ea1f9ea7991428c1b03cc03194d707e6045c01885f5228e182e30683ea88cf106c96f42079fae00e403180f3040e0c5c813813f08ce42840c28199033a41cc773914d021a042c305914b0fce451c9dd93c308060ffc9d953c3827e012c01c806301e600c495387dd0f8a52bc25a956303bd4eee070843d22911f9e02583f9097a53fc3e287c9254e21cc0ea84fe8c17428409f803900c6125c8a2860b228e0fd421e952301c24522305cdf51bee00c4a0084990d99119e7eb8207062e409c09f813321ba00e40318df51bee119c839810d0216182c77381a7229a1f9ca9880cf01de45249dd914b284a172c2918499092e1b348a284d907fa548c8a353bb81de4524067813f009600e403184030b6a1e5c25d81b7229d1f9e7eb8133040e0c5c813860b1dce069c8a6813f0096437401c806301e600bc0b18161229644c417a81190f721f9c9dd9397220217d4ab29146a777018c05492a729d2100c9d9d14508724522305c13f21ba018c0798029004600bca8380eb0172058490c828b226209dc17a81190f721f9c9cb955e88cf0c5c813813f00c600a4011818d03223b9c8a6950701d602e421e861b02c605841459149228a44c423382f5282a1ee43f38841041600541e44317804604148398185031a428477381552a0d081e1f9840f0832106c20a91472292452c8a2814b040e409c08282992aae41ca103c41b2296052c207914701e60cec10342998072018c0dc93bb1eb504ce7eb803900c6008c14c9027020a41cc18b8133214205549d9860b031a0644773914d2a0e06e421e861b081e3d6c8a49145228e4eee06b95228c173f5c14c90272766185409990a102aa0c5c03180f30036182ca6b9145019e48849ef9146a76737d46fb814b0292452c89894272a9e493626e94f68c2b00bc926460b8532409c09990a102aa0c5c7eb806301e6008c6fa8df727764ab48a380cf009e535a099c299204e008c00d860b0c2a452420c813301094936027804d228e559488046158532409c08290731fae03843d4914b02b2106c30a47a981c206140a380f30f51182e7eb8299204e04148398185028e0c5c079807d00f2033c30591490c2a452c3d4c5b7249918567eb8299204e04148398185028e0c5c03180f31bea37dca13929f29ae148c02784db228d182e067810520e606140a3806301e603a47ad804929ad0c5e14c9027006237d46fb83f30c2a451c9dd914507fe452c189c4db07d1) (q (ReplayFast.packedGroup 6 0x57c20b8084862f1e7c0564313831610fc8a64135881a0212000c0010769045e0469510800b0fcc20283f722a2451c6fa8df707fa100c8a283132295000600081030202008c0188df51bee056c08b9149000a54c4a838ee7026a10141fe840307ee45448a2914b228e0c4e24e94010d9904d607f907301fa409c0738f5b011600dc067804b00c604d48a3844d2a22508c3d5914d0f2a051424d914a826b03f481380370096018c0798031026a452c0a2872a826b03fc8398103020200c46fa8df70bea453c227942309364532099c7290e5e491a002c0052296106c08b8698800b0fcc08b9149000203f4813804b01fe41cc031802f006205140029147081e10248a89145007a04cc25a84bb229e268c3c287a7037a3d6c8a194e7055208f40469513220104ce01e80fd204e0514025806301e604ac3e287c9254e21cc3de914f0b3a1f9a002c00101fa409c0a28117229203cc0998005067603f4813814507e6012c03188590f0a1ef48a7844b0b3a1182099c001022e452409a9145082a454407e9027097a05141f9804b00c604cc43494051dce10fc8a685a90fcd04d607e9027028a0fcc079833b077600f407e9027097a0514025806301e61e143de914f089653fc9f89546822f00040ad80fd204e008c00d860d01de55748a58085228a0fcc20c840b22a2451c25e83bb026620f408b4133805e211c3054117800200bc1e585e70bd243740908222800304d418b8313020a41cc09991510002452c20383df1fae00e403180f3005e045c0c681911dce45340dc843f1eb6451402492a70f221ee441f83cd0231045e189813502aa0c5c09991510002452c20383df1fae018c07980230036535c08b804f0092002c3dc91471eb62104073808508120f248a24135862e0c4c082907302664544000914b080e0f7c7eb80632142061409a91490b6e545a09acfd70626041483990a1030a0c5c09991510002452c20383df00c603cc371841129ae008c00d8031009e01248a38f5b01d20fa409a80848dc70c5c189810902664544000914b080e0f7c7eb806301e6008c00d803129ae013c02491471eb612bc20580e90d5e02149da942107d1081e0698206862f1ea48a380cf062604cc8a880012296101c1ef8fd701e6008c00d886b010a0c5c0ab81552262428439080d30dc63d6c25c81c5229d21ae189923b2292038406b886aa4771ea48a3813322a200048a58407005e10448a283bb2a02211c91d860b8c160f8291dc00122960c4c3d491470972453c682c1c51eb6034c5c2c1bb214121ae43590a08f530c4c09c8313020a41cc000914b1fae00c45c290a10f5255825c2c313019e0554a98840b2292035c435c1b91eb50c4e09991510002452c20383df1fae018c0798031204e012c18994d710d612d425d84bd229e451c4d1c3e90816268c8a4486b880e1c6c371c1171a0a140a305c6010c065532189d0270002452c1899147097a1b8c30591448dc700048a584bd0266454420383df1fae0eec5c290dd0bd20f2c41f886b0dc5182e7eb860b229210ec77381a708724532305c13322a200048a583df1fae101c031860a8fcf1c6c2824313a04e04cc8a880012296101c1ef8fd700c60c4c20584092292451430584bb229e1f9c4d1c0e10f7a42823f3c00122963f5c025813322a2101c1ef803900c600bc95387910f7220fca0a83cd879a0bbc2f385e904464372305c04b0072182c85089a3229e167427f87e710d1182e070860a9347012c01c87bd109f1e143f3c7bf11791ef606b81bd1eb50c4e813804b02664544000914b080e0f7c7eb803900c6008c00d93c9096a1ef4850831307be22f47eb47bd8072018c0cc819d0c2a3b9c8a691492776182e2db879686271f143e492a710e6033c0428161226208c6390850280030f7c09991511fae00e403180f3006200048508231228e1034189914901c210143058317204e012c395c7850f7e04ac25a83e88c1704cc8a883132292101400090a10462451c20683df1fae00e4031803107d2038426d84d3204e453c2d2804b0a550c4e7eb8001214208c48a383df0626409c0188615081a03cc1f484b508cf53b4a574313881a08d601883128463000485083df026645447eb806301e6013c1fd860b2292105c30a8231204e0564233953084630004850860b2292105c1ef813322a2018c0798231019e036493a80d31dce04a47ad87c70fe653241548693057608d2118c0012142182c8a48fd7046218560cc819d1dce10f48a64235a202180c11a460b80c604cc8a883df1fae00e400090a101c24f743ed860b204e041483981852a79182e027813322a20fec7eb803907be018c00090a101c21e143df93dd0f5600bc45e84c5229e08c40c2907303863d6c8a1844d01860aa411e946e8463013c031813322a20fec1ef8fd70072000495490a080030f7c09991511fae00e4031860d2292182c8a38001229e06dc0de90731eb6035c046844d27ba1eac05f40018c16451c1189027026645443069149080a058c1ef8fd7098a112c0008413228a0eec1ee884f0f9222f2000c44b098a012c03180230036541c0428ee7019e039ca0280011eb61e9ca88460b8462409c025813322a218348a4840502c60f7c7eb803900c6008c00d80311bea37dc2069507010a3b9c06780e7280a4a9c7ad87a70f7202249db9073021a) (ReplayFast.packedGroup 6 0x43e293fc61f0d3117b633786d70bd90b9e36582e724fe152a2a2c5450a8e12342168034a773122c2158542a76f09ec14f52bf845a4afc9dac621128115f6242857ca74f0df49d34d2188e634829d9c2db06fa51129d8c6db106220bc6ea88110bda1c7417c53a785b609bc1b0882f10221b6c10482f927430ce41d847fd8e861ff29cbc5dd2a554a960a892a4a68718fca14533f8bc24f4a711c5dd1c454cde1fa9522868f050c1a347f587f61fd24f6c05713d94ca63a795329a3b03e468e532584ce4fd298ac7032855434e2b090d2a60f154c99b52458dd649126fbc2dd1bed20ee0a4883a8f53014c3d452df829253f22fac43d0be9045e06b8116a51b036ca7d527581ae5452926c14529fd48ee12494d89a87053c6a151d3828e4fe28a8c0d12761452e127940ca2930e4c1da44fd8e1a13f226ec15909b921ae132886aa28f058ca9b43fd88520ff28a2c121274144c6131951ea203099c9dc50dd881e500a36ec6790db94366375928c91931bec46448bd827e22f245dc6fb117522c63a388b09133010444c50b781aa0b4ca5c880494a3147c52850a18122542a839c25d2875409e07294c88ddb1bb4994501188160f027ebc1f521b1102620490b69dcf010c8084df784de0e941b047bd85ce1ef2682c63907a92f1e0b88530970b15e42984501a3ee1daa27ec58f2629137626e813a80c313f40308500936b10649de951c9347102c1f7486b882a55aa427c083010208f4017813a9093012c0a28794841b093c2f481f3041917e636f85f8908305443ca400b80160f2241dc2f50235205e6508777193d202e330829e8ff7202c3ee47e98e1613c23f3c0e90199027e050809f0cd902ce05980348f7b0b9401a47a982aa2f1a3cfc2dd066e205c1b047818e9e4c92397d2ff05b24d0a395c6b50d7a1cda371c4e90e161fec273461b8bc6178436386bb09ce185620583ea8c1b098c1d682a6858b01f49f442bd858a198415e460b8b0e163c6244601a3c24ce22fac74d01263b0404a45058c5a1cea271c3851519127693b86e1077e1b34174803488cf0dfc1b1446181d6101604980b887fb02d413e80a287c7227c66243cd8d06185a14cc6bd0d6a1cca119c549036e150a103c3db0c422192081c58b23a5031607a94da80c704fc9e34015a8ae0492002d2a710de1412000c3b1002a12d4000808300fe00148a589b50206409c6fa8df709c65542002c06307f200148a34063802a0ff4081902701fa3f5c03180f3018a451c02784b9229e08cca6b82072ab64282119c103204e03f47eb810520e606145c240c5802a12d406240158206409c09c8015228e03160008083279100160819027020e000403f8083006237d46fb800522a2101c200914b228a136c4da9525092100160188103204e04240838005229201741fe80fd1fae0414839800101e6099413390dd22620bd4062914b02321ee43d1955507fe3b9c21d9144818b040c81381070212000403f80831bea37dca12883a802b040c81381070212000403f80831bea37dc00a83f907ea0fec8a5914522a2509424e89b509ba507200ac3fd0206409c07e8fd7020a41cc00a818503220634850914d1dce186c21e91450532452200ac103204e03f47eb8001002a440412f913104ba437402783fd00720414839806329fa1ecc3dc8847254e08cc8a783cd07ba0eec8a2840501890f360278455018b03147ad42338206409c07e8fd70072018c02783fd00020054880825d21ba097c898810520e653f43dc8d05254d005600a8f5b009e03161fe8103204e03f47eb810520e6018c07981c5027206e48508185018a535c85080e101b208cc8a440c58206409c082907301fa3f5c8508185229e04248a685450a4e2a8200ac103204e0414839808d07c6034c85081bb229e450c22a82b3079a031400a941a87c7040c813810520e6023402783fd01fa3f5c01c80630f2a1eaca899142879b013c1fe8103204e03f47eb8039020a41cc000807b00c600a423083e307ba180c1dd9151228a099413390dd2262101495387930f721fa4a7e83cd031a3b9a202c0d701a21012230c103204e0414839808d009e0ff407e8fd70072018c0798849108e1e043c283bb01ae03448a28405a29210ec77343fd8206409c07e8fd7000201fc0418df51bee052c0a4914b2262138ca0e872f027226d2081c10307610d1e1a383dfaa7e04a2081c103096a0004041807f07be452c4da807b0046006c903410d821a4f2a1efc103096a00040418031097a4b7a098c0890261040e08183b0846710f4773413181a202b2081c1032142485c000825f2202098c86e81f304ce4544041806300620cbc09887c70fe608cca04860107d6451a098c0f302610f3617a9397051602e2081c04b00c600c40a0810320e6043408580ff1fae00e41e6914901c2001442743cd820641cc07f8fd7028203cc30a84668207050402580f3295e1f143df87d702060f348a483df01b23b9c0a081db087a16cc8a643df879a4524025814101e652bc3e281030f8236bc000808300c600c41ef9145007a4a9c1fa8401228e454431883ea87bf10ecaa48ee6879b012c0a080f3295e1f14081806301c234742db85b122964534aa18313807a0ff4953410380c600c40c2818703163f5c773914d0202040c1899145087a00f48a480e1000a4a9a19dc0230036))))) (q (q (q (ReplayFast.packedGroup 6 0x160c97955b984e20d82adbc61f08be1a52adac27904795126a2482ccab671d342f0868b244952f60a294bcab6301340258336ab5b1bbc25484ad07a656b2ad7c7c71179119e0b88466ab570f1c2f750d3a1a6495aad0c65f088d557e36982dd067e08249d9837d291f55cc4175339882612c28fbd5990af247da139c2670d31084ea4787770ef609cc1d287650df20b74aaf9577141a2af4ad08c9f02e256acab5933906d222c4591837f04d62dfc5e182a3053e4a6c3778213042e02d405b843d087611ac24084b12b5b048c04255aba58223a4acc8c60ab431deca4787772abe2af413983a50df21c5416e8ecd24ae059c2b395a10ed623848f0956b26720da44588b2306fe09ac5bf950d17860a7c94d873f0bc2177c10b95a988d6190aad0c67d18c1566e1a78d20ab2716042a1555f84e64a7aa47d37104e71dec1394817881213b2326c27724f909ce91387770c9a31841bd8777244e19341398399164637dc96088e90eca0e9437c867d2b321daca2b88168c9b09cc3bb9227074a1be416e959f0c9a0dec6fb83992b362922326c777258223a43a3864d2b521584a4754ed89d61c44204464da58223a44178777259e19343b586d30cee19f4ac9548f8a1207ac2e842738eee489c1bd86f904e62af41d282dd18c253b4a478c9ea9db31841d294ed2672059c76654ed8cfa0e9496088e90ed6515e2b3925684e71ddc913837b074a1be416e959f2abe238c470881125ca478499c926704d609d413982712b420cfc36a82fb06660cc4a76803901ea012c11495ab02e211eca2b8062ab5749f45ba55a1977205c453b555fab3e1ddc913837b074a1be438a95a1067e1b54ad5882f2672499c460816704d619443b585672abe56640b88a9caabf2dd434381eb2abd56ae1d282dd0e8e204497282fb06660444093864d2b4e56a62b3876b2b3a560a326d2cf0ed6193433e92e118b211e462855a788fa1424ad2c4e909d61abc38895a3881212baad0cba92b322ee2acfc58124ad5676236929aa91f56644708171291d4fe60b893f8859f092c167559b874a4ce46fb81711635566633e85790ed5557e7e3955f0391565e8808fc6ab2b19f42bd876aab2731949438c6aab230d741d055838cfe560aac7c26f1621563613b82c0ab17197c349558980f601e41ad55878e220f9427352f18c3e4bc2ac2cef9051e43baac1c67d16c5560631787110d060f9430b557f88da174aabec153027555ee34187110c52185aabcc361256e1d6a943c683250d55de5098777141d55d632f82c0aae7204417c5571869e0d3404284710d2d55be0298051038d55b6022803f088d55ae1c18df683ef177c0fb553d8c4219c4a9e556982c20d6ca4cc26310165262ab3c22d105e4b9419855658c3e1cfaab1c8e30ed54d7e03d80c925a5077646a88cf25c221d49af41db83b601640ee53cb8cf24f2aab0c6290e7d557ea0582beaaa35544619555d8df208b44a0871d06614dae8f0878726d60d82aadc8b11bb22502aacc1672121555e15e826125a5555690a82bea86b09dca1a55518eee30d2aa7c261048555362c688d08cb319c432c554b813e060aaa3c2db05f9550e19c83b6aa7b08249be925d05f907de3438697087210bc2ff81f7278d54ce3389532aa6f09bc441553385b60df49d98209276154ae8fd888eaa531b7465e542b884650aaa92c6610545116622f8458aa470f441e2478f8bba1e3aa8fc62126f9545e33b928e8dd309c41b3439f8dd20e7c3af5515860e1b32354d1e10d52475aa88c04300820c82a87c22d251d53b63a391e129d90a0e76082830a9154363a68687244947de8fb91f2aa1707340e480990199540e2118fb2aa031a1c94a54ff8112034405753678d0e4d9aa7ec6b509e153ee2ee84230f1d53de0b889928edb1acc3af45898b121db29f6c58d02fe4fb2a79c36f0cd953b635489448507122c24682830cd9539e1e183e8a9b749940955403813e500aa6cc1a51d65293637c8a4ca99353949b3541ba83604aaa5cc045008617fa7f9cefd217e06647f954ad83ea0a82a37c46d0ab651962138444a8c3177433c842311054dbe2ee936ea8af005c3dc54458cc61b32002c40700090b9e17282e6a8770f6c8d146a98caa1aa41b043cb8bd20f2a769c18d1da550de3848616a8571a04441461d80aa015c30e54298cd60a82a13c22f0fe21f12a11c083047d50860fa823e862f022c06c8187062d4f2638085dd084615d41ed93c90cb14fd62ee93f4a5bb00c401992dc85070a0c13f8034a83b19c42f5541b802e1f12a06c5dd0cf2220a3c7c6790f1d50262c09460a80b024c0c15403821a060aa00c58128c24ee48fe53ff84be0af29fec8750a654fe6299865325c14fd638092e08fff0ad43ff86068c331a243868618a6f71be49bd49df8e22277a9f8cfd920ea06347744535884614d29f6d2910cc219ac3ba86bd0a954fa67ef9077031a3bb221ac4350cd94f7e32f8440a0a341ec0c88fe48c134f7c9f4819d27d2064482845218a4218240ce81a11d394fa67d0818b1f694f7e8538fdf030a41da9e9cfe720fa063477a43e780ae0f9c01a518f8cbe152a8c4c0ed080940ee8c7903b098a46229e7c0a1012611122a3c05300a207321bcc3790cd6151a9e5c7050bba0f6c9cb86ad065e4f2643384caa78f17fca32821ea7874af494753bb851e) (ReplayFast.packedGroup 6 0x198414393c728ce0efc01a43378d3e08640138b2106f60e541c88abb19822f0436c931f11aa2044502828125220b5c34382c3057e4284a398337250e32d410490631db6063417e4337940a1a7c9c68cc305024a4416b8bff04324c7c46a92e50dfe1a1c15f822906620ce41db8337024e0b0c36586bf119e474446b92bd197619dca8b853f07b206f42788c80940b4c7c46791d111aa4b9446b92bd10020e445e08219004e2c845048a0516fa09b49348cc325862ffc65d82d9045a19ec4a08703056a0cc4947825907f61dfc165833d115e1e4a98fc39117820e546608abb0d3e009c590934b0aa63b3464e5269a4d22ffa29fc69f0432282c50386fd0ed6159c2bb853f193949a634f8b7d0cfe08645058a070dfe1dac2b3853f193a566462f522f85d20a14948469f8d3e05fc64e521f851e405a405c42524491a7e34f8cc302ce009c590926919822aec2a9921f07222f049a588d7119e21d49348cc10aa6009c59086730e8a48bc4058532a43f49a4660802716422aec1c782191416281ca3596152c220b8c9a2931917fe2df498f921f197609149985611ac2a51ac013961107ae4f1ab0ac6ef0dd6584234fc69f0af2317a34fc69f1575584665a946b0432009c5908bc1044a0e2c10490eeaa9b08246de469f82ce1a7c4168cc08d3f08640138b210ce60e3c2a9954d119e1d6c9a5869f0d362f04297934525062df44739390aa9b21d48e885310a5e193c352876aa4df19e4938421984322f049a28b7d05c6009c590882d198219cc3a0944f157632742a98bff0752330c44e929d0e1a159c65d8c5f0bba19e4211926e89fb11e49704219905a330436c821905ae2ffcb088cc318be13f45058a072a9a327436c802716420e2c3399613a7921d6a27eca0b140e553464e802716423304339874111ae2354467922f269221d465d84fd19024f24ae7561184322ffc41683a916fa317ca1782811982009c590838b05de32742bc868705860afc06494732c220db40e184051df558465058a072ba1086610c942f193908665ff882d1982009c5908abb0aa64d2c467887511ae19cc3a08219245e330c1d48b7d270e059ca81cc5f170b108c5c2522f88f23204353923d16fa540c62f421985b220b4660802716422aec2a9934b11aa1b643a093491976086437f8705198613f464042198e82009c59085532696235436c82d9269232ec46788750ce6077439785670ca64c5c2998cc302ce0ea49c38b7c804f4c840138cb5072608649db480b8846317a013c39304f60dc4b088cc315764c845e0937119820e3433786db04f6282c50386c90d960ba496382eb054648bc05a8675006a009c1e78c9d078a154c1ec875b11ae375442a8c5f084615e44058456ac234ddc35f889caa6f024c01a53c98aa62aea939c39d0ec11e6635586a5074e20d48e541f78e961d1c96196111976159c2ee858d26ea32746408c5f084611e433c8bff07460b745be93cb0d9e07dc66087530dae1b643aa8cb5178247cca1a887b2a6e2c820fbc3a316fa19e41ed870108f2108c2ee874726fe2c8413781f70f324f24939832f251d07de9bf8b210ce21d749b681f71969584692a8b7d07462ffab07c1c901320732b06c6ef0086010418f524ba5de492a103c679040d13be2c784eeac171a14348480b88be202a8c7d18f0ee958261c385552af1581e31086dcac0b1aac2975603870e1d6ab00c385149557fe3419466abe3103c1f5455b8bb657c2237c55b084e57fc223846f080957fe213855b088157f61c88376abe719ac2204c13abe630ba5efcbdf0426304aafdcc292bf3084c5fb55f7852e036c14a55f5884e47f484855f384263022af8c6711f6549be98c88b504d6059c93755ef98620e1c55d4f7ba29a3dec157911cabdb2d341d28b54a6e709b48eb480ba6e6202aaf5c2712855566e1cc959aa41f154c1c3920e9017202c34b4def9bde43baaf4c39907613b863a182dd1dc2499aa27c391289d579e3438180916b0e441b945018aee140445a55e58b0e1dc2af1c5170dc21cdaaedc6851b01551620683ec987f0f1c2544c3d8832551261dc6e70eb930be9138c3d187e30bcaed8c3d187e30bc3be89511875486e2a995ce9ba311fc90d4c3f9ba230fcaf0c685257537462b08777187607ac2368dd0abbf0dec94f55dd83d64d52aedc779187d4f869f084972825363623e8d8cabb300ac0178182a7cf1f0c3f793e6abaf022405e4fb782b63ffa765cecb034e3edaaead2570bbe434c26690d8aba70e2494455d1a70e1b249639224aae74d2c1c582092ae62352ae7c4790aea47ca922d245119d57360b894798aa215aca3c551f878e04442584003a97a000c3cb550181ea535aa7dc6712a3d49163a294faa44b1d3ca8043cb88020f2a911c74d244906063a69222804f009c0c050d3a48a1bac8695435873250d2acac6fd2b29545e37d9516a9931d24a64537d8ce24df2898c1f922611cbe36c872e893b015c24e52898ce24df41049288ab972db45c583db16c5205640a90d11f86069c76a556785ba559c71b55c98e1a482aacdc3b90d2e0d34acd55c78b1a1dca51dc2711475195643c887f25c24b0432a8366ab8b0df459c55c38d1a4aea10ec3990dda087440582a708761a5aae0d2b7112156fe31485faa7b70e6c9ed55bd87462d12addc34d248138de16e8e368b07)) (q (ReplayFast.packedGroup 6 0x516e6f9945b1b71523e36386b3087a524aa2dc28f19d136de12982571b6d34ee6de8e1305ea34eaa27c65b0d2d511635d86b30e6d50d620b86c90d660c740af80430cca0a8c10b80ed0109507672c85b11ca9503e2f085e309b60fb29f6c61f1c7939761c58e5ca79352c46c953b9999e082459c537f8e02181a9bcccbf0a9e32aa61fc54d187d4dce16d838105f138361308e0ca68f17842f195f0a66337242f48e4ea3a700348e95323820a538222cc68708b14c7e5198a370efa284297dc4190bd947162ae8ecd084e11048c48446a19343242dd85b92389432686685b5219149ce5e98bc90c422f3a937c6610d25301634388029373105c602448388fa120a4d8c63f0c8202122bfc9b10afe49844d649b1937e15fc4d6926f136226e2937c7772bc2270a4d8c57f0a2e26b22bfc57f13861de491389be8dcb1214a2d457f8b2615fc035806f2602148c387847d198515fe2bf89ad004a01b44d8926f137e1b9497d84970bfe4dfc9b6821ea4df1df43bc89b92bb6270a4d8c57f135a26c44df926f0efa26e2937c9b1137e25442bf89ad0ef2270a4d8c9b113862544904806d00de49a6321922b8d0a1a4a4d8c57f135a26c43bd89b893631d942bf850d24c616422bfc9b1135215fc4e1851713721ddc91549b1934a159c2848517137213cc4d389b1245749844df49b188f21ddc4e19209185e0f6c33c820710ca50f44d852098d121c3430e4545a77247f42a2518f8c5a50da831c67326e5116686d8697017611627e9c4791136228494088672b9e16ac2634235881a08d49df4d6585c6513a661c05300ae13c2660c6b703fd32ee0bf93ed0d7e1b2c8c7413580ae04d265ac66b2ad922d617188b4993b108c4598947928e2f02640c8e123c2238c40888e50ff23754338826f05b60df436d820926fa499c14a82f92bee0bf42f7840104b2241a62fc2d908f24fd2618c40909d12ffe2f282451bd90ad633d82b496fb19cc1c7875a9643108cae7922b08b92aee3bc845094170e8c16e8e3706620dec9d0453588f214d234fcefd0b3e3c0229fc3a317211146013853e83ef102c1f6402783ee3274ae3802686eb11fc2a5430b85b61b64abc402798be1a7c1ba9287196a1b5c5ff80271862330c1858b7d074e09c455d838703ee327416e8e372af24b0422888e92b2a320234fcc5f19860c2c5be867f004e30c41d3827115760e1c65d86fb0d3e2ffc71b822d10624b04947880111d20adc22a876a8d3f009c618889b23c2499c5ff430b83ee3274343869f0bbe4a1c39f955724460c2a34fcbff19861a1c0fb8c9d196a1a7c590873f0c9a1a5c13095b32b511a7e36b866f004e30c41d282dd15760e1c0fb8c9d04de55acabc92c108a223a434f4a0783720eda185c73f0c7618e43a880271416281c06480850616078c95c4bc18e0249ba45dc74d288a152a441c6fb0ed51d4e38195668d434ecc32cd1e32b2907de0fb853fa44e3302141c1711ac907de141802718622ffc16e81f715764c1c2b3877283ef07dc141d3c919860a0c941853f2a0517b62f085df0c8511462c584850a9a516a1bac66f250e32d2185ccc3004e30c43a383750bda196445d830b0d361a74350875306c220c49609251257a220c474861f0c521dac65d860508a2317a45dc02718620e945ff4659804e57ba2f6c027186209c41378b7d286a2c821bac67f0cee2df4ab08cba86171bbc55d821d164219cc8f283d706ea1d6c2a68553193a1d3423f95d5061612c21baccc3004e30c446791fb06ea2ffa218c8d7073b37549be4375870a37da141c83311b2009c6188fd3050632742188cb5073a33042f68b21286a2f0416d83810db20dd4325961286eb20cc0138c3106ea0d9a2f6c833050632742188cb5073a33040138c31157616261c2867304de20cc46c855302e21d6c3508366873b009c618936d24122f041bd839d05b62aec5908171264510c67e988970cb24a6c2188cc111762c84217927288633f4c32c873f0c3e4a6c33588970bda08042c48b2108620a822c4c659083e3f4c0138c310b1249a462f48bb8e7e4db430f937d178119661418c9d1fa61a1c46c80271862317c21192690b122c84a648cc1157619bc36b85532c0516262ed874704de1962141cfd30d0e236444b80271862282c503874d20c62c84213929b0e7e11c430f8589196a19c49be8bc126da33041c286d70eb650742a683c70506101422345899fa61cfc30f842718be1a1c4508a0b140e177c9438181197609fc36e8c810b12121466188bb07b2548cafa52698cfa19e466195c91975418e7e9873f0c3e22845058a0718be5434ad985e30bca32ec36e95f519013f4e4508b7d17fe3f4c66186850d26187c4a092c319753f4e0138c3116fa2ffc1d188331162059c473867f0dfe1dac2b38fd3193a1a7c2428a049fa7009c6188bff10660dd44584a05884e152a34fcc812b2a317a29fc02718620dd60b88aba856b0e8c71b822d1fa60ad219bc1670dd107de01381f71861086616d937907021b64a4740278d3e0cdc9a3853f17821a7c19b837516fa2ffc65d822d281e091410c80271642281488d4edb84ce0d6a504c265044114fe29f8cb50d3e0cdca078219004e2c841b992850d7e0b8c330946d178208248778a0587122aea29fc69f066e0dd40138a0b140e0dcc171940f06e64a1435b86bf05d6) (q (ReplayFast.packedGroup 6 0x236c13a88dd0bbe17842f28c3915fe49c4193839b044a2e8c1048dcd1b6655941225271a9ca4db472e5091865e356272ecaff0bbe30e446e85e5044a4de45d14e479c4a0c9c6f84dcd9b72373419394971b65389e35d86b30e6a1cdc0af89b091b7237432d83b711b61a5c46e86bb0d661cdc0b18735133e268407789b091b723741db83b10cb6303c349869725f609947138e4711b630443be81eb1805391e6dc871f1b8d389e60785cf18061df49138c109c33196c33282bf1b2b525c34942758bbe09d460388dd0d761acc6ca87350c3e386471394e507360e5457a8b9b27662f72713c2751b2a237435d86b30e6a268432d869708e222fc9a14e198d761acc46e87350e6e26843af83b902c6196c34b80ef268536562ef8275180e237432d86650d921acc6ca875f18221a4c34b92fb04ca0a7c18d8af51cba2e6a6cac275181e196c6ca869691b7177c46d8c069b2b3654608877d08da300a6cac5df04ea301ca72839b072a2bd45cd953317b9236ea72839b15ea08245cd446788ce015446d4d3b9b2a366246dc65b0cca4b44233446f811a42da233c6c92b79117602085e50bc6026407f803484eb09d422e865b0cca391a22ed56504eb236c32d827525422e0213ac8db1c4e11bc1cc8b4505b2298c1c98b591a762e4c2ef8b870cde1b5c2f08b8d0e060dec46e86bb0cc61b1c36485e30d661554b04875b26d6194432b8275119e214444d91fb08ce0d8c5bb8167212222ec5b283f116de159c1ed92711c3237fc22e824d216d11be46d8d3b1726177c5c3866f0dae389c1bd8adf08de2e0453185552b562d141c88b5905ba57161379578ab57236c56f8d3b1726177c5c386d714c611bc5c0855516fa235c6ea865b280349ac9be446f88de236c2ef8a6328022d149098dbca803236c56f8d3b1726177c5c3866f0dae257c4b18e2706f617941c88b5905ba09bcabc854d0aa650045bb446f91b62b7c69d8b930bbe2e1c33786d71c4e0dec2f28201044a0e445ac8a6305ba09bcabc83612c1215342a9883117022ddc6ea8ec12b5611ba939c9b11c7934ee713839b1a75484e5c3820915bd34ee46e8e1311b634ec5a288dd0d76196c33292731bb6484a939c65b0cca177c2f092731c8f391c6edd497057d34ee2f294e50bbe089446e85e11a7652dc6ae832b1bb6091439f94978bc2179413082409c4f389ca4b88db0d921db4ae292b32c0357d45ea8ba3070e29e2afad5f5071a0dfc62255f595a20e0454955c597262d141c68a6299fb33f462295c517a9525e46d88dd0d921acc18d949729a31acca6896012bea0e1c1c1875f167157d6afa8adf071e4db45c955f58d661b249598aff0ebe57d2b00c6c92c022a4c9598a62ac035344b0086b30ebe2b42a68c5e10d662374364831b242a0c74b06865b0cca17942f194e5042e0a8ca6883772a9a0b040488121006958966bb8d4b065635eaaa6cb9316b20e1c53154978bc2485432d866500a20b044b14d95a92e36529bcc2091b71236e46d82a92a9a08b49bc554d8bc21794b1648db91b617842f282a9048a58a46ed551fa8fa01a420253798bc2177c66486650d92179498c9377179e2ccc112954c91b74fb416e85e10bca0aa412288db2c4a0decadc8831257a2504a8f8cd526f2376aa8fd4e526da547a9bcc5e10bbe332446e827105ba198c36386d70cde55e42a693790a863b040e08d5d0656384a9bcc8dd0d761784af19378ac4b23741d8551f8bbe17846648b3327662f3a46dc8dd07621784b1782a92c4a177c1168cc90da64fb413882dd0cb60decadc8831105e4b046ea881111b6547c59993b30ce22f3c9b68cd5159658249508cbeaa3f0dec2f085df19921b4c36386b329ca0e6466a8bcf0cde1d6c19f82fb0bd61534a8f562f8bc21794154962d848a376ab15c3a32c5330bc1168b58ac4f57d4525562599a6303c1168b90ac4716e472648dd91ba38f2b0fd61f1b4958861fd83f91cd9587e6ca86031b61587620084071c99586e2f085e528e958662f085e307d5584e1f58e48ab7b4ee49c3552b934228ac1168962a7934f246d853b982ee05ec93b4e3bab7a2e8a46ec8dd1c57196c95048dd91ba17842f282670482367e32d8665057d2376a9587310bc2179413382410d660d441ac94a72c3238ac20c93b911ba587471d8df90b720abc6cf961b1a2923762ef8b8712be258c46e808501de584ab0ec3590e621acc15982ad2c2e3444b0dc3ad01de01443af9342a773177c2f0952b06a2529c39885e504ce090433286c90d6658546d983ad0ebe0dc414f93b91bad586636485df0bc232fc65c8b8118062f141168ddb1b660e8c1048c3526ee2c92b0bcd970b72381ab0acde70b723652715d52b06a2529c39886650d92177c359949b075a1d7c1b8829f1c564ee46e285b51b8d38ae71685b51c55584e6e385b91b2523765a289630412517c46e8adeaa57099ca955611abea2ce4525838715fd57d6afa8c45071e2a4aafac38507062b42a95d2fb289d4ece9be952b276557c6a9680b8a32f465caf7c199030e34b2ae4c26725f556ce32d8690a77333f49dc8bd499fb33f41c58385174555b62ef85e104ce10543215205a40a24e2ab0cce11b2e0a3c6c95517855e3652a81c261047d53866ba8d79051e337a8cbd1971a5d532620d85eca96301f403d85eca92736ec6fa828f19d5) (ReplayFast.packedGroup 6 0xbcc6e08e290446529c112829d1bfa020c729828b19e2036ca69883b0f41075e1028e1703ae0bbc17a8dc1294e38f21d7c28f1479075e3138cf1104a081470b814903ae346471983af140d075e0eb81b51b45209606d8dfc8c4f044436386b31049075e0eb80df1bf9075e1028e170292189c0eb489984ae37f2412c43d0961189e1028e17029200e42ef85e10fb21f6c3da88250c4e37046fe825711320bbc08a834b00121c5438e87951ca60fcc91c4899840a385c6fe8257029200e42ef85e10bca178ca5382231ca6020c41dd3dd2c25189e3ec87b510750bde2ef85e514120e64a5342058c4e36bca278dfd19fa368c44c80df13da0bdc3598e3d04ce4bec20c820506b21d7c1ca875d2a5a54c40c1853b1b71081632d86650bc2099c97d8419040a481cb0d8967121223ec6ef822d11e9365612c93dc93db03b40748cf11a3227b404480aa99fb0bdc3c1c6bb0cb638cc0db878292bb1aec32d85c90f052266a278199033a33c421e8e4e85ef189c6d78d8305ee33c40c68dfd01b627b4a6942f79b0603dc67e86270f6a0bdc6d194c1028e045417794b51b8222646ca82511bf92266a2788991be2394c4ae8dcc913303b401f8e4d2c3a22641fc8e5302ae3924133922099fb0134b0d8dde85ef37f47088cfd01ee189c3da818f022a0bbc17b94b51b8138460b0944f01da00fc31387e3029604fc7268d61082e48b43d48ddf04c637041d68e29051a48ea6cacdfd0072368c0a380df29824aa267ec3ad1c5127b62ef85e505160a3c9d48dc0914b170c6dc4627ac3600e46ef804d1b2a358409f8cfd1b9a1e443138d5b1c95189e6ca8d6101ea189c3e08417081639349268e488c4f377c6ca8d610f821aec36486c10bc21acc3138e4d295227b47248e1127a9189e6ef8d951ac233f43e08dcd114a1aec36486c10bc21acc0b28df11ca6386425a8b8d13da394472485c50c06148c38a86269c3303d409f812d1c230cbc7194dcd8bc2178c1f98dcd113237c472983fb2c2537c6133873125f522661f986bb0d921b042f086b31c9a0fe4a5488989b9b177c2f08dcd1c9536566ca8e329b9b100c7338e4d0e6254726cacddf1b2a37326edc6bb0cb61dba6e6cddf1bfa092c32d88070d761dbc0b687691ca2071468c80d505a536e67288e330d76196c2ec4d95855a37f26adc0e31bf933f61258dfc971b12d42f085e30976131472695451c912d16026824f0f21281e68c82492bae4f3408a4961837238cc1d78d1892bb0fccb0e83fb11bb503c72448db8936588a44cc9ed1c910ef6126832b045d092632d86650586346471983af011203441de87ab0fde004c2f085e5048a377c46d8d6101f203d41978d831a7a08bc12682491c2e22646e048db81e6029402988db1b0626cc07b80411a79236e71986bb0cb607043c1ce510bb31dd429fc76902d90ebe2f085e505520acc1d743bd8bc2179405e951305520ebe1228dde8683034c06f8d10859f196c6ca427584c24bea102c5df0bc201dc0038642835f355407e8d3482db17842f281af059e05b41028241292e01d423392d082db0b3c0d7816d0682236c13a88dd0cb619943648229065e0c9c1638e5d1ab206fc94842cf868249c40b6835d11ba09d446d8cfd0cb606bc33282c3059e0ebc70881b90652356a167c16d24e20d04ac84205835e376cab28df0835f17941a085df02da089446d82750bc209141028db3035e0d741d192131c7508162f283410bbe05b411288db04ea23741938db9168a1784a9588db04ea1994364962b045a4a4451493b8835f17842f282450682177c0b6822511b609d446e86650d92374c6d983291aa2014c0d79291296e4ee469982f512f506be71d8e1904122bfa0b6c8db04ea237436485e10bca4ddc29f824502da2d64b148dd30652281c6a8416d84ea0d04364937711b614fc71d85df1c3223741d193ed0bc217941228e47294e3734102927117260e043378b8d0e0625844ae87470db60a2c33285d90542029453183b703a207ac5c085550eb61cbc46b88d91baa1f542f581af03620ef40b4816d05ea1e0c6e98df310120b3a70ccc3907462e1a29fc2750682236c46e865b0cca17842f285e30a7e373c9b482bf0542032c1209497007e00d404183eb1c320d0446d827511ba17845e78bab2aca389472f832907b635c409c8bb2a5a309d41a0853f11b623745d18e19aaca4daa5a2d2131689373e32d866512cd14fe32d86650bc255521a0c5e50cb6177c1a0853f07322824349453f9c3217842f2824504ea236c29f8327065235440298a0729a2375a503cdcf04ea23741588a071a1914fe32d86930bc238642f2824511ba374c33282752632236cb15834124e2177c50483992a9a38421a0c5e11c32179412288dd0682374ca9586c92c1a1acc18f827511b60cbc6ac80fd24ee021c18d866526320e64b158adf1c7a187c6e682491be6516c85b90a11a250d0646e827511b638f430f8dcd00761acc364831b07320c7c33293190bc2179470c82450cc60ca419382531aa203f40a9813b115a14fc38f83411bce127c24d93bf1bbe37846e7844721424cdc06a8d0c8a7f14fc6215271a6da09d446d92d124e20e8ca7288dd0bbe17842f282251c32091471d92131b720c9c6d9536b9c4a525419494b71ae1376e32d86651bb54b4635983950ebd49c6359875f29ca)))) (q (q (ReplayFast.packedGroup 6 0x1534359875d106f1dec3bb8abc904b1fc42ce85df0bc2394c4128e4f106e21a4a59854f1586188456448698bbe17842a88553197a188465b4837a8f620960048d3d0936394c3f8871b1c991fc600987f1001234f432d8697093617ba3f8c59d00261b1c3598e4f0eba12a472084510a9e154456645ef808217842f1846b087a16441f585ef29521f8e02980fd038226ca3ddc0091a7a070424d8d831c9e06ec0c58da2877b050c19583bd06921fc441347a39c9213cc35d86c70cca1b246b084ed097a4a4460e45ef8d761b1c2c881c509d916760048d3d0b3a393c24d8e4d0f46368c2dc85ef193e1e8c6d180091a7a1674727849b1c9a376c0b687770f76234c2388e4a8f7727ac02086bb0d661ddc22887330e6e05744d847a3801234f42ce8e4f0bde126c35d865b0cc61acc0ad93350ede1e8c0b689eb193e1ddc22893430e651e8e72680091a7a010435d865b0ede16d40b68e4b0ef21dec4fb8cad08d6517a313c00911b634f22f7c59d0aca393a2cec59d13d62ab42a68013001234f432d86630cca111ca3e8d830316368c0de8e331bfa0b0c68c82b116e116762a686630b3a002469e85ef0026196c3328cf10c4e15544fb947d1b06062c6d181bd1c6637f41618d1905622dd2313c0130cb619942d98da3037a38cc68c8dfd05860ac452b45ef8a9a51ea009c6630d8e39440098e4f0a8617bc6c185270c4e33c40ca85991559189e72880131c9e17bc6c185270cc61b1c2a180091a7a010435d85e10bca178c31380510122428401a94e5088203f46b08b8d0f061854278478398ea2a842aa8c788c4f34640098e51001234f436386b30c4e52dc2548783089e11547258e49082e503a3c1ce510026393c2f78d830a4e198c363854318aa2a5c2aa871da7b63162313c1cf0bdf198c36380130a8639440048d3d0d76196c07f85ef19e251f404980531986060c6b09293171a4bbc4e945ef8cc6004c2cec0a5088d117636386b30951004e0048d3d0936004c728859f1c990926028845c8027081472880130c360922179c71b1ca50926726854d001234f435d86b303ee392425c8aa30aca320c21e824916160bcca658e170e3e1cdc22842f38bbe31f433786d70bc231fc33282a506f61d6c46b8dd50bd6187c310897d08a109262ef8c7d0cde1b5c2f08c7f001234f435d86b3071e2df471488d71baa17bc2f582090c3e18845d68451061e1ce20fbc5e10bc607da102c009093634f2009c0131c9639440048d3d0b3a082a009c0091a7a0bcc6d18e4b0d761b1c1028d8301fe126c7268403002606cc6b084eb297a2754168845d049233c2102c0091a7a392c728804102ce126c7268627040a21a43d387bf0f06358402980fd0e3a49dc048808724ea34623c1c0f9171a04aa38ec04100a603f40dc89b28c4f002469e8665028a05446b08e17296e532c1878dc11c52189c67882a503260a4c5214627801234f407e804100a649dca5b8e4b1ca2196c2f080911a320d3422792d312c22d7a179c0091a7a0bcc1d5c14f04150bce72580e1001234f40ef87db10da0814105c49b1c990816725840309fe004e72885e10bc612d425c83f11c9100260048205076d002600486631c6622944ae844080130024678803f0222196c36386650d9217842f285e3002601540eb8245058602440dc9398802737f41028e171c660024678820b0292044436486b31bbe367c1568327299e2d2459d8821063a0e6c41b8b4f0ef20eaa004c013001206346c181990f06368a0ebc65b0cca17842f281b50586091208ac5e10bca0902055cda30cb6173434b4013840a226470b400983ae392c1028e17029200246b080f5015633c410581151ab6004a105c2051c2e177c2f282ef05ea0bcc6e08e29053a0892055c0091ac203d402581d71c96081470b81490072177c2f280dd0026045417782f51b82529c1128dfd1cce0a2c8ef401381ea012c72582051c2e052401c85e10bc61ecc3dc87bf254e0fcc73383f71c920fb425a812d0656525c6ef400983ae392c1028e17029200e402986270e3a1ee46ad80091a3201243c887e30156370417a92df022a360c079801304160b44678828f1bf90b462f285e3007e54da055c1d71c96356c01c8627040a385c0a480091a3201243c88daf0e3a1ee4029865b0bbe17942f1804305a20bbc08a80f3001a03dc01a8d83012633c4055828b14121a52168c2051bfa012470b81490072177c2f2924f044a377c14582d08013075c7258d5b0e3a1ee43138053040a385c0a480390bbe17946fe80091b82010c9918d8301ee045417782f3249e529c1128e291bbe394c145829d168a33c46d7883a80131c743dc8dfd03ae392c6ad862700a6081470b814900720bd496f81151b06002400993230f2200fc3f18cf1051e082a38ec1d71c96356c01c81d71c96189c1028e1702924a9c0268ddf040a385c2ef871d249e370417a88f68e3b044436485e10d66485418f462787e6100c1fb88dd1c99075e0eb8d8301ee081470b81490c4e0bbc08a87bb1052044436486b3063e178490a8ddf299e38ca313c71d1b82075c6c180f7040a385c0a48825022a1ee43d18dfd0c4e33c4147883a8e3b075c6c180f7040a385c0a48825022a1eec4148899294e394c38e834a9077022c06d80aa904b075c6c182051c2e22640a480390bbe17842f285e305ea) (q (ReplayFast.packedGroup 6 0x57f2009c013015604b420e8595801210eca27441d80121aec32d86630d8e1acc20e8543095a11142e781b30a4b1dd4227c44f08cb05b435d86c70bc2102427892ef08c72884976444f9a8e39bc0d38cfa883b0024168c439289d08c6a3f8231097212ec6b142319cae13146b4412d8156004c00486bb0d8e17846d68d2f02a6369c20480d7089e369409684971b52531427384b90baa3122096c5e10812369469781531b4e36b433186c70a8636ac0d3859719c208c40d28d4d098a178420492351a5e1b1c35984ad0a12145c09641a580a60692118c6bb0d8e14944e484f1034b04141684153887236ac21d81528157004c00480ab087210ec0db8d2f1b56054e0d38ce0815706dc0098049001234bc6d380d70156125ca4e81c11b5648d46d28d4d089a04fc07a8d9702a6216c2d7846282a700e42ef85e50f6e1e5408c824704a20bbc1118d92825b178462685df189603d409f8c4f02a618843dc87c51b620464096956d067e36620a9cda7109a1192055c0130156048e36386b328a902ae6d385e1001210246d2844d002634bc2ef8ce1034a069c6d585650ac2526cad98c5d18c2187c33786d7273e1d6a009c009008a127c07f84a5002602ac09181b7083a369c6d4805300ae0fcc6a6893f1b49048e05584a50cc61b1c6d6854302b63ffc07f8663088a4f3ca8f9321030502ae252849f00921784208843b081202ac7358e6f19f636b472d8037011203440d5815b07f238c47ff9519062a38846e5815104a61e543d0928d1c1502ae02485df0bca06dc6d48ce11b56369404480d103560fe46cd95191b320544055807f02a6048c1118d4d1b26511425e93d70bda21bc1188db0815706dca8c8d9902a20fe401b8fff062a364c12987950f424a346cb40138012129405580130ace198c3638543093e39a435d85e10812186c72c84550972311c236889d25dd004e25285e10812004c24f86c70ace1aec2f0840909ce03fc0228e691cb212e44e2841da79e49da055c56701fe002435d865b0cc61b1c2a68543015651f40498057198610ec0c18013252627144e3857702d902ae00480ab08da159c33186c70a9a150c24f86bb0bc2102430d841d08aa395c2ca92ed113a05b220ec5670cc61b1c2a6854301fe186c2928595083a51a46d445258ace1aec32d92ed09ff1dd40b6441d8ace198c363854d0a8615542a8871c8157198c2a684448027113c22a8e548013002433184410156004c35d865b0b8a10721d5c4bd1a3902ae22e8009802602ac1d580130b26002469e8db90b8216fc7258e4d08060384292859d1c2e05742db8d6101fa13fc25a813a8b6f149400985930a0e13fc38d86271ca516767268e4b0806004c2c9871f0a0d1496009859310da51da20ece510eea05b43b48e32875700241d58d3c87e71aec363805300ae13b2105c9f11406153c513420580a24d6a009c013001234f42f085e30b3a14943f888690a76360c1028da307e606f40dd83f11a323584724808d01f205d410587cc87e7004c2c5859c840b004c2ce858b001234f41028d6105e703f4abe4205840a39340a780130b3a21a429d8d830fe214942c582f32c32392425e8aa3275616dc0458e4b087a33c2179c2f312de0fcc1028e4d00261674434853b1b0617842f18e4b0b6e1e8c1f8841c840b0814434ce4f10d2368c2d980091a7a167436386630a921fc402085e50bc6240c8fe48698b3a1b1c33182328fe3167433186c70fe2393c2a488690466368a434c0091a7a068c0d08e2919e2547c1cc94ba8fe30bcc2ce8013001234f435d86b30a76360c3f8849b10d2368c0c48e292a361cda434c49b0d764d44a3447f18026167429d8d830fe20bcc0048d3d0082008c21e8cf1030e064c6d18e2901de0eb471347f18b3a004c0048d3d0bc2178c72587f11b46209429d8d83037606f42c58d6107e2346407c8e49022e1eac105c7c3249a082a412c66308811fc633184411c96167400980091a7a14ec6c181891c52528410582f3001234f435d86b309e6100c39b897d061e1e8ca5b8d608f47053c07c862709fe2644a5746278bc2178c25a84bd2aa63922179c7a31b460bcc31384508bdf0ac485b42f38b3a004c0048d3d0cb6162c3f88e4d08ba0bcc38f8e17299617bc34842f3801234f42ce80130b161fc472682f30e3e385a179c0091a7a1674009858b0fe239342f094cb136a0bca3f8c0410cc61b1c0af852300de126ca4285488f77057c20b85228f47376c2ce87a3002638cc0de8d1902da196c3328dfd05861dec3bb82b124c62dfa3d1cddb02da1674009865b0cca1b242f085e3037a06dc2c583f11a32360c9488e331c9202343d183a70d2637f434b92fb048e42da3d1cc2f183e0f6c60b46278b66189c727459d9bb61fc40b688250f76393c2ce88370bbe1794a728a090bdf1c540048d3d0bc2126c726871f1c2e26d4a27459d8f76393c00980091a7a126c72685ef1c9616d40048d3d0f76393c24d8e4d002617bc72584030cc6110c41287f10e2a16742ef85e110d2385ca8e806f081e51f47248d8302e21e8c68c80d7114b045c8ed84688f47002469e947d008202443d1889981fa49da434c0091a7a1eec727849b1c9a1c7c3f847bb904a1fc438a816d0b3a004c33186c70d66153443485510aa651ec25484410f7609d46f88d611bbe385c1958c0090d3) (ReplayFast.packedGroup 6 0x1b1c2f086b31b2e036c03c80c11b5212b42d582491ae60654a6987a10f4a20e42ab8d9b0812369402780c51b2609443d18d9902a7099c92040c5862a529a060c43b00f233846cb80db093e37c46978d9902a6052405887a10f6e046c17794a7290101e62ef85e505162824ab04027a89e00240138079087210ec062846d0181031635d865b1a4633640ca8d07036e1dd4692853f1a2903063638663001210e411986b3095a10ec35d865b049206f40dc877508ca39bc67d81951b1d01e635d865b0cc61b1c24f8497289e10ec2e78079037a06e4119852480f3340469181a719b1009e004865b004e1a4a02fc46d08a1009ea2786c708721acc02f84ad02b6489c07786bb08da01e468f8d230b56240c55e889d2686009c41b816c80f303bc36384390d6612b40ad80510bc211b4913934308121aec0de81b9113a186c1188aa702da1dec551405fa89e011424f80ef1c7a37c40b1805f1362014c02880551a06340468980c51a19017ea2785e1081210ec24f8e3d1be21aec363914710d6017c36486b3063e19941508d0119b2344c6858d1105ea0eba02fc1bd037213c2009c009002601e4060805f289d0556487821311f5017e00486630d8e10e402f81550a8606dc76041558d8e10e435984ad02e610442e781630bc2102435d81550ace119427893010a45055636384390d6612b40b9841101de10ec2f0840902aa165a062c32b0189055603686c70d6612b42e786bb0cb6199444e8dcf02da172418e86930bda0bdc28682a10b6e02ac7058dcb02aa0a3c490431d80da1b242ef85e50d661d8c18e822305e216722e4c65b1be21a4a2cec9770ef225aa2cbc6c70d6612b40b185e1081202ec02286bb0d921b0404289cd048e06dc0aa80ab1c16141e04490b682e710442e7843b087206cc02985e1081202ec02286630d8e15244d981bb015604c43ce87a70f9604e40688089037602ec02989b301e6058c291930102da575c0618d8f1c860e9c0b941558176196c33285e10586382c1578bfe818715cc97640ab99e6115467d405f801210ec05d804500be014c07e81b31365017e004849f087610e42f084090d76198c36384ed00be1e840988cf308aa33ec2e481b70a9222742c8405f8012127c2f08409082210ec21c8045015611b411886630d8e150c35d84ed15422a8c2b58e5b19f6017c73540ab893e178420486c70d7613b421c865b0cc617240db80aa80bf034401b886d02b603bc02480bb0cb619941fc805f10921e8c6ac94cb245a353c6a881f30186099c1608d550542021414782af1241030e6a887ef1ae21f348a5405f82b603bc123808500aa531c02f824707f2177c2f086430e2a140c28385ab0eb103062f08409008a1aec3638da5089a11546d38dad082210e421d8ce1006e034409887a10f6e21b4060849f1b520fe40618d4d09da12f44248145154a091c28186250e2a17b46d840c381761f8a060c6bb0cb6198c36386b31a5e12b403185c51a9a135c0e080ab8a92167203cc01300f20024a27843b0afe454467940798026002432d85970f0601e434891510876012467f83fb19ce035412c80ab036610ec66e80c119b604fca8040c188763374208849f19ee52a425e8a9481570354208843b008a337c0558cdd273a1eac3db87c3108102ae66f808d04b203541fd80ef009202ec02987a902aa26cc07980fd19b6535c0a48ce9245a098c6728ce3055e07cc060914b0fe61eba03cc0ab01a2035403c843b19cd02ae05587a10f5604c403c843b19ce030c15482af1c1a339203cc415017601e2055c41501764544426807999ea10fc03c88ff2a0e09843f880aa909b1f0c3db86bb0cb6198c3638439087611b4119884d19be210466e81bb0eea33bc29f8cfa9083018c07c8cdb249a2102426c6bb0cb606cc0db8cfb0eea1192420c49f19ed02ae20a865b0cca33d421f88ff00f2294c05595068fe337941578e028f9b0abc1598df88f470fe442047839b4e10ec8a88ce08eb339a425e8d6a8c4f0e143ad459788be513a227c663088904b63ac8d9a8157098416040138012004c0558d73025a10ec6d380d7089e36ac0c88d2f093e36a42d484030afe22946d2457f8bc21022227c497094a048a096cd7319c2465c0ca84a51b5502ae009859500120b440558415082256ca055c0790d8e198c2a480bb008a1aec33286c9088a03bc055849f0b9e189c44e816d025a1ea4042844f0b221434948857f02e2262410989f2825b03bc35d86c70d921b04359806d1366273409c9147240e190439a40ab8bc2102436380490176011435984ad015601b412389b301e603f42cb8d8919be36140968d4a8b2f165c0ca8cdd19e633dc25e83f90b5652f22cbc0491cb233e47348d6b025b00dc06883f9028a499492640ab8d8e1acc2568663088a03bc03c85e10812152402287a9025a0214a5485970f0639647348d6b097a02ac4e98171134d1e0e02a8197032a33ac66e8cf319ee339418784bd19d20cac4c245978d8e198c2a480491b12337c6c28d8b1a960fe401b80d10356051425e8d7d13a60c3c18a85511af635d4129879680f30114363807f00d601e40b185968e3b15443c1462799be362c0d38d2c883b107462a855318c116de35d865b0b3b1dbc2c84597ab5a04b220ec5550aa23162096c6c70d660f4c256815b2a620492055c6650d92))) (q (ReplayFast.packedGroup 6 0x10ec66d8013092e523469a80df0826011403f8d3702ca0eac0b98d3301d2340409882af0f3a1e9caeb407f87f6002402f849f1a6a096421d8cdb006e004c24b948d009e037c6a2814d27ba14ac3d0859b026201fc6a38d01038634b20b9c00900be127c69a843b19b6004c24b948d0826011433285e102ca48b4699860302e6340402889b9290e098c698828f148905ce004805f093e104c0b28045245a34cc3018cdb0026125ca468d350cb619942f080bb02620abc16087a112aa1fbc042914b04c607cc698413d8b66004a091c00900be125c24f80130b663512072c3fb254d02ce004805f092e127c072801280bf0024168805e80ff061caa4406581ee535a02fc0130d8e1acc03f84ad0166017c2a181a1030e067c6c58e2f2a32048c059801300be074c0ea86c70d66002425685e1006e06840c38e691ce6387c6c584070e42096c1248d23009201949538873104e140c1a582ef081252dc1d7405f81661b1c35984ad0026017c01b80d90342061c0cf8e691b1638bc0a782492a32348c70f8049024639cc203872104b64b62091c0130166068436386b3095a061c6c582491a4602240cf8e2f2a32387c06c9497018a38246f58db71b920abc14794492519017e05986c70d66002409184ad00fe004c2f08cf719f2053c0c581a319be33ac124951919b233a402480d300be03140b98db7027a1c5496c83f9081233ca09ec46d0e3e114202fcce919ee1aec3598cff0e721c8402f40b38d8e1acc0048123082212b403f8013027a02cca4b847103b233e42d68317045617b49209444845700240098cf90b5a33940268ce70496165c0a7826502e614ac1fc857f19e50766009807f024602cc2cb9497027a00dc30f8013029e00242ef85e10d6611b43ae840908ca16e45408ab715322af455c87030cf219bc36b85eb111e217430386dd0c0a08ac1fc87968167048c2388013027a053c004812308221b1c35984ad00fe1aec2f085e50b2e0764120961b048e1ce43ac8625016652a475d853f29561d8c12485568167004c03f8123001204f435d86b303b2586c39c87590bc248540b985e50482091c1228597029e1b1c25680450166021c06580ad0bae100a0ecc13d0d8e1acc0048123082212b403f80130d7617840ec8cff19ce0c743ac840700a202ec20487390b3a49041a994b683b3531c009807f0b2e04f40a785df0012048c20886c70d6612b402285e10bca00dc0ec94a91d7614fc2328791173236bc14580ad0262021c045825524ee048407f822529c109562ef85e500da0144110825483b3004c06c8037029e002402280b3010e02b46d787d903b216b47398deb080e2d12312ce0f0c4a3822201c40313f51d8e01b85df17321e54145828f0f423b9caa48d748eb333fc67c86258b5a11b4a6645d78bc2013c02484091a35155e01b85df0f2a2e643d0828b051e04c47738d0a880700242f08402845f003c1174403881214fa18ec6650cb60b0467c8cd919ca0abc2d6846d14b10c5e2368902827b1b1c35984ad00fe004c67b80d90aae1e743d384031c0e04f468f80d9292e379c15795d6827b048c00484030d8e1acc256807f19ee004c734805101d209246c48317027a0c74227c26725590c5e00985b3062d100e36386b3095a01fc67b801301b2155c6d785c9006e39b4201853f2736379c2278b448aaf02b4098808b1a3e09246c4444f99ee19942f08d43063a0c3ca6582a51c5a371c1498a448807048c03f8cf70b9214fc7368e57009e004c06c803700121b1c35984ad008a01542278d1f01d209246c48e070116096405685570f4252dc20195ac889f036401b85e10bca04c43d0879d0f4e100c11f82a92bad100e123825f063a4f721d5c65b0cca17842f2825f047e4c349164123889e01fe0098009087601fc07ec0e101be380a072c0e51b1606146a240e58316067469640b380a6226203fc07f001210ecad9407f80121aec20a8123016601fc0ae88bf0bd902ce00485e10812004c072814f00121054091843b293e02cc72a8e59080603f4036824704c20994a3e8de11b863614026803b031614aa059c0e50012105409180130876527c0e886bb0d8e02cc1d580fd1b0e0694a3e84ed1ace12f42eb89d487570fe4027814f00da091c132947d1af235d401d94ea816703941fc804f0026053c0048415024610eca4f80b3031606247318e2f018a372401d80fd048e522207ec5ed0e2a234a059c16707f2013c009814f0bc6002420a843b008a17943ac86250bda1c541d5805301fa02cc9564625848e09943128dc48eb30fe4009814f1aae11a2072c5c901ca395a312c03b0a5517262bf800881cb0024091801303a210eca4f85c928fa362473083f708d2216442f87a7101a045c68f80e521424ab4145824705aa381a2e4ce6100a2015c68f8e57089a175c4e443ab91a6361c72a83ab1acd167666c8cf719f2337467982490b5a12f40138cde8b2f037c06c8ce68aaf149429587911b5e02b42a1ccf70b5a33e229fd6211cae101c72f4525829e05046b4425582e652ac6948d1f1a46342c66c8d031a36101c0a785ad04aa036425e879688cb013c0268de0875f1d6472c431d829e053470e4173807600dc67140c19cda538c72f40799ba64244709402781f252f2009c0130012009c684944f1c7a10ec6708037082210e46d580e900a2) (q (ReplayFast.packedGroup 6 0x4ac09780f92c49017e00483c701fa1acc36384b10156047ca2780e10032016403c9147096a017c09587c1107e02b4061c0ab00ba002435d86c709e206f49f7812c80bf451c0b184170d8e198c11994e50d761b242f086b301e603e402f812501860e6418d9435042e485402b820b198617b409681b71b22180c6bb407980120f1c07e86b30d8e12c4055811f02c60384a27805900ba016c38a850d03ee048c09683bb00f203cc09282ef079204c64218829069637cc06a8d1280f304b407086bb0d6601e439a412d9bfe035468d4079a92e00241dd80e100b2017400483c9107a1efc0948d3900f1048e08f80ab019e058c00c803f00a249ca08fc0d701fb513c21e801881c3513c00c843d01c203f405541158b9e12a207ec009078e1b1c33286b3075a0a7ca6584b081c302ac0b0944f0032033c00483c70d8e1acc05c8021005210f425884a9024a105cadd40c39c12035469140b181620022055c0130186004c05580e10032033c36386c901fa008c014810f0172047c08a841902a6004c00c80e1015635cc07c80fd019e00a405c811f022a525c00480ad1b4a0eec02c805d1a76501c41e83c8822b004c00483c72792045208fc43d1b560a7409641158012004c00c86c70cc610f42a48dab1ae60f1c2ef86b3022a15542a98c99095217140e441159b5600241e386c70bbe1acc55784a90a4e153c6d685c5156d03f600980fd003102ae00c801301fa002400980190156369c21e80ff01630f1c35980b08157004c05540e18026030c00c80e100120f1c36386b3087a045407f84b0822b004c07e40e18032004c07080fd80be342406a8d9681c31b1c331801901c200a4364810f087a15240098dab019e02e4a728d7300120f1c2ef86b30952048419d80fd022a0a74a65924f1b3634ec0cb8a84822b03e4009805900ba00241e380ad1b4a0eec1e4883d279237c41308d3b280d03f62ef8ac3194615442938cb70b8a36b2070c0130187369c055c0e31b2d017e01f85e50bc6081200cc0ab01b6047c00c80e101ba07dc6ff8d5501b6381c25e80090776034468880131b2e1aec32d86c70d921acc08d82491af203e40de805f0186382a06ec6bb0d8e03f427640198156037400c80db1c05006608f80ab01b6034406784170246058c6888051015a04c49398075003204546cf80cc82631aec3638b67037a13c2091c0ab01b6004c6cb411f8156036c009811f0246173c6cb412381ba004c35d865b1b4e171c732877502da1da471c411f8156038406d80131b2e00241e386c70d66173425440e18156036c06e8e0281af00241e3845c815702ac679801319c20384a4e81bd19b2035c67a81f701fb102ca5440e199f61aec32d85d919dd02ae66e86bb0d8e0f640708cdb01ea03f42b384f1023e13142b3800907760f640098ce10d76196c36386c90d66017c0558cd9036a030e3ba88bb018605b208fc01319c200241e386c70d66046c2e584b08237537c00440e199ba038426280fd99f603f400981bd19c103860708cf501c6339a070c0e101fb336406a8ce681c3004c670800907760f6466e86bb0cb61b1c36486b30492337c07c805f037a33ec27888bb01c2173406184fe81c300241e380b38cc6111a02fc05900ba017a058c6c7096102b62f085e30c29017e02f812a81230eec1ee407fa84e04a202fc7c510960f72009c0df01c2165c7018013087a3822009c0df0b2e0d04028807f0a9a03847018013007e024493b80f300120f1c33186c70d6612c4254947d023e1524056805f1c1502b620b803f0122016402e80cf0012196c33285c5293a03346ff82bf077637e41d583c91be616dc41e8329096a1efc097407f833a062c69a947d1af1017e2cd81db0fae1efca5784b5098a07dc6ff401380a200fc0489277035e35540d28d79030a004c9fb87b50fb2076a009cd55038a169c70540098012004c02f8597087602c202fc0b30012017c24b8013093e01fc2ca8cf9291a02b40a39248816704f407e40ad81fa004c03f81470072002402f8497093e177c2f287d90fba1ed4056948d0166067421d81a51cc635ac2d2804b01ea39bc08c949d05de50741fb92a7048e088c6e482511c1102b6004805f00fe004c3da93f701fa125c0568063023610ec09181a51ace16c46b5412381fa002402f84970026361c2d88d8a823703f4004805f092e004c67c8cdf19ba166c0e08cfa81fb004c03f81470072002402f8497093e513c21d8597291a03f42e4811b0fb21f6c0568ce71b2a33ca08dc0130012017c24f8497289e10eca46859700fe051c0f040fd8026002402f849f092e513c21d948d0b2e01fc0a3812301fa54ec009800900be127c24b948d0b2e01fc0a387b5015a046c67482ef05ea529c67140fd8026002402f849f092e513c21d948d0b2e01fc0a380fc8247004c004805f093e125ca27843b291a165c03f81471be203f667f953b015b36bc3da91d3015902c607e801280ff00242f084090026002402f849f092e198c69f807f088a02c405981a51a56050469a80df1a820fdc6a285b108d221843f081de8163002402f8497093e004c69a80df1a7e01fc6a083f71a8a16c423488610fc2076a03fc0130012017c24f8d3501be125c2ef85e50876523466d807f1a9237c469b814d024607843ec8daf01620a2c1478a091a6101fe004805f093e) (ReplayFast.packedGroup 6 0x33c1bd838503ee249200dc1d500e6033c02286d70cde001c098801b12be386c1389579070e246200dc1d903aa01cc06780450dae19bc098801b070a09bcabc877d074657844a5401b83aa01cc06780450dae19bc00d8131007e010c15d875b119e47ec71b82b9123d0aee03980cf06f60e1c47781f780361bbca8886bf007e010c3b78661054907660ea80730036082c06780450dae19bc0988957132e09c41d19579070a0aea0eac54d0416006c37781f680e7082c09680cf000e27044db877d2bc226aa038c9411bb238da022c12d0036010c022807127e626ba038c01b007e010c15c81d5019e006c021804527e624b41c2898f1c6e0b741d18831105e4af4972807104162862038c98f000e01d4039807100ee4b34aae92c31429075600d8131008601149f9894e825b0c5c00d41239d020664785411f85664262067c01b062e489c09889591376266c0678e3710624af40038a3703b2286c08f870d0e0e28949da8a2c823f489c003889d146d033e91389bb007e010c1bd82a7126a0e0c48940419ed2457c159910c803f3dac1579110803b11e4299401b8416006c020804503aa4a7444e86af0d7a04b4091401b803a006c168837b003e033c0988957136e286471b8dd90639033e003813100e601c403a8077067e1be40ec894f135e0e8cab38a1525864b3200fc1d9131d00761689227019e007400f801b05a2489c00389c1023e0e820ead227000e075208fc27105b6489c0038a370cde1b6c1bd803f00862464150866b023e1d6c46791fb06ce05c44fc9227000e076c98f411f8a9a32d200fc1311279007600d86db0bce0b441bd80070262007403a807705b208f400f895f12ae0cfc08f928908ca247a08fc0070262257c30f86210c32254a00fc01b05a20dec9138007003e28cc067c4690741007e91380070262007400f8077067e1be42018a37138219bc1388e1b2ace0c2c514854d263e1a0c08f80cf07d2519a201c6f9067e489c20189bb0746559c9618a2488070cfc03a8131003a08f416c86db0cde11a420182092512187c31093b10c3238dc61744038cde1be419f80750262007411e82d90db601040228a1d124e4afc2018e37061624c4417854d0c32220497884aa88d3179c03a807708cb38049618642803701d4039800712f611a41ad897312ca04c400e823d1276006c23292c326ea25c409d822d094252e44b644a180ea01dc2f386210c86408c4fe89f488d3001c23442d184160b42234c95112f50b4601f8043054e489c003813100e6006c00e807505a228cc4b98933145a0e2c11e835b132e076450c8209202a4dd409d42d1a44e001c168897b12ea1a143be92bb12d10b46168846902462272234d5e105a300fc02182a7000e0b4449c41d583aa4c7a168d227000e28dc1c5813112be01cc038801d008601d403b823d133e0d6c19f90e7221e082411692cd05a228a2232c6af000e22744bd445d8332061475b42b584e20ad2209c6db26c5100e098827104de247a1e5c22d1781001e913800687930e9c13894f6875f3f64774819921450d0629e8182835f1a0c8c74007800e06ba19dc3a9041208b486b41af83aa06ba18ec043008a17ec168861f1282288a18bc04100861bbc1c891ee85a3010c02295be857700fc021893305730e64153425585b2074a115c6ef06a21cd2106d34b1aa64772098c1310417489c00342058e1218b439941e18dfe3b820edc47f0ab2564a098c13103ab15848d04131826206be91381af0eee1dec50641af88a21de4516413182621a1c0d786ef0dce25ec51b81db0a9a05b40ea91a113f2153c50841af826206bc0f081f70ac24c7a0fbc0730082011403b84ab09624684a1841e180e60104022807724c2159425594310961076e09881af1466076450f86d3240a267c16c833f2ae507660218045277907562ae8cb5030106be02080450dc206bc23f855d096106be09889f9133e04c402191e5143e176c022804129de279438281af142215a423c8745289a28dc2a786d70cde2464397897b0fee4d1416b89c103ba580a0e9c5db25c506be2b0881882e70a448724131a42204c4905812380e6010402280770d5e048a09ecfbf1da2063482c41318082011490592550d5e1af4096c11f0b7e12ba091c6bd0e1e148c257411f8082011435786bd096104567e08ed320b503f674d8fb9030e3e92070c6732b89033e02080450a1212aa061c05500a219acaba40ab80aa014415e409d81b60a3c10687eb0fca21143d083cb002202ba04dc0491e4a0134810904d1ade35b404d80e9013a0ae415d866d29f21a5204ec0491e4a026c074807b009a408482682430c26184434a409b809a40848268d6f00923c9405580cd005a00ac04d809d247e508c1f540ab80923c940269021209a35bc6b682b9057619b4a7c869280f305dc175938680bf03a420594f107d5017686a93690479016e24984a10d9901661098a848033004c00c8d4d0d76196c02d8d03037a016202dc01901aa355202ccd6d0eea05b43b48d5c803300241e386c70d6602aca2780190b9a045200cc0e1289e02ac00c805900ba016c0678009078e1b1c359805f017242842028029087a047c0b184b1024a0bbc0e7949d025a01e41dd914707921c540984079819e006402f80e1096a101485080590cb619942f085e5018620f416187bf048a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21145968aef0f322ca410987770ef62be4595929716391e664228b2d244e2cac3bc8859163907b60f781ed0f321edc2e7869890b324bc28b88590f3307bc0f687990f6e11cc34c48598a2e24bc94c884d88ea11cc18e83b6908b211456c923d161a1dcc426858d162d21364228ad9109a570c58e484d9606211456c9211165213dc905870d164e11e43b985670cf20f6c425c3ab10ca117c30f960a908b2bbc3b985670b0e163c2c68b1d161a2c5c581884510931c1411683db1fa62f02422d2c3164d0d9613883a706c9210e36684a9078e0022420c2eb02ee0dca41ec67b2a1d13163cf84c5251d20ee1328267063d20e63be8c9483a70b6c0e9481d8c5247b2402d33909591f96286850908a112ce18794b6801f035440488050fca1e9c259800f0179206671d83a507522cf23fac2772b691fce18d82e504791eae2a88bc68ecf03e40ba407f84964f9c3d580bd001a003c03f45e78d7e1d342f392510e4a4362328c3a727210cce37f870b0a1a22b423e81d50672187c19981271c450f76201886710ae0f6c1ee44038ef2100a315c7090c561b7c39a44038fea1fcc473856d0ece194420195830ed61bfc5a746518ece19443fa87f30ada239c3f88897171630bc1408687268a0afc6c08bcd249e331c2cd940116611d9e3fa87f30ada239c3f887668ffb134c2c846518fea1fcc2b688e70fe219443b3c67f0ed61bfc8028c088ca320643fa862d0fe6239c2b686510ed61bfc3fe46518cfa20643f98b630ece1fd487482390cfa19443f98be5035e18b434c840b21d208a434187090c3a207441982dd0662499c19c837b0a0a0ee40b180ef010920663f9856d11ce1fc44198c090dfe1dac328836915911ff637e87fc8feb1fcc3bd87790fea30323fbc77b0fed1fd6473877b0fe61de43fa436985ba05c41b447f38fe630ea033c7090c66019a3f9c5650fe5202e5c48c2f11822f2a3fbc77918dd1fce473877b0fe61de460687f58dfe566463747f38fe61fd43fb87790c5a1ff60ea8bee8fef1fcc2a6856d11ce1bf423c876b0c9e1fda3fac7f30a9a15b447386ff0ed6566432787f508f21fde459887910c61b8438481af0c5a0f6439984f3098d1fd63bc862d03aa31423f9c56d11ce1fc43f986ff2b321de463547f38ef215b44738c090fe319dc44147ef82a253d23f5c25d28411fa637384ae8da71b4c46287228fc7079c0f18084878b10941e247e189020f123aac037007600f401c8fcd1d2610fc7e546278db21f820f4c6490a5907960f281e901090cb69e5832c89970ce439d432d88f215ec1ed86fb0e82565431391f711c61d544319349065a132a358c3a90d611f8601d80390702551a3eec6ab06cd1f6e0a18329025254fc91447d981b6092c4fd883a8067090c122808300660faa1d5c70107b619e42ba842308f2469422b4007800e0eaa3e6c00724e51f0600389b888cf001c23347bd800e4ee23dbc007136104d600381348a8b001c2a247b5800e57423d7c0072b351eb600395ac8f53001c46847a5800e55c23d1c00723f90f9e00383e685cf001c17347a1800e34823cec0070f791276003849c8f33001ca2f4797800e52123cac007290d14de0038536890f001c2434791800e27323c1c00713651e0600392c68ec7001c8e74759800e49ea240c00709011d4e003922c8e5f001c9104035800e00d2042c00701091c8633f85008d6308b43134691828614ca346d5ed07520e9c5ec46898dae4732313cbc124f25652312c2432666098439d46198bb61b6c16c89448c2b1a34344823e8253050c09444ef8e1e13ba303c171241d11962329072877b09341de46058aea2c822fdc74120c517e62c9924a8a031bf428045e78dd657522ecc7452bd5175e36c95728b931b6cae945c78db24dca2e2c6730c4d16fe33f87988b630e8c3a9409187ea0242021c40d008516b62f1880a8b530344aeb45a58dde4caa2cec6ef0f010c6e377831a86431bbc19044db88fa136a04dc04b0135166e1c993b68b2f1d0439745958df61ff22bfc6d52a7907763a281dc8aaf1b6c94445438e8a50aa29fc6d5149914f636a937a8a6700f499b452b849e1fd2293c13f01ea131400894c289ff0e3c1c58a7889fb11f428682b882ab055447e44db80ae014c286870b09d9128602b8053090a1fa2234c41507ae190a232d215080718b439f431f8dde0c7a1f6c59103863b321eec67d0ae611e421191f7098e16a422b43498c623ff218ec007240d02fe0038c3c80231eb442580bf00220f7218bc43b087a12aa185c47d0e1637a2168c3db27450aee30286b108ad0ae637084ac852f188433d937e852b0934195820b869204bea9f812e83ef0ac4157912883b33d947aa82ad1f01075638586e125ad01961be826f05b6082436d867111ae23544678dd50ff220448fd91dd052a57dc14b937305fa0d9c2008257031a0524032413189864a3a096c0070d8a4b1c94a40cf85b20cfc2094031805a00c40c140b584fa02d415040778132060c0e1925680eb051409540738c6e17e2022c00700a6349a021c4db277e00c41f6403f8652537200dc68308d618bc3484007800e04b400d803f13820b744cf403f808a082c96180770bce01d4934401b819e011436b866f0bb61d0400381d50036267c01f875b11aa571c44e9375130e1bc427e8982807f001c00d899f00e6) (ReplayFast.packedGroup 6 0x3f0a49ec93d033a3eba58ed08f200606148684b17a97e36b250dd1f5263a4a42449d073048a0b9418d4115822a224c50d8eb3034e3e7250dc19503223a423cec79d074248bc50d4b0d908222d40924b039e263a240c68f2c92d300ac0fd921891df23bc2a7896915212bfe8fa931d25092be692b818295eb08b49cb4aef98660dfc5e14aeb8cb6124424c95a095bf25b41078aae81bf57948ea86bf2705036606f80d895b3104c5bc41a98352274c0c8905295ab07ec11e4ad3a00e0cbc83447bb853619b222ec45d209d11263dd849f08911e4635986c90d8e1e424dcd5171a11224e44981150316068474740df81be26e2557c27905411fd63fa9073054127ce195832f226500fe17a803e930708b47a4844d22090fa64f983e891fb01bc03585228c6b4ebc291411782be1c1c3a5876f0cb6045a315c62b242904564c1811483ef18d404241d983ee076447e915a93a706740d1818b1f490c1e183930e850b0dac143828513a5013e0a1804e885310a40514aa1829214ca50fca1f155e06840ce8e9695172a2c5698fb088bb2a8422e81871d2d2b4e0cc8ec4944328847894aaf9dda06647ef4aa588024bf24b6c75912da1f8247ec2b3221123c647e88f08df3063c82d407f8dee1be437a8bea809f0cac03f404b8096013a0acc159020918560fa86149307224c7d681871d41067e0b2835a81fb067c07e898329b23e72550c45d1f412a5604193ea951706140c38ea494ff465c67095ef19b6061466f4a2380b60c245114a4d9d5e06647cd4a4594de2af41c08a8c946f2b34547838114e907de0fb81d8943f429c50f8fb487572d7c5b48b7b07562dc2152c6650549045e08b95268bff1bac2ef849f0bfe057c92393c500b528ce7f68185210528b63a5810d0b1a552a514cfc51dae063482f4a25881a0fba511c15f256128860cc819d1d11287e0d38ec8943b176c2ee8cc894370bac01a4a19a06645d4197910e942b00bc12247e18fc200d2508c1fd048928360a494d693773f6c89c82f521c1027604e8e7c809f013c4dd4a07848e090c46349fd807200ec01b8e9293f727ec8bd9045065644924fdc9fb20720c9c80f49fb86520cbc88a49f986520cbc88b49f587d627ce2f192dc93d7012c4f549f184a2095c84a49ed93da459c1fa916c93db10041fd916093d701340248f1886030c0436649078b4e241a1a1c34309d927963ce810e868f0154042431981f20d1a10bc217069a0c6206cc0d91e6a0344764421184220c7a4e9c4810962043c4b640d981b2034c74049cd8836148a4e3cfcf05663c2a37dc6fb0ed526de0a389b693830a3c3cc49bb80923c824dcc0d501b639f21e1c3c3096126de0a5813f201920fe0a0814f1f31039602780e49047035406d8e82820b041409d400b807a0d2c4118827107e002c95349b5855a0ac478447398e721474286813a8fb703e43ed49b38ae215a455a4063917a4e4c03149b182b2148a07ac0f52a8126be158846e8897112ca8249ab8ada15cc5ef8c56933f0d341d846c38d861ae420d840f09cd266e1e9895c932f0dec1d8434786520d1a0b9c17310b51ec63bc8894822f0c2402d4091889a045c3d88090932301340248f32931f263c89e825121d5263e129825721c5231e463898f04b2092c88c498f918e43fc1279140918f093412d825722190d0e0e084e6807f04fc194803f2a7e0d0a0cfc0fd033e231a4c3c2db06fa550c2ab4983831e064c74840fd9b6a03f203fc2af00fd149e22a8526852b050c14a409d9e6a3cc47a08f33013a3cea4bdce811e16063479449759dca3f540c6907092b311544ac49738ada2a824b8c1af185d25b61e7803492d32a141d18a6091fb23f41c2891692cb11e496495ce88b70f6c36e95b708b525860b080ef017d04b6364812c92bf1bbca8a495d88fa142c25747c180a21f024acc0d10a4d255e02b840f02a517ce2f9913126c92556074805102ca02fa4a9d0f722fe0bd47fa494f9f4e41540cc8ebc90c343047fa81852115216e42d886092970e8c5434949a0021ca4256493fa0fe3ebc17a9064927b062c0c2900292770b6c16e8b9a927302040928804926b2a8c2bb8aac92672da42bb8b708df71bfc37d86fd17d524c62c881c8923f0b6c48f486190c22bfa497c18d030e3eea496caed07462b5a493c9271e063a8c0c88ec2924f249c84781a71f5d249e0c6819520052496286847d0e1652dca938921a68e13b2073d463039e07240738084923f0b645eb491980aa09840424227844e51041ab873a922707e41124293821a1b349848182851b06d41da41739df605cc14682931ddd05ce0b98ede920f16ec2dc91c691ef0ea452848ef956a2a2c1d28a7e8827104c92e91dc91bb1c2c6c648db97c20e9463148d397fa0e9465f486195aa0ea4575485b90b62182468c03d007600dc76e48c5918a30d460183a3170123164628b5107522f5a462c3a7074a2d22452d473057d0cc637f8330913305c45c244cb8c3e132a44bc253120d0c96044832488c74bbc2314883aa5a54c40c145e9a35a47042f490f890df25244c485b113e1118e23185f9194121b65ee82d9174521a6802863f0d0e4a6caab847100a2219e3db831d03c60eda430caf507462b7a42fd4b70391216e1d383a515a51f768f0928102e21eac29786570fb921662369298908b078c0f387b68f33)) (q (ReplayFast.packedGroup 6 0x4c0438a80ef02c6518c3db8d831f92562c2a5870901de1a4c2318687118a42348c0915d2382364c0e78f83027602346b0802f055e09148954d9383720334825802b01f20914aa0832b225536467c1918122ba412c895804f81aa013a6c7c2b10566442a6c6c257135d362e83c8eef031a3f826c4ceef034e45ca6c3d0b71f1d361635f8fc8929b015415e894c846f08dc15e4d838d6a1af439a4d7b87b6259231dc63b228535e68408feb031a3be26bbc1b71ad2451c4a88d759aea47ac2c84d758aba16426b4d29b1ad135c66508171186935a66b38d690d3218b44a688448787551475d83c293934a441d0494d940627544c68a1313921ac44a64d6f99ee4fc26b6c7250d3135a64a88d6799762d9a506c83f136e3efa2a4c25701aa2832051c287014514de29b854890871acc36486c710852bde131821e920f359c4838af69acf241c86785a3218d27064e08b390efa2cda4e0c77b0ef22cd231dcdef21de270477c46398c7618e40424d639ac603540688eb69ac73ca406d8e7a9ac3096485b4415882a24626a4c0db01aa3a12203c3f9080e46d2393c72d0e4e1b3257bc5b50b3e432a094c32902510e2e6a48af70715356e13d82a29aaf1ac465e4d559aaa2afa67eccfd08a124ce4998b809aab2a8c2bd8a988e432bb43908ad695ef35241c6838f15c9138e2718aef95de0e3c1c38af695df2c8c1c18c328e430ea43904a45948a2bbc6a9ca45070e0e345ce4d519702353e3bb8b7e9a5b34b46624cfd99fa31746968553184a084c5f944e3957a138c5214d4b8dee32121c5ca6f0716290a6a4cb23157a0e245e14d4381da350a6a2c2b1055a3d4a6a1d31d27b135063bc877b192504160ab81049a7f0e9c8e5437d952229dc1be8a488beb17d405c4beb95a213fc5254ba3abea2e8c1c38bd4857311fc15c4b538ce62faa56ac25f15a92b861c78ae094cf0e141c58a6680b32a4402c8acc96972e1c5a58b5304262e0a69ec6fd0dfe2fa20e9c74703a516be2d790c89a5f34bc6984d3b8dc24c4269cc27f2bcd0d563bb845086a70d541a94d378f6e1cca69ac47108d60212698cd310b3e169c8664d338b6616ac85f45af8b5e16cc2d590c69a5f16646974d31a39216e4868487790ee5662697c5ab0b66433a696cca10aa62afa62ecc5d186534ae7fb918105ea43e2694c34d042114ae157852a9a4f199436487bd2521348e2a8855519b134865c98dbf1889347e8468ff7031a3c0268ec0b512d9346640a840512793456074842f244a0332689c47101e127964f2896c84230b941084d119fc206647774a4d949a403a686c29b27b123ae37988ea9443288479f4d0ba49e55ec90a4cb58ef632d2684cff52116063477f4d07997230b41098bfa80b301645684d03aaa21ddc62e4c95986a2f146018cbf192a2e0259dcc4d1675317662e8cc4996b1df465a4d018e2257fa67fc2d907524d322e4c33f0b91339e6738fc31daa063482e4cfd957e33e65408213151933de67a89f193e20ab41588e7e93e327c47424cf5936a0634678ccf1055a0ac47934cf19e560abc83549b5936a3f441578f0e99df2e4433d8cd299cf339c7d781871d45339e0cc81851d8533969d98a8e99c7300419f8bc2906f20dc55f4aaf8cd60a1caf9844708e202e24afc95f0efa1dec568495f959a1de456742ed85da257c5574cdf8d0e555c3494b3b84ee1cfc3438b3a95bf0ff456f4cdd8836105c34a4cdb986a2f145928c032abe32e266cccad2bf632c211dc2bd0d0e08ec11b92d29977106c20b86988803002420083f51cbd32d66228bd51726304466a8c95867e16c262ec21318012c9e59390a2989b1a1c0649368989710bc34b4c47a8261a5a2ecc6890cde176446b435386a60212283c2b10a0d30f634487989877478c3284bff8ef2240a5f5c66f0f3112862c584a0873b192c97f406591ae01941ce4bdf8d16500a287c50b0a1e54b25e3c40107f646a25d6cb1d16bd2e668149133052a440a544c21316910f9e1f3950894fb2a7c54d8a89042629f24afc95f2a5d0c1e132829d060d274e8508405039d004645e80110f89016e02d893b8d6e274a449d3331125037e2c380de90db1d14a304341927621b2050c0a106812e3609f9414842f0e6410b483f828e20fa5c5c4252a45185612e861496cb163465d4003828a000a15dc679057512763a7849c96bb2b5c5bc8b3f041a2dfa3ddd21f1d59025604a87ba8ccf199c2234a3f948e29041098a3e968b071c26b81ca967b1abca7e4b3b92320afa596c74f26c12cae3a7836d0f7a1b32594ce7d034e3c1a593cecf051e425a590d429088d2c7658e85730ada2d7258ecb770ad62d9254bcb1d16422a7c2b68a96964315ac2b98ab4963b2afc54c85791559288e81e8f751fce464c8c58a2323211d9e046876694470fec29349f1855e3b8a3ddc7bb0171274e36286c9144526ce65e8553193525ce02b803509020efc25849358dd650b2129c9f12126094c84f468d8d1a24d462183a3181d24d63468b908df3055448e42cd8aaa15445ba4197832e2afc4d98aaa832f24d44d989728317062c0cb905d0346423a0cbc189032e43420c5d0bb210e062c8d341a9859a06a437c8fc103123eb237cc9d3032e3e720d4c2cd0352066c37c42cd859a3ee44e98fee859b06a485c81852109003e00782cc927b2c7449e905d0322) (q (ReplayFast.packedGroup 6 0x1bbc25b8cbf0bba318c1ba889b128a11dc23c8dab194112de0e984510eee352c3688c0305ba32143a392871a0e176c33784b7194234b423c8d0e896f074c22882190eee1d1c60182dd0536284c25b429b8eee05b464286d11a960a6c65f85dd18c60dd444d894508f23284a868ecd19be0e84146429b8eee2f146018c851a964a1c68385db0cde0a6c6bd8ca085374a1c683877718062f1419f816d1426543459283a10bae34e42a2421983a6114462e81d308a2352c3bb86d1142632145c0829b118a300c16e8e37043220c441792bd25ca557465f84b78d06006c76692570f4a0f8e0db83b68537074c2288777170205b464286d11a9600dc5e282db04320f8c65f8683118a300c460833f105e204417d811121b23b3492b855d0302336c0db83b5053614821f1c2db21b23b3465c81670dd2318c41892bd2c0d08663a38d71194234b43748479105e20cc97092830ca600720e9c0370dc2074c10c8cc5006e1b841028c01074a33146418cbd07c631843f8927906e908661028cbd16fe30042d88e37067220c439d92bd26b9074e01b81d303c31b84102943306a24d44395873b0de2187c07386e1118a0864337888d113623840f08cbf1702250460141e1896e078425f87f1126615dc4a08bf2897f2dec64d85770ca107866da81e0896f2fa45b4894118fd078644788cf03c108665bc8bfb00e232ca0f0c66f0dae1a242f5854d078e34ea0e9c0370dc208140e98a13190a05b45e28cbf0db207843438d811972369c3448d2d08fe36aa0f0cc030e0a0d043a38b81118a09c446081318cf608b4418882f0f3e4af409893f483a700dc370820503c21a1c9af81d313aa08620e9c0370dc208140f086871b0235a469e874703a60e9446988db172a2fec2ee837505b619bc44d8945075711dc935888c83a700dc370820503c21a1c6c0935f0556074c23185911c86467c1d0864d26ce493c686942886eb559436e41d388fe07843438d8105561b8401b81d313fe36ac2ae82b98d76210a0e9c47f03c21a1c6c08d69006e1b84102935f0cde13040e986890a9a34ec15c83c7022200241ba896b1b550dd616d8375111e203c2f584cb05f50dd68e883ab0fe2059c61f41d39a7a235446791d123f656543f88ba50ace0b6c0e98363096e12fc0b391af1db20dd2260ca0304331cfc100c63f10cd078601b86e1040a23140f080730c6e080439d83390982171c10c880f1b6a2da2260cb95167e16c45df41e1806e34f437082050e8e07845f48b6918fe31f471b8271045a19bc3c48c4883c335a401b8d3d0dc208146dc8b79177a2fec65982711876177411681e109821e7a6dccd69006e1b84102866f1b7236fc467875b0aa626cc5b88bf30d6210726dfd1d123f6230449987f116f5230671b88c1172936e63378d691b6a223c467875b0a9a34ec15c83c70bd6187c39d90011d9936d68e891fb2b2a2d7c71b8be081cf4d5c073454588fe15341da85450a8308cc2a08ecc9b630dec5228d9586a236549aa4dad8d0e36026d5c55d1d9a34e499687a29b4f235c95e95650dba318a6d1c2291781039e34383510e760edc31f86412aae078c0dc81bd036a039a6cac8450e75364e16e8b94987f15342b3953908c5223636b888d0f0e17ac61f875a9af734b423c85969aef019c18e4d698db21b5c5de4865a5861dcc55c85671af62a62103c67907b6081c432943d156d343604a8d0d28b910d605c8d43282210d404b84409ac3327c2ba8c608c17182c63a8c83129a2da45858c7f0da22df413686732489352e3798d4a88a7114c6958ba49a3316442318d18820b4c1c6504037820a00dc31accbb0c69355e8fa88b5071504164a881049a8f1ac455c4d3f8e0a0b74970493da50623643444105927a35d40824d1187324d5261dc3a7187623024e6c239282d24f608289cd127a2a340bf8590927b04144e68abf15461bf40b38567006e0edc3988a810e7e0b7449e8a58962f0edc65d831c939b489c082859102fe00dc4e692d52571152e2a59594939b04140e190db08fe05fc29d86e1006e0ed41cc83b721e2231439885210962253e21d8698929b31d42a98c82927b19448f18d3e8e531ca41db492f9b5a351c0cc8cfa9177253c4978ecf030a3a720acc1592a1500fe36386bb007d225e68890a88a97478c1b2418b831624f458b805a877b30046ab8c60875747448fd8363183a30d4aca8c14820b00dc9d68037075605941ab81050f821a62082c1cb020a07321d5c037076d07c64da819913e100de0b18037228e273434c409b916a0d6a01fc6c90f2e22ea01bc0370e62058c0f38357026a254465d8699035e0c743e0894c806f058c6bb8d69228e03bc2a58d61036a05dc0bd817f228e06cc602930102c60ec41c9839123123ffc20b80ef228e117c0b184f308c6401404d894d144a02143db896d048e07c41d5803f22ba3e0c8259181236647047808d49055e050c1fd80372256477c23293ba807f026c38a83bd08ca00fc79282b1206100fe44b82b121ca44fc01f8fe0912f27f47bb8f911ece3c547c48e8b1e8e0ca41fd80db112d0ef66c78f251eee3d9c7ab82ad07793586a3187b724de4e2c7e4454b9ad2451c2a581b3036a35dc9808d60864b3ab4192901c81eb3d3c7878f1f1f0a3dac19580f49ac3495c80295d908c6337c12288c51b21152e6b491471aee) (ReplayFast.packedGroup 6 0x2ab4540847905ba4e5c4a2822d11360dd452c42278a7a153443c95ce83c3489c2cb8227197a078460080e7190600dc6308b65113a4a743d486af0d7a2c8c1b1845b16fd0d8e33c8c9f08461d142ee822d04da2f0444d928123ae573c338854d251632da0f0c227141e165c073803703c236c41b141e1844e30cc2cb8cbd01ce571c64f817118020b744a884511906327c23c870103c2318423383db10f621e423b92bd10c61b7438c84c6844f165c07385f10d7e1c1c113837b071e0d8c5b28d5725664c9c0b38b0b162a2c7c5768ad7253a154c23c822d0ace14bc4a38b0086c70dec3428a4515de267c349821d2b521a5a113c0e7044e2d942f8870708a2165c01b877306c61ea4265436381ce089c3b985670be21c1c2288b650d7a1abc2cb80370da21ea4254855306c621ec94192bd11b21a245be8b01163e1e64a1e86dc89531b4464d8bf318aa2c54339852d11361e1c3ad854d09520f5c64c8621111914b65e08375045a2dc2265c60b08b730140e1938c86c7154c23c84cb0a5e059c45a422781ce165c2f8870708a2571c37886bd0d5e1a1401b87730ace089c60e8c25182a30bc2a9921b07b614b2113c6d1044e31d44a68be9189205c416e8423241a0d9c298864b24bd089e3688619044e223c1b186250aa611e40b8875b241a14bc325864510f6224466f8855257a2ff45f080bb08b518963688c9b18aa19e41ba88a110ae18942a6875709521a4c1e383d70c3e4be464c46258eb61714324845916290d8e1b1855308f205c43ad86890b8a4834297864b0c9211dc4c9889105b624b45fd821d17290d8e64d8bf318aa0d8c5b883db0cf208b49e18830844f21d442e82268c33235c46792bd10ea089e8fd82272436326c1ba83628be3227407344cb8aa611e40f484ca8b2f4b0c07345958aa614d623c86f70aea0f6c8f9852d92ca21ec95e871b0db9132e23c852d2b9e194c5d283bd17c1119e0f0853486c72dc471b8bf2844f315420e8171294507866b08c8281cf489c073822703c220dc228832d87224cea0f0c0e7151a0cb42718227157a00dc41b81e108a10cb60738227157a00dc4818abf073236541aa422781ce2af4113832d157e2a8c4818a990eee114454087b5200a351c52c432d81ce29bc546832d1486039c55f8aa315321a841d28a80865b039c55f8aa3157a29bc54682db1aa61b6437e8743065a065c5568c3b08f2296454c867d08460d54551900508b22ae49fa8852865b3b34113c0e7157a29bc113883708a2039c551817f155a11e40cb86d9157e1d0c8028ab915020cb454c42ff8f2e5432113c16701ce2af45378d53151a0b6c41b845101ce2afc55186fd006e1b841028a8115720e9433b8363258223a46aa876a81cf039c41680e708ce22d40738227190a0bfc2338d651a5a059c6508479164a33141c88463267614bc22892830da223645be4467844e331417f8b250ce632140738bc5285e328469692ff119e21d4ae78c62877b1c142cb42ff844e039c17f932117890bfe0738227240634b48fa8c85194233140b384790db21d049bb8c0305ae1c1417f86470c924bd217fc6d9071a1d6c2cb88cf0ca64ff2113c0e7105a1e243a180e7006e1ea41de8d57116a48bc231833b044e11443bb8d4f19062f0c64f8b230a8a19fc13686d5044a32dc2ed82090ce21644630906521fa132c1d581910e3e204c17f43ab884649b4ae74227806e1ea430c822686770a0434389670f69089e01b8d3d0f520eac11390050c4a119c5e18b7f180232f419d8cb688cf00dc69e87a9075619cc2338b6916e22cfc5a48b7b0aa611e42ee859688cf00dc69e87a90756119c2a989b3176a2fcc19d8c9888cf34f432a43ab96462c545858ae515da1e642a9847907550ef601b80e70f521e243a18167077a0e449a2933b08a21ddc6a78c83193e39c42f843bd81ce05ec01b87a90f120ef42338c0501864a6c06481b51a2a3464a8c83b6877b039c3c480370f52118c0b38d3d0e861c841de84510eee353c6418c9f180219fc1d4876b18c2132c47243bd8f1200dc07387a902ce1c842318d3d0e8640141de8b6916e22cfc5bf8b5f16922dec23c86d9065b0b6419643bd84da40141de8c8318ea31245f48c7f0ce6108c1d4822d0b290ef680283bd200a1fe42a9841d13661ac45f947f9a00a0e2ca1f86558cfe35a45be88d7119e1fe495e91d10caa1daa390cb23162a154c39045f19646318429a887b09974af4211855b196e47941eb92510be220742654721962a1c8458547a9a642166c1c99377076a0ec435f81e3293244c4495835a8f1350bc073465584da0ea45f08b9517d22fec5fe8929055a2f0230cc63700e62bdc39d45359906327c29a8c608187119c03c922528d6030c3ac45d782ce1ed22a2c3d70a89171e23382812bcd151637593c68997187ca9444c182fe518c3d444bf87b60aea25bc2db0daa11de3a3865483a705c429a40e7a44e00dc0e980e68757176c10cc66f0b2d074e0e98387141e36c462e845083a755444d68db108a1039e01b81d32aa230d460e8c3308a21d0c37e86e1040a30bc5eb82190d0e039c6c08b9d182a30b41ba866f11360eac30c4219986a1b841028c2f17ae30745a886b11829074e0e984510432317214dc3db08460aea10cc1d3043211446a58747006e1ddc3688a13190a05b460182dd0536)))) (q (q (ReplayFast.packedGroup 6 0x17dc1ed85ad0aa221622d6c66b0e861bf42b8943f0bee0f6c4fb8ca30a622c6c5fb82090d622dd414086870b5a22941f890fa8bef32a466384790bae21e412a8c088baf1544ae7459b8cd6164ca179005043215c437e8743139e316420e8c6b1a4e11e4a1f8c6517ca1b6c33b825516c621e4912841f116514c613d839322921ea415183b103c632ec1ab950684331de433542078cd6164c2fc9005040e325c4f487891922314c3a085550db21774a17859118f6108c2cd8b130ce62df446b88cf1f6621d45b785d70a61081e802866b0bf2081c66a8c730e020f6c33c942f0ff2216465842078cd617e42c987410aaa1b641c68219285e1644352859b287e287410382d90bee4d2c61e45f791ae235495e92e108f221922cdc393264e166c3d483b1234e125c2fb9130843319ac2aa8c6d0bba1c04a178c5b08f250fc5f3821918cd219665583cb06ea2dda2fcc567098217e242cc4232b9e259443d85b5288d21561d1827105ba58220eec4790ad20772429cc2718be2f620b7c55102dd20e66a08839192d207640e87790ef62f4238ec5930e39210e2aa8551177120de2aa8551195911de1c38ae082df11e416d817108ed05ae0b5816f28350d8e3bc877b1926310437e857106c520765ea877d17a512de2a8847902e212dca52480fa27e439417a8fe08c0b494465142238726166ca358222871f0e3c302452f8c7a14bc5d0463d87120dfc1c68afc8c4b189427f838d15d10f5636f863d07a911de23b94a4895330ac2548bf8873b4834941836711b20e723fcc5550aa232c23c4cc97071a2eca0a3c14703bd1d5e6c48fe08e43108c2ad4719a06a3f948c08ef31ed625648bc46e7a27a208c51146ad8d5a3f9c85681991de91ab6765819d03423a622cac59511751a9e649833f17dd1a96380870518151a8e30f925118c91a2e13684230e8a1a2c35286a723b25662345c4230e8a47cc8fb887b0d463eca1c7c38d071e2b8a323c2d90c8d19de33f83a905b24d24ab1464791b21b6497f86470d59191633b86448cd719ac2df80370cef07ac1c883b48cd7191401b4655845a448a322c1eb08da2164acb8698817715d43a28679017518965ea8389167118165d88389162117ee34582c28bb35244aca45bf806e498400e4597966208b457945958ed2339a2bdcb9f1a4114be1bf838315cd132e35e84ae88cf32b4afc8cb088b709bcae042c782ae507a00ec0372bc200dcace801c81770f6c2ee847923e618141d5887b017609ac95e8da3058d074e59d83a0803b00dc00e81d3188a30845ab8c1917b61ac461783c98d064a820e9c01d006e17641e48b93192e31cc65881d302e221fc96088b118210f2601b92cf08b605c41e4846718a22db46498423074e16fc379887688cf0f2496786fd08ce074c94188e70ca218621e4c171259e132c6288b6d084616fc1e4837b06fe57745d844cb8dfa119c0e9928311ce565432883a5169d119e5b195df2241116e967803718f22dd437e846708b657e4656445b88b60decaee445b8dfa194447091e104e2499c5fb401d806e1764312801d08b630ac6118c1b1886577c2a995cf250623643448c3908da510c2ca8c2e88b7116c2fd85530dfa11e43bb8c170d1a47da22dc777184d00762ec83870996116c2a9801d16de314c113857b191500760b88553070e0074ae7857510f64a0c90692bd0b1214bc2cb86f7072e11b4a218645043a2ccc1ed86dd0e362592322cbcf24fe1b722cbcb91166e1ba410e82db17a514be1c385532b9e4a0c46c868902e215d49068b871162081a00ec47902e2154c1c38c710dee1b4429786890b8a1d6c6338b090c92087400e84b7175514be0f5847902e2154c46788750a5e159c2b0957e88b7132c2ec8caf0da2316c63d845b0a9a11b434c92a128ba187c34193df111632ac1e38ca50dba19bc73a85ea88b70e1c22d8689194a15ee950846d0cbe496a22dcc7b195e1b4422d8bf889970e1c2ec89230996154c0b8857b0af222643bb920d10f24a0c1b288d90b122dac3448adb08f22e0c10e928716822e2436c82db27e915ee2cb83870dfa15dc3bb912116c1132e2ec864509961ddc63b44cb89961ddc5b944cb8af61bf41c3865111c24a048f08e370eee132a322c77718ad189601b860b83d6145c42c45d98bb2182a30ccb4f04262e3a305c1eb0b0250242ac85d30ba211d40ac460185420e822fdc777183d17c62bd83a52b2a430c7fb88e1030a18022eccfc703d616042ac81db0ba61744335958b12aa4b2a2cbc777189d152e1d3854a8a7b0d24042452da4620fba265cbf524362f8a0e9c57503a5116e16e8705070e233c22d91fb095338dc5bb4467a59e2ee415d8b7488b7233c43a88d50e8211e42a993f8872f11e40b88575096e074a1b1cbd1171e0aee1bf8c3a844f176c2ec420797f22f9c603855301cf24f490d403783c22a8c0738a9906c62d94556874508f2254422892c31572177401b86e7072e1d74540822714dd00de0738363006e0784551895108a22af454c8b65155a108c2ba92c3157211e43d48a4307b619e42ee86f7040e1c6c36e82bb1136117c2fd929b14b10d8e0f08a991546039c54687470b2e2ae4380895108a20d8c37392630eba2a04556854d05ba11e4ae7886510f621e495e936f0e321b721b1c95108a22af436883db0cf21c042ee87472b8e) (q (ReplayFast.packedGroup 6 0x5e42b5877d2586323444e86bf17da0b6405d82ed183d02ee2aa9377161e4d2c467817d10ea02ea0bec4230e8247d4917929104d61e3c2a2939482f3571c3be8c7682df254400d40b78cd631444a8877d189d019e00d866b00ce02dc96181790e8a11e42eb887b10f24af4431888112a22274378816f0daa13dc1688c09067e0954391943d198d05e6961866b12a205f40c086d509ee571c6548c2917ee0dfc19f81790b62187c39f8b748303571c656417da5862d946568ca90daa13dc5fb833f02f2187c310860482f31bdc36e92f70e4505be6688c0d06ea0f2c5c740b7803619ac033856f0e82155436c838d0efa571c96180b712a21a1444e86f102f2486c0b7887910a630ba0bccca700ee0f6c33c889b11421a5c3c3885708be4bfc3248456816f4b0cae3877d0aaa254444e86bf26ee05e423c921b2506236405b934b15e105e603b8b19271e226a05bc7410e0a191a03bcca717ea0dd41e58b7280cf006c3358067258631ac380807718320dfc4a895c718de12dc62c4077a58631ac38085dd0cd62d9462c874508f2254444e8c6f0d7e2f9436a84f726ee0cfc29f8b07111e230ca7d86a30e45019e00d866b0db20e343be80672b8e254444e8c57182e1bc40b74067a5861df42aa8b6512a2315c634889d08f2177435f8be3077a4ddc3398b04803719ac00d806717621de45d94067803619ac0338bd517521bf42b8867d016e2e8440e9005179a0f6c03b8bcd07b625dc213847f1d9a1574119816702f205f43cb88cb12da34e45a183a70a9642f40d191b0816f2f5433e85710dfa20748028bcd07b650bc03bc84310b22ee2033c66b0ef219ac00d881d0cd6019c2aa8181174601dc5dd921b25062364344943f179101de335806703022e8c2aa82ab0dc23b342ae847f02f201dc49c83e9016e0fbc5e783a1287506062b78555200a2f3c38083db0cf22164a178bba80cf1de45d5401b8cd6019c00d88388177059ca3c401b80ce19ac2c980bb00361dec5178c6f03020d8c620868706fe1a4c94d841908e2074c13395c924821f8c60685f1076a164491183a083a70edc1d881e303a50606335877b030250bc41b41818cd61dec6378593145e349c0c08b8f180a4a6c2e3833b019606d468a85910c6a34c20c0c77b0dfa039c23c91f707523032073d42f1959006e05d806719ae006c30f80e717461bdc6398c45072e32c47fe8cd50c42434c667401b81ce2e8c66b86f718e631141cb8cb10cd6164c27b816d003616cc766925721a60fb40db8ccf130e2704a868635172634cc85282b11e79006e0738ba319ae1bdc6398c45072e32c43358207084e06041d089c1003633541ed855d0a5a468a00dca39003618a43188ccf0fc6261a0c0ccd7188a0b6c5d186f718e60e5c658816d2a1a2e4c0c08cd50dba226c76691e1066d06060b6950d172628e4341801b0c62060434b87e304fa1f9c2ae83b715aa0762103cc730d261a64341846b19aa0fbc1ed855d2385039e639866b285e1fe466b84f70dee32c42eb887911021b5429a8cd50d06039c935872281cf0cfc60840bb8cd61de41c6866b0aaa019c07380bb0ade1df462182db040e32bc0b8839d2435081e335877d188605b41038b910e7e187c766925721a654340db8ccd130e2702103c77d18860b6c1c685551d9a434c0b38ccd0dd24adc34440e7871a19ac2aa80670b2602ec3be942f195e486c94188d926961a244e08ccd22921ea43758d0516cd02ee3be8c7080cf19ac2c982070176019c073889f1842401445c82bb16da1a1c4f1935f04021a4a073c2190175019e05d82070cd61bf42b8877901ce12b41ec82bb00ce166c434873e8b5b15443ee459b8cfa15c437e8b752b960b3442c43d98cfa15c437e8c290aa221641ec83db12e112b62c98c1918b210741bf887d074a2f92073c66b040e02ec3bc8593095a166c16d837f01ce495c76683ed02ce176466f857a8b3726fc0738c2f1d9a1574465817902fa1e5c4b68d3916ae1ac45ed40e78e9a039a256c74d0cd6081c05d87790ae21bf42c98c1905762d8c343847f07d2495c34983ed2aad039e23f83e88177081c3358593174602ec64b8c2318a6155416d80e708c631ec176c171073a5732073c66b0176325c2aa82071846279c5d18593200a495ca1f83ed191602dc2cd8b128177081c5d1866b05da1fe40738c4518e632c416d81712b9a21fc96086e906ce2e4c325900519aa1a1c05d40e78cd60bb43fc859308c6081c5d186d900ce12b42d6943f01ce1c040b78ca50d12235c46792bd23f60dd425440e79956039c66445ad985e30ac38083db0cf22162256cc1b18b631b4380816e80cf06bc155806729ce0fa2176c207174605b41768c45147231cc16d900519aa3b342ae816702f205f4465896d1a722e4c3748831257a0f2c60842ed8e9a081c33585930aaa11fc1f492571d9a0fb40db92b9016f495c76681b702f2157423f86e10e9a05b4a8683b5076e252499990011056076425682ed12c602dc58b43e98dc21c240d7806707d1166e0328688840f19ac2c982070e86166c2d6889f18a2278ca1785910e3a31e42118531162250fc6448bef041217e40b38b8510f637542ad937d2aca2db22fcc9e3245e1ed41128b6d075243e22fbd43d191116b610c82068b371d0c33585930dfa15c410c9005285e16442cd867d287e) (ReplayFast.packedGroup 6 0xcbc068820b1dca44dc89a80a90a65034678d8eab01a213ea197c77b0efa1c7c6089025065e43fa1fec1b1041f3bf48ac828f21e906c64f588d1016e35243dd8075028a1f1495394e907f246a205bd1552266440c81483f90e3e27cc95240a58e9e11f4330865b0d064a4435b86bf09da02dcad1408b87620e841bd808b28c60edc0f5801b03ce4c6c45681e326ea029465d849b03a61f8c29e86b5039e0ff409c93bf12da083c0d88535196a1a7a35ac49b00364dd481386a78d4e32d43468d1f0d3f1ec41e6ccaf0ad631c20d8c451148a1a92045c3b703d6006c98d88ad0a9a07449ba8567037a06ec04583b109e632ec24d84d50ffa074c08286e90d3e117c21e85bd110e22148f091d103621a0c2cd83cc8363006c9ba88ad07620dec25a81b1196a33dc346880b0fe22e4234fc01b076e0ec40458cbb03a606ec0f5931b037a0e84456849726ea1ff4374856706f6041424d84b50d2e504c341829d103a32d434684570ceb1c748bc8f6b22ee41ec048917a88af3f6489982f521bd029600d83b703d6078c456808b014a0ec40dc83a121b61ba41bd94b700a6079c9ba8457087a11ac29e86a7196a1a3468f869f27e233d4323445787620e8486d837b00364dd434b86610d061ad414e86a70a6a167c2d184568a6b207465a868d1a55029623e84eb0e220fb42748535095e171c235840f0d31022e1db81eb0036162c0de83b10742436c145837b0376159c23e88ad03ce078c9ba84b50dd20414052843d087211ac0459469095e1abc27680570a7a06c465a8cf70c3202be3bc8b9081170ec41bd80232a6214f412381b1196a1a346a482d5100e36bc0458e851dc63ab40278ef2811753fc057808b1e5506c665a868d173102ee88182952051029600d937507620e8486d837b03d6041434b865d0cc219d432d86830d6a029414e80bb0362207465a868d0e3a45f42da917a8e3b1bd417a8f45202e013c86b46f59f2e3c3c0278fd08363207465a89bb0d1a16d48ac40bb8a9a074408880bb03621bc43e88cb523a247ec37a4105918a041237ac68d0ed60d042548c43260e335a374c3a10db610f432546db8d2e1a64341954e8d6b1a64623886b0541169e2d3859f0279192e32587f505770d24122410588a20aec62e891f1a060414aa846a788a21a966818c9482f311f40bc46a394320ca4193901a8cef1b84a2a464b83f652b20d3c5ad034e26d47ea46499fca069c77944b188fa12c22fbc2bb118a254a2bcc41d0bee1144696857917e60cfc5da4647975a2c745b88579170118f61f6932e8c6b06840ce8e768c6707c479946299ebe14cc7b045079dae141c862405d84be017230ccb930c322d5a302d4b711b90fa61f4907c8bf3348c67e45f78ae61fe22f8c63924a1176668493e9160636341f44445a7f611143c092908baf436c98e92ca8b8f52dc24d946925d613a22d6c9f11dc9166e38895810c3a18c43f1453f8a6a0fb42574219855a086229ac497186114be1568f4a866f0cdc8ca903f1eee3fa48c380d5027e2a92296d11b22860abc7bc4515857a193485044b782a2051425b44fba05614cc81644b789f61a3481a44ad82a20514812448982ba3b6a243cb450c9a409a0b7c13902dd11ee38883ea88ef1d3ca7943bd907e0ef222cc2b1255d115e8db916f238e351458e444d8286082a219cfdd03323baa176c2ed1d8d043e24482eb021d0fb635786b509d50fa68048f2d20ee013c8364195a7a60fa40ca81911d310fa675c81a71f450e5e13b839705410f9e8ad8f8122fe4124027912884170ca410543d989b222da1dec9b7141a05147c9439d95fe101413d9534830f10cc91f8408830b061474f81871f5506160cc81851d7d0bb61768e95030e3e7a176c199030a3ad20c4c18905d90e5e9b48fd705790e3e03d80cc871b14bc31e847685271c441f341d7abb2075c122871105250be674382f91e790dfe8398fd710050d8e45e8eab0332402a19bc039007a3fea002c2590009060eaec84870272060a19ac5150a26021217dc5e117bd07de31981f685f3066478842ed946642d215dc451178a2e541098b9c850735fc6ce818719d909f6a3a82bc84ab53546cd423580da01ac1ad4011889a004210cc2b11e9907e648981f9278d081e8298f3721620244859420383ea25a20d1c72f09d9066e132821e8313068c0c4819b1f51068e82b818f1f790606286847d0e160d0c0bd849c82fb3cdc85782b3213505e6a5b849b09d505be11a84970fc105aea7784090615044ea388f5a8177129c05bc15b2561019e96295cc8037489c335801b00ce02dc5d889510efa2eba05bc067003619ac05b8ba90ade4b0c5e6870107b6571c4218bb90bae259443d84f309ee4af45e886e10dba1c1c98940b780ce006c33580b7258602ec90d887b257a25443be8bcb172e0dd41e58b4081772544ae3877d176d02de3358067003625443be8ba680cf006c3358067016e02ec4a895c718f215ac21192c3191e19e45f786a7022630841bf85ad2b9a16c4428887f16da4b0422c958f0505044e33595c718f2323c4a88c930dea2fbc353889d0d7e1dcc36a9377071e2c440898b6d180a070c9c3411385b21774211874513ba2784116816f1026206c43d88ab05f20bec19a947908f6080c089816a82df4af42ad85f7128102ee00d8067016e19ac2aa838d02de))) (q (ReplayFast.packedGroup 6 0x13b20fcd25711065604285847d0a7e18f20cdd25700620faa04ac38b13820e2440e407594361adca2a4003a44e01d404a800282df1adc35f86cb12e613c204ac3b1033647d404a90270c95025639f816f2535000e00d83b703ce01d402883070762000c04a41d39822303c3be8c02832b43dc8ad828f1dfd0406346904922fe0a5489440958036025c0de837b03d6079c98d81e30122040404a83a0820306e40de805103ce0cec22280cd00be0a1c94886bf2a11025600d937523ea19340668029024a1a9a048c515204d01d61d8837b0006006c1db81eb03ce4c6c0f1937500ea01541678307012206542eb810123ea0a7436d85f908d614f404a419580ea01541d88003076e079c0f185f1249e06540cdc3a1245e0cec043419585422c8420a926e81230494048873f253601e40b7c41903a504061d0931d0e9e48bc21a8683048902562fb8cb5103a1a344a94091824a00bc043c2bb047901d615e800300360edc0f581e726364dd4043807528c6073c18394b7124e0654323857903b101d603a861f076e07ac00183b1010e006c9ba931b0ace06ec105816f23ea024404b81e3020206542ec819b012904060b782bd024a47940809291155e0f1c057819b08a234b44d987771802338c5e18cff16fd066e41b877b0ff102be15e81d916ba028e4e0881d07fa2e3c1068b8280eb0edc0f580030762021c00d93752636159c0dd820b02de47d4048874f057a078c93788c725221adc35f86c9256206542ec8075012b1144696877719c50246917821f044a066c03680912b1649bcad080a325220f443ce408780360edc04b83b1000607ac0f3931b03c64dd404a9463039e04e4a5b8307015e1d3c8fa922f1436349c98e88df0eb210d40fc808704d61a3c2208409255a091c1b5841d07f216642288d2d0eee22521fcc529032241e47978cf1216d0dae15e81d90c8e361c8b9426b84d61a62057c37b07420a7405743078a1a080439d40af857a17e40ec85f70c8e14d204bc6830b364d3a04ac01b26ea0edc0f581e72636000c1d885670376082c0b7874f14361b248fa88df012e008416b81e3012a07e4057868f04d709a469a40af80364dd41db81eb03ce4c6c00183b106f6082c0b791f503c61a64220861f0c720f1c057845104d634b43bb8b2319c632dc2098bc284d70af40ec832f094e2b6459f40af857a006c9ba89c1103a0dac41b81d9015d07e635b8307129e07e2105c70b0a1a1cac276873b00ae21120b7c2bd0bf207641f3810507fa1a32048c2650d25022e8d38f7b0c8d000e00d83b703d6079c98d81e326ea1534456847d01161d3c8fa833b245e1514112800328c6349c04883f9087211ac2178d350a7a091c12285c704d21a3c336826b050e34540e7816f095e1b3c105881d089633dc32383231a5626bc49f444ba7e2362c4bd86470b3e10de159910687f31a5ca0986610d064f84204924325210246045800328c6349c8fa922f00360edc0f581e72636151411283b106761d3c456854d26ea12d44e990a1087a10fc21b8a1b11be0254a5b86990db61adc01680870d06257432183eb048e0244228832f094e0fe422985ef1eee3dc47b7844b1ed9114e229810f803e191a048c81d012202942f7810f1f163d44256c2ad0c8d043e2d180e31e2a3e1c7c48aa11eed029669586470b4626d400f82f521e502464dd85a3127e3d9c8b5809122c9000e04591f5245e006c1db81eb26361514112833b115a4dd40de81bb000632ec24d84d50ffa125c08795ff048a0294623842f01461f840368643118e01d409fd57708a102961db81eb0036079c98d808b067648bc00184d526ea1ff4aff8245037a06ec025854d23ea1514112849b0eaa22b40f18497197612d421e8a1b11be57c434c82d7010e091c30f80a508a20cbc25383f9095a17bc7b88f6f1e3a3c347b680e307ee04fca9044ad8cea007c59f43f987f244e2253c92319c61c5c3bb8b7d19422e046318cb90e42235a226d15522ae41d47ae809122a502961d8837b00364dd425a881d1382029433a85ef06d611342ab8f4b055a2e0a226c44d1e0a0bd478b436b8ef61df466785c91821029622b89bb014a0dac1fcd13720e23d64048913486d711341fc40a58ef61df41fe8c7319aa260c6084003876e06ec0de808b23ea48bc00d81eb2636151411283b106761d3c23e88ad0a9a4dd405286970d26117c21e80dd087211ac217861f0b364c0c321866d048e09ac1b58003095e1b3c03a820b88a20cbc1058cf71aa1082e4ba8ce30e3e1ddc5be86731c0a32845c08c630a86235a03ac01b26ea12d440e8075041633dc237c3fd015f02bc5c743fd8ef61df45c9420b92ea0fe40a1832904161dec3be8c1087f33e5417a901280eb4fc467b871d1ed611bc83d4003837606f44f58567003607ac456854d03a24dd425a811128d2129c07984df00ea114419783fd0006009c6a28d50804f3bac81791692276458c054869080071c7c01380a71046000c1fc83ff2309009e8389025226e0fe4013432f964a1ddc591407587620dec00d9375096a20744e083fd095a01d42de8889110e37543c3937d2696332a03ac9eb065e029c03a81450f8e1f143e4820b101a21cc41182d30a0653a415683f9225d029e27d80a7051e17bc78b44fb9cf226bc75344ad8ef61df46088cd5199e0b642bf432f895a) (q (ReplayFast.packedGroup 6 0x1bc2358699089e311a03ac031019a0046479800180360004286801b0006000403a874f0136004401880e301690416a2c81fe81c71d3c3858359244e0eb4ab7811514fe53bc0ea8439092a0f3c22780f1018e1e7205ac01b0006000403a874f01361c2c00880fd02c206ec1b9835703ce1adc36581a30e65026e0ae892503a901d6000801b0a1a01d400080110062006c0019227074203f40dd81e7016901d600d80010e1600440188003296e4ad40ae847d004607542768267124a103c3a483a1071a1f8c1414001800601d40b083ad0002026c942826724dd000600d858f0062004403a80030b0a0eb400081bd02c20d6c12f82bd0ace162c9b8838d020a038c6bc400180ea000c1d6816100222c340188003256a00bc57b801b0b0a0eb40de81610b16163c2b3835b04be0af49b8838d020a00040d49585138101d6008801b0b0a163c001807501fa060411a8395117648bc22e87b5010e0bb4156818988de3544228418180ea004401880fd019b489c1d0407580064ad401494b7038e5624244873f01990046018801b000601d407588df00420624008851306390046913801b0b0a162c2c781890ffa01d40758003075a2bfc01881bb030242841c6819101d60eb457f88df214212d421e850f00224ffc0d4418980ea03ac001801b0376060405a92270062000c03a88df01d6006c2c283ad15fe00b40dd81812142163c1c68189032306442eb81a981c623120c4c43d08fa5154357822509d901d600d80750a1a006c03a818100b901d691381810062428400d8003031256240e38b4509c201d20c4c1810062428400d85850b16163c2b384b507420e340d4843d087e062494d8105139616ec3fe8206830300c48508003296e4ad401488df038d017e0bb818129dd017623e8676806300c402f81c3036e000c800801b06ae0d6426d82ba806347c4018805f038606dc0019001003616142c5858f0ace0ed41c983972bb2041402e846f01c60ebc0f88279a13a0abc79c40e38d1a1dec3be8d208063000c02f81c32002006c2c2858b0b1e159c23e922701c60e4c01895d90bf2017415e810508de076421e8699044a440416a834281c723cc02f4011875a466c8cc92171fd63de482080e307ee004202fc01b0006017c0dd81e705f609e405ac4db1aee02d213cc00304f2017a17dc0030036079c0dd847d05f61c2c28681d512ae13b217dc00304f30eb4ab4405f8036017c0e294b7026e014c001827906ae0aee0ea84fd29de10e421f80f1255909e600d805f09ca135c27081c5296e04dc09c80530006502c1ad82631a3a2b7ca2a8279198102d6385847d29de143440b405f838e55bc00d800300be1c2c1ab8359055634d494d944f0d2e3fe434c902728260a8439685f280bf006c0e38003057655bcac4805f2202142c39f926f204e1e5202fc47d05aa13b40cd805f0e7e4a8c326405f819a017c01580b50d0651b216ac47d0d5e1c449f184af07a60f5c21c951d0d310aee95a815d057600a4041807b1676033215dc15d06b607541558924831b3bdc83f818d1fd10a5638882fa84d713a423e94ed0fd1017e02f8699044a103c321802d071d089634c90dd0d2d082e8bf907d227a26bc7ba41919fd642040c8919c83f31a8c50c90410656446a0c1c0310a8e583c2748183081611ea0ebc47d0816104427386af12b9069e23e83ed267a13a20cdc3d70dd612ba0c2c5730ada315a09ec6b708fa568c921410f88fa0fb4a2a4101830a04f207ac9b91b2d028e5458a288007000c05181b3076d039e5788afb15b60ad459740bba08e3dfc8be9127009e4562052c05703ce078c39787e308161a62051d22704d6028c00d84cf09b2089400183b7014a0ec2057c46f16fe2e043bb87e4814b015c20687e306920fac1e0819b005a178c23b874f06da0e4c59588df15d5028e00d8225076e0ec4105826b1f8e078c65d95090e221bc41bd8003036a079c878937524ae337c05187e50d4a05ec1c988df015e015412189190be2091c05280bb1a5a1ddc6008b7f19c60ea432440bb8dce129c19740a589e6153424b80a4815f006c3f295090e22337c92b86bb0de211f459e90f1017624d425883c7015e34b43bb8b7f19c6069a05dc37b19be1a9492b90f109e6153424b8c47085e11dc34788c724a2029619784a7052a029405d8769198a32fc65c8bc50ce6188410486d28177012c19b918d0776461a052d13f1dca27b47ac8fd5204a44dc05485268147000c1db81b5003608941d8820b04d63f1c0f195090e22337c92b86bb0de2079c0e88b3d21e213cc9ba80a502f60e4c46f80f500aa41cc2f889c1103a039c05d84b1106e1a7c1e381951f1e1d5c15880a281eb495c00d847d21e213cc4e0881d01ce24d425880bb078e20dc05740e789e6059c2a68497188e117c21784770d1e494405d869f0b7a221c9408787269631bc0738b8519ad02ee3bd877d199e304466a867104120cfc31086d2814b000c1db81b5003608941d8820b04d63f1c0f195090e22337c92b86b908fa0dec0f38b3d21e24dd425a83a103f217e40eb828b048e207465a868d0202125c05280bb04ca14d422b871d021d02ee07a80bb052b1c645e39182817702ec6a4832505aa2034ad786f4814b0a7421e80a508ad09ae1128003003609ac23e95a484d73edc1db422587c6000a10fc70b0e56) (ReplayFast.packedGroup 6 0x28b4aec870d051209f41db400d800203c4006405d9d5e16a4791400d800204540e181c1013a14841cd86610cd2045404f83910dde287c158800d0d5a0d34937818904fe0af496980550c1e0434a01803509160c02006c09d0a42287c158805d04ae00342f740fd83f6021a078c30f076d028626b80a081b31df46214089825e48a202eca1f04ae148406c809d05a617bc40480890f8604a4754805d1499034e1cc8000801f034c158800e81c71b14085954a818f1a146a1869681871afc49d40af969a2d1c27b8b48814b116429792ae814701d47b940a199ba26c204eca210c6a2ca2040c08101060d6a04cc68308d102564da819d04f1024638d871f2305022e1fa83ff1cad01d62f789af01123afa030c6990d06190a02ec19d1d19013e3bd868c80631abc265401ba4620faa002cdfb1a2e38546ee804f1abd000600d80010022000c00281e706ae00c2022c29923fd00c646e81d50616103c0224011800600141d680310ec20042020ccbb014a13a2008c003000a05841ad826700620eb400d800100222104a3592b524de4a141b881b302f605ba008c011000600140b0835b0c1a0e3412f8267006207ac1d6801b26ea000437285f9223a469c8a6919d0e7e12b2018c031000600141d6937080630014001816106b600c400281eb00020044001860d075a51ac2a28841256a098c12f826700364dd434c926f13be030c21c928506e20a3409e80af012a18ec10c81128063000c002816106b6098c13380110c1a07ac1d6801b071a4dd434c843924a21a4c31d8687035100460028003075a4dc4008800500060eb407581610002006c1ad8263073a1b94001800502c20d6c00881eb075a006c9ba85f90006097c000851529320e34850808a80230014001816106b6099c0204005a44e004400d850d00090046002801b0a12006c9ba8003000a0044a5b940b00c200c40df845d01fa0bb445d82ad00ba02bc19d83a080630184002800300360044a0594b726ea00c415e8075143e148405782b1055a18ca03ac011076a0184002801b09a204e426e80530932017459583a080c30014001801b00225624a0581390002495c0308075090e428203ac011003604e400195890002495c0e58061a80a45242024041887a1a62008c003000a059402080612916028c000958922020d6cac582631bc6004414683a1244a542a030c0a3000600140b2835b04be0242020c0a300a2004404c828d0082001400d80030932142c0b2958906b61d4c131805d07421d3c0bb87bd06da0dbc0ff83d912d90176001800502ca44041ad82631bc5010621e8003000a440434c401180020722002c01b000201042ea800500060d641ab88dd00a61e82002c00500ba01040008003200206fcad3801a800b000c00d80012b1208d402085d5014604dca05835b017e091c131800300ba400400889fd01b200040208593003612d403a809d018e2644050871b000a01840a58871136a4aaa063c1f1029e077c3fd82d28143141c7a0409d85f23fcc6a285ef05a602244068e9f1da21f7c0a34075875e01d404e871b00c221c4457877f0ed2225a04ec433214901d67788fe3033242aa020c05d0036000402081bf11ba017402081bf0006400400d80010c7a000400d805d008206fc27483ed013201440019001051a01d43a7817707260dbc1b6847d034e229c0cd8187020a00d203ac0030036000402e9001008206fc135800300360004008805d00820a34ac483a1037e13a4028950b00ea0bfc0c1404180060174800801b008213f4020800300ba400400d805f00060104008805d0036000480088dd027202840298359013a10e4a77409d888603c422781d48083006c000800300ba40049ba8011008234bc40a81cd0a42502c3b482bd1702231424181d9098234b2020d2270006006c051813706b6099c131801126ea0174800940b057a1a6421c83b5018e0e4c08f84511aa20cbc04e81f1075e0104091871b086d031e6f183a0814700040e64075988e0efc112405d8036004400080030062014402e85d501d2217c08081c9026e02fc051871b03aa000c22e88bb000216540e4801b26ea502c17682ad0e7e2e4202ec0110062014400d93750002000c02e870b0c0a0d6467385a708fa23740ea94ef061622ec09c844f018e032424e88c480bb004400080030036017467381010b4e11440e4871b026e3b6c051405d8002217a008c01b00220174008831700360044000810f0006006c09b827306b500c600081ca8023000400194b720020722000c01b00ea0004001900100be000403a817b02ee006c3a781b7000616142c5858f046a1ef400884d50ffa44040cf825f04c60ed41b6836f092207fcac587e0802301d40008003003608d40bd8177200200c423e801106da0dbc071932f27c612ac375834328b20efc20480350d0607fc9e0869281c7038c00081c3036e000c00d9001038201d4913801101b211f41de82350f7a00c42c2858f096a066ca2c8181094606442178c0508ee1a0c3479333023e11441978d51013a07c40ef83af0fae271c3df8362823f2704237809d03e216e41d784371ec5027604e8b270562047a0c8c01b00060004800807501c608d400881810946311a0c0c47d0f7a0b5459640e3800201d400d8003200200c4202805f2b1102d6aec82bd052a51d204dcd131106))))) (q (q (q (ReplayFast.packedGroup 6 0x35f402e8ceb1b7637d46eb83ff051e01343ec40a7854a290c2719492814b026c08d944f0966037401b40138026365c06d8ce0813711b404d408b8116002202ecd9b029e38b2013c525014d003e000933b016e00241e38663004e003c24d8446801f003c02e8000804f003c05b81630d761acc07583ad0e6a000420d83990c8257c2007c00126aa02dc078815f0a1a003c0698121027603c405b800f01a60c3c01385e10bc61434aa294ab0032002424d80af07ea0c541778715014a094c4c78db7034233a2057cda519e6068472c40a5801200f43c98829069637cca2d91de801f02dc078944f0a1a17842f19545001203b405290f1049251f4a8f81a52a323d0c17780550516006401380af0a66369468d8dc31bfe003c71a40a581e202dc052850d09361aec32d86c11d8204140c5925908c5041607880b70a1a126c76080a501ef25442c840f18162039c078892f016e0294286865b24b2118c32d925902da02dc052850d0d66078401f85710ae62712078c0e714fe02dc052850d0a7616da073c43d289d034e24d948a81a3099418d40c78d761b1c49040af814602ba05dca710af64ba205bc6bb26a20002052c517289e029435d86b30e661cdc4b7826702ba11d4a989351024902be6db8df28153372c3b48dbc8137026c2ea40a79b5205146a640a580120f1c363873c8137026c2e0944e814709441258db28143535412a8ce1032635ca04ec5930b0a16fa04dc6c10a2e0ae204bccbb0a45025609f80950efa1de451a409594721dec5174091810a5604120400d876a001600681bb001a001435d865b0cca1b2400082ef036e4a4404880eb075a06f444e839b07320b3c34b85f5087a17e470f83e91ad638fc3ed8e0881230014000800d036e017432d8693006606f403ac1210f05017632d86c9075a0c7c17b86928097196c050403380de01b42f64027804e36640a18d4c804f05040a68d58803f513cae48e3c801b0014005c65b0d260edcae48696800b003400583ad0e9619a432e874f0e921a4c34b841901de06ec0de81e3058624640d48004803b1a1c969400b801a06f4005937500960dec069800d00020e6c1c883ad001612d42c585f9003e009c0198cdf037606a405d801d020216d44fd404b86f6034c006800107360e441d6800b096a162c2fc801f004e00cc66f81bb036e0174184831500021bbc26f858b0bf212d40d4818907ce02ec252843d08d6479400e89c10096190c12380b7036233c407c87ba8097231c025403399be06ec0008243242a553c1228033048e00ac69488df0097012c0d4801d1382065410784a5096e101c468809101524e12013c1e703c6560438886830c3a14f200fc0010736002c1c8858b0bf200340dd81b7096a0eb406986ef099a134c26a805b19760b940138cdf048a0174025800105de06a40c483e7092e007422689c102020b24678801f136a0b2c4fd80f7029204643d987b90f7e0c4c45e904280bb06a40c483e7087a35ba013c1e703c6025c34189190c2d002e00681bd001a026c1d6800107220e6c0e880d306f606dc0dd81e10b1a359c04e83150d0a227437886972586337c342811100020bbc2b3845f1346350c02e854d094a4794085869308d6234407e861f0c86091c013800b00ea028c04a8c7716d6313c60f8227190d025602584f509f202540528b6116e60a6c5c440a58b5a029441180a6814b029431482b321fd0256025834b104e4a9c6b1831901a2036c27d407589ee1df438f8b6d17de30842d88c8e801701d405180a900164e5463b8c4f183e108c303400b809613d427c91ab00160252054cd491dd2029e05480e68147324c6568c0d18de33444248b8e80eb13dc3be871f16da007c05b40278b7a222444392bd0f0e1f4c0d680bb004e1e643448add166a2c442cb82971661017666f80750b56263c10581510e3e0d2c41087a700ba553c349405d83b20f9c05789f900b901d603a8551059a155458d8c2917ee0e8c1074075931e01d48dd409d8dde1a1444e86970d7a4f8c21c84ae8137026c6ba4027804e027405140759f1a01d48b8409d8fb6029a04dc1b7001902669c98b8c803b00742c585f902090256899801f255d003600080f101a6026c006874b018d0036006809b012a10fc069843d2142000437786990d2e197434181c7076e0c3499288a70e260b1a04ac09b01a6003421e8405087e27bc04e400d81a6003404d90a100020e441cd80990c12071c96583b72ade055c0c4834d1a6a06a436d809510c104361659252813310148c4869700f6517422080990d31026e006810d0136042e3a5868501c5026e086800d00020e441cd86ef076e0d341a7809b117606a434392cb057e071406487530216266c498410b8d0e1d34085409b8a76070c04d410d801a000408a81c3021a16341c88115076e0d341a7809a821b14841c8839b259606a2085c5390cd9038e625866c816b1bbc35f941e813b00041c886ef0a7650149e89145099a0b12006c6690cc200340698d431ff1003600080f101a600041c8800d013a55bc1db834d069e34d47fc409d8cc219a400086ef0a76027c0e1940301c6576404e8289057a164438880b5242a0c7a082c45118ba55441978d510eee19cc3688d71246504060e987790ef63032006c00d00020e44069809d01e2045204ec58d0cc219a4377809f0386) (ReplayFast.packedGroup 6 0x14c47c414d8b1e00da0a5d375006d01ce10d8072815b0b5c056874f123e364c5ce4147870e4834137858906ce4a0cb0241458e161b8423e80ac827f226c45191e1103e282a09ed2c3158d044e09f8a63022629643bc813c828343642ff8934827f04fcae38a56827f489c0898a5926ea295409f8a5f09ee293c3828a610a9e4b0c52e810f14a504fe527937514aa1c1452882dd022629643a3856314a64c042c68a5708f2576c52d85db25c221e4ae7854f027b489c5304113a896044c52a9375027a514c531413d83d6161409e41138226578453141138dfa29443a3851f0ac6293c08982dd0426297c09f85670b02295c52984792b32238c43192e127ea176c52e930b14b504fe0f58a51149e084c52f8561240104f628881338ac21742097c14307be0d12094cc410ef63112091d33b000104861c38383126d047e9aa800c807b00f455586f7159d017602e837c823712f425d918c822b044c531894b1525044e0518a7b074e293a087c3db0011042e33e868a820b049c30f931481eb0bcc91b40f18e0212fa076c34d076d000e00193d881c7000c07140b5800602d2073c003058d0386001843481bb000c69c40db8006350a02dc00300b5027e001809e81af000c9b340d380061672063c0032651031600195268183000c09940b780064e02059c003284902c60018490815f000c41540ad80061b32054c34d069e1e82053ca4b269629e2052d34b148d028e1d288f68143164c2c2866a81170e442d240759ed63d3c1958f1e80bb299c52083811479013e6098cd48097000c0ae83050e4d011e2c9866a807b1bcc37e8aa680670d742bd40278a6e0de200fc1ed1099006e20b81d680331c14262401186de0a12007c6e10e71002e2b78848801315d44b240078e020f72001c0090006001c0088e2b001e1b1c35d88fd1986002c33186650d92163ca3d8233036e05b494885f902a900260018007002238ac00780b111fa12d401980570802014c00c8055008e002401e83c70bbe17846b58deb1cb239cc12783bb0c06285c1f09331108e532c3c281431c3d004671e8e2b000e003c00581630022091c02e841b1232177c2f0951d003e000c00483c70d76198c36385e328f6367c1198d27113a17e40b680b300362a5c81380270096006402788ef1c6a384c3488d5c809f33e4228401f9c7a000c715800f0016058c35d805d08362464a3d8d27113a367c0018007035238fa008c0072991003e06b8003800e1aec36386650d92177c2f2800300de01b400f80110b96126c5b38cc3036e003ca7282210b1e4a4437c8005007f0c840004011801e000c003803f26da0042007c00f000e000c35d865b0ede025200fc5650006003c00f80070066015c02a80530d761b1c2ef85e1198623f411889db13aa275c4ec86210b42587a00fc00f009e513c21e801e809f000c0038917009b243c3be8902803f003c001806b00d201b403780070cca1b2400280a106e2007a01fc3f3000e00cc02b80530bbe1784480890f120a242431080c0803f14ec44140039c7a00fc00f855f29ca000c00780070d76177c2f28a0901ce1dc40b68d2726da05e400880a9032e28fc705828f19f500fe71e801f0016056c0738003001e001c00483c70d76198c33286b3007e227424d84431a6a186c2318265006e382c6e58cfb05420a3c4e040278cb6199416086bb0eea001c7058ded1a4a0abc0c4401f8d66009c3af8e3d004e1b2433280e7054617942ef8a090642001c001800f0d76196c3ba801f00ea05b2013c65b0d26003c013865b00061aec3ba816d29ca001c36485df0bca187ca278a09003e09d418f83950002367c026804f1189009e71e80e7000e513c00f92fb04ca349c013407585e2207422887771785017600394b0809b177c026877b156e290c53795331519013600385df1582291c6728a74800738f4001804d001e1db4a7285df000e187c35d865b0cca1b240028697093609d400581b70376227415f929126da031c01b816d147e1dec5478ac114ea1a349d9404d809a001c00f83b0809b38f4001800b0cb6199436480c5036e4a4434b804d037a10f403a83a08007489c045811b0016003c003865b19ba2d9c0018695036e10f402e4003800e1b242ef85e10bda547441d826505e2000c2c7881d14dd022e005811b0cb619943648cdd036e4a4471e80070d9217b441d8265289e01341d0400b800e002a026c665087a0a82013c6650d92009a007c007289e17340054007801e001c02685cf011501360268009078e209204dc38501c10136003800f0b96022a007c04d07e6015c0298007001e1b0448082310116170c15c408b809a003c35d865b1206489c3b7808b122d013604d804d0761026e003944f01de026c20b831c8137001c0b0944f01de02fc4be408b8ef205b2026c04d289e001c0b180ef0f99017635d86c1037a06ec3c8404d8d761acc39b83ad000d009e18f86008027256c51382b51339001e1db80070e6238f2003d4450236057400383511ffd001e04d811b02ba513c4b780072c2a0134a6586b32c2e028c007948f014a0174009875f054a19943648377001200f447883510f9a52dc07480ad004e022c95480f5255d0296a4794cb0cca0a84913830f0cca1b244e4409ba89e523c052811b2996199436483770136003c359875f014d0176004803d1c5a)) (q (ReplayFast.packedGroup 6 0x2a4a070d31d01c1069e382879e829b30ac2b58c1a820b1c2c45440d38836246205cc51d0172084401940c7814e2b42056c3872aa101e601b8079029a2afc069870b018e2a3423e86e10a1a4d4454080ad074a069a063c03701a61c2c03c8105018e4d42082c0371502034c5378105180a032408e81d4834f01e40a68abf006e2a6433e85670dfe1dac47192e501a605ac1998ab8820b0b6403c814d157e1bfc0698037153219f42b38113014606c43b588e325ca4d0419840d380f205340d38abe80f300dc0e08a810ee62afc23e80790226028c0e48ab9034e1c2c37088dd01a607540568104834f0d540d341c9806e1dcc55f81a706aa05ae31681d480f3070401b8773157e1a1c9a28c05050201e406580c9057e05acac094190526273409b834682d7069c3bb816b08a1070601b81c108a21c2c15586e108fa1f9418581d5040a4d4c31f89f483831dcc55f8777034d06c6114822d21d22ae20d7c509026506ae2c281eb0265069e9138abc834b069c0d181a5258611440d881af15060b7456381ab0e8215a423c854f26921d6c43c81e883631b6436b818b043a2b020d7ca8305ba1c140c881aa834b06940d3c77d006d069652384510ce609bc0d281a70357571c55841a78e82153c3ad869d113a2a6c38683ab0cf22b1a0d2c26f0ce6235cae392c315362ac44368ac6834706940d38aa303462a9a0d2c1a512a22aaa0d3c1a52bc22aaa0d2d22715521ddc55387790c162a8a0d1c77d033f489c554419398e21df4639406188da182c03092a082a310c49a5409d832602749b68b56813b067c0a881a3013a044a0d1d26116ae067c3b9877716b1067e5aa895116b2067c5a892270ef22d5a0cfc60b16a9067634984190d2d06660008196830f007c34c41839ff2051c93741798b0e04ca0a9c6830c6208e49a7414f82f2209a025c70b03aa11f437088ad009613f2004c00903c902a600480a8828f00244b0409180120242096c00903ed048e0048334824300243f1411f801214c208ec00904010396004853c804f002401340db8012279205fc0091a6d02e600483528157002469a40118012004200fc009003d028600481ec813f00244224095801204b2042c009017d01be004815280db00243db406b80121eba034c0090f59015e00487a480ab00243d1405380120b9a028c0090ec501360048480806b002401a403380120212012c009063900861c8802080472544002877280434dd400486850d261a5c20c89510e961dcc44e92c3271251ac35e93e5013e070c010951d171605dc01a4021801210641719237063609944358d350c861bb41e2811d042a00d406d809f050e10a2009c171028d0026019804d0002008c010802500120e4457c94628013004c0048751012a048c0264025809a0094091800900261d4404a4025809a00940db80051d9a00240d8402580660134ab78025000201a4035806d00de220c1c8811f0a8d00960298025029e00942c9866b00990096026805100261ddc012845109420782029c04d01420134029858b03c1014e01280518a8e0134004803300a206c400640518012109cab7803313a2157408189e902fe270c026805700aa47e400680ab035e258c51589a12a560e8c1ed91228067164c02680a1029e19aa012c779002500264a895e10ee6159c90480130ea2013400680050002163c0db819d029a0144ae38555001200940cf8c2f134e269464e89a8804b013402a8053070e0b740cc833910de05c456993068027004c4168013009a00949908000804b004c019802500a34a740268001116a161c0db800c804b00cc5178937009a01a401080b900a2004c602895b00ae009451c867f000222d46b2839102ce27dc4ce83a901ca069468089e30cd6154428040e584da013402a8ee3223606ac148912911d6158444a403380a2004c602895b00ae06bc4a88a39133a06941d4804d00aa000445a8d6506a20ecc0db89f703d644ac0c392ee8027013402b80ab03461c5491381af11da26fc4ad8a2704e2060c49b812103920bbc4a8899d034a4b9c0198013147255ac0d3879f05960b24418814306964af4413883d01ca23220c1c1a3009a060c00041a3839602ac4ad89bf133a07044e783a3034628e20e5d36d0393000402641c1933a26fc1098a2e837f46cc82584bd237906c626d859080134824004899c834f26fc2d88a26834b256c513822d1339068e055895b00ae01549049375144e278c4ce83db0ca906862ba8479098d067e617897f045a250a004c009133101fe16c8190801301fc4c28981132a26344c483db09ee153c004404d809a489c48b404d809a24745ff81eb033e151a0a7c509029d067e0d08585120223fc026891d00ae068c0cf8908834723ec026891d0d62567447a41a1920601343bc891c833f06bc3bb890e809b1a144a892bb00990676342920900a201b4969419b8e0620f20ccc89303f1064e00081128323153c0ee416d8ad205b20c5c00114e9061e23e870b00be034c302416b8c0a05aa0c1c3512bd10606177800082f3096c072411b823640ea0b7c3a50dfe100c94187ab0cae193c41a836882db05c42a894a282af1c0c0ab415f950a2b445548a9d0d622b2205ec7a70fda08bc05e415da42a07d486a943682af19ec11687fe80bb0e3402e41558efa291a0a8c77d16a1026604c88bc829f) (q (ReplayFast.packedGroup 6 0x237c070802d00561a0c1f89503047e1fac8d991c1152a43e41fd91bd00761fba068c3ad037206cc0dd81eb03c603420a0c1eb08c604161cc839b036622d437783ad03d64dd4082814100f217e40a2c45118ba1b4408095510eee0b7404d8b2482830eb4377810526ea0e641cd81b3116a0dec0dc81bb024e07ac0a08f83211a45748c0808d04ae270408080d912be42dc16e826f02e20abc233879f0ce61a6cb044141a6ea0e6c1d686ef020a04a42b9856b19621df465740d1800200dc05a80d123aa49541798d1f063e2d6c30a8d6e81a30bcc2318d1e80f72814231406f810601ec41d803300de0342087c3b1076a040e0c1906081ff0d3c1a6803281db363c7ab82ad1ecd01a60348571274903ae12f825d06350376036869880bb0174af14099800204c2031c0990302018a063ccf120e902e61d695250d26051c34b40b19ab609ec058928501d654d4a3593210762520c1ea8024816309ec9428d5b01d609eca9a83b102c2098c990835a8127095c126910a80734c6c242858b007101a65bb856916dd01867db80ff08c2024c0db932115f10176050929908ea11cc0124055a44e2922010c0211d9a109c23f8007238a018403c922700aa0174a328471046605fc1da83a101da01a202ec43b08c216ba02ad1c51d9a127c92b922707a60f3cae38007084e11fc3a6823302fe070c02a80dd018e11c402e81fd01621ca40c9405d822601e402e80b912bd017602e83a102fa16cc7bd40c79d9a001c23f84270466040ca3284050d324eb41624061804247141e98007018e3b34a37840500f60182063c47f0e9a179c0a04021804202569138ab28043008455a87790eee01e43058ab080431a1401092a100f100864a88ab1244e1df455940078aca15842ae807900422acc003807f8efa2ac2003c55d0042001c4a88ab48043008404a807f018e042e9a280190225031e2b080790aca257a010c095004201fe08781310db21d14003856100f215942a6807f018e233c43a810b155611e445986530f362a1a085c00700fe15342b08079012a043c0988a4b09fe1594063877d159e235440886d90e9e051416b82e90a8a2b141068209078e0bf408894ee80ff043c098856100f225440aa854d26961b642b0807902162274378870f150601fc553410f800e1594568810f12a22b32087c565000e2b4404a856100f2153408784ef15510256003856100f215942a6809515a205b40d181c1159a043e37b84f7153a043c9618ac88383159404a800712a22b420b6c565012a001c9ba8ad0812b158403c85650382257c0e0816d0ac202541c29375034902560e08561012907064a881c10a1a1c2c0b680070aca1534b088a4b123650fc562868900ca4d4409841c1800e15942a681a312a2584454f95cf25062364a1f8689158905b60038a9302162544547410b8ac2043204ac15500f1001e2b080790ef205b42b28a9114921d3c3b285610aca075c00380a305021a1c07140078aca158403c876512be40145648a9d287e2b0c338855d156615b43a7854d0216001c0898aa90d0e02540a2416d8eca158403c855d0aca05b45248ab304de257ca1f8ac30ce2075c80286ff074a2a74564959910da23920b6c56100e504be03c812f14f21de40b44131826205a69138a76826f1dec03c41338c1601ca098c12f14f201cc0978a790c161ddc0c5412f825e29ac5328705026229a409981132416495435787070e1a16340c58a7314da13dc087854d0a9e1d7453b4133826204bc5358a6914ca4b0c539822d244e571c53b8a6d0a9e3272098c685257601e2097c58300f2489c0e08a76821b1df403c40738ef201e201cc50d0e1613ac0d98133026e4b6c00083b706ae01e4055890680330d441d88351040236841a883b705520d441c882010d321bbc39d92db006e1cd438486f1197613cc22f8d852b160e641bd8951244e1c540e8812100e6006401c8269063e091424f849b0056237c22340398cfe0aa4503869908be0dec1779073062a04bc1d480391c6e4b043bc88e9113e1bea01cc3a9185e08b4896910322223f443bc8039029230dc4de8afd0696188c086412f826204bc0eb41318ef22f6a097c12f0ef22fba097c3a70cfe15c43b588e311c2239c43191e10f160d94adc85bd02ce05a43559051025e132200cc1d1006e0aa400c8a8717ba30445f881fb0aaa233c46c887523f61e2c0b685bd28ae12a200cc2a9003206c40d18a9315a22b14565874704e238dc16e86d70261006601b81ff110e226c1028019192e0f2c6394019845a19ec0e88b530aaa16f4103827105ba0e8c00c96090dae322a103cc230796306a102ccc9185e335433786d710a907ee6088c0303f6301a100c351013e0eda038ca93150e01c456541ffa3c21e1c71b8c45187219ac0fdc5550d1107e6895915d055e3e0a0fbc1f12372167c8db41f18b6a168c8de41ed804a22fa05dc0bb1a4107a63a38d3e8237049c08d41e58c4a2faa0efc76503bd004e2a9801282df15b40b7415d84ba057206dc425287102d636280b4809b013406d41e1809215220efc77b1a05077628d851d0065075e5438a810ef22a120e9c77d15050736000819392be01e2094c7f703250366094877901b104060808c0106aa300a0e5c62b1dcd06c608980a30361013e0278cd08393143428241c18efa25440c541b18746) (ReplayFast.packedGroup 6 0x40406c816f19590126228937103bd006e9ba801503d6010c000801b036e0112016c34d0059006e0f5801526ea010c000936d2c22006c024927d03060ec2024d36d26ea00540f5846f0352012429681bd233d012600a8567008b267c016404380f24dc44af4015875a00542868041813e1cea00ac1eb002a01e49ba803fa44e257a016c00f0082048200ad37506f607ac000839107360e6496d8015007e006a00ac01500020e640f3800f03d64b6c00289d307360eb49ba81e3005a40fc8258eb120622704080828f064e40640229020805b00540f5800125b600141cd83ad26ea00b48ae913f06520402016c01500020e640f3800f03d64b6c00289d307360e4417783ad26ea078c02191811dee2704016828f036a43b418a818c808712d40218f0113820404147832b21f244ac022c1f504ba024200ac1eb00024b6c002839b07224dd4014801480870ca40a18088802b005401f81b502ce00041cc81e7001e07ac96d800513a60e6c1c883ad26ea0dec25a81e303a203644e0810104de224441987d5035a0444016803b08de010c03a806320520abc80e4043a0e603f40ca831f0d8a1afc50880e30c265422016c02d035100fe0da81eb00024b6c002839907360e449ba81e303ce00a40a288c5005b00fc15e40298a9a1b942fc401583d600541bd937500020e441cd839925b6006e2288c5d0da20404aa881df26362c946b885f908b62df200ac1eb00024b6c1cd839126ea4c6c02481290efa15ac66c400f83d606ec0d981b90036003c15e8015005200b49ba8043000222d41cd92db0351010e15e8042805b00a40dc800f057a006c0dd81eb005a1dcc021c11509822a5a016c3b10366000445a80150372003c15e801b03d60d449ba936d035100a600a81b9001e0af400d81b3037607ac076811300021bbc45a802907620d449ba875f035100a60d981b9001e0af40dd801b01da044c00088b5002a07ac1cd92db26ea06a200ac1b9001e0af400d81bb03c600a400a80ed0226000405a82f306420eb418f402b99e2419c1598f28805306e400782bd003606cc0dd81e303ce0bcc09d8029002a03b40898001116a0274015802d1b1641e490e835f229d00b61778113027603cc01482f301aa00b41d6921d031a024c4d7906f1f5e0c9c0a48119017a1eca016c6ef022604ec08382f323ce00b43af8080805b447c843824b135d00ae797832306be48747be40158366078c09d810903d606ec3b9807a801f078c00783ad00560e6401682f3027602d4017831f04ba005490a402d801e00ac1cd81b3116a078c0dd802d003606e40f581e725b600fe0d4823b0122054c66f402da4aa4c5c979802c805706ec3b981b903c6079c015803b99be1cfc31780e4805707ac00094b70132003c1d6801b037206cc0dd9073022a044c00e8395098248bc0e681990392091200ec01d0562203a00ecf771e2a0bd47a34015a50e0882007c1bb003a00ac007801d003606cc0dd81e7002a08f412f83b0802b41cc101922f054e05ca007c01d20e606ec0f581e303ce00ac007930301a6553c308860f123200bc0fe884f28a21b0c54b8015007d00ae98b93330761003e00e801b036606ec0f581e303ce00ec021802b048a00bc007813a80571c24022813b0056066408380ae808b04e400740438ea64ccc42783e50a26011201dc03b010a1d4a01dd073008600ec3f940438002495c54b403b916a03ac46280531356010c58e83a3029900760f181e7003a1d4c1d8401d803a0ec2015c0b501e900760dc80830039006e01d800100d206e40dd81e701fe006c042834d003b00ac00e4085a666213c285847d2b0d00ae0c195810bf6213a00dc1b9057a00ec000806906a206cc45a86ef005606ec0f581e303ce006c0a58451010a14b43af80ad18b9021604e8a891701006e00080ff06a222d406893750a1612d415e86ef03e2006c18881f7010a104420585fd011a07e42f48b4a811b167c87a91af237e449c8ac8f7f03e61154295401b803602348cd40d186a21bbc179813b021220149b880d1233e35e42d1843d2335034615e808103f235bc2d1843d011b42240c78ff0810302741c387730c3101a601583b0809311440c283cc808726ac5fc856b17cd003e385830b001e0984397403b83761dcc0dd81b90056010c08981e703c606cc0f5804903f200ec03480390276123403d406980f2498c4af403b8056010c08981b903ce078c0dd81eb007601261d8825f0ea6090cac0884e80870ec40f58079037206ec0f181e724aa0af43a9922700860d444af40438102027c39f402ba44e00aa01dc03b00860abc54b8f8280872a5c8ae403b952e44aa015c1bb0ee600aa016ca15027500ae0f381e303d606ec0d981b9075a00ac0168001296e073404f80dd0556360c39d8d850a1a105c99f81990276010c7c1915d23023fdc8d991c101e60fec0f0402d940a4c6c246813a805700ac0dd81b308fe2812015c1bb0ee607ac082803707360eb40dc81b3037600ac0cb8f83211a45748c0808d04ae257c00c90b68057078c08280b503d600dc1cc83ad037206cc0dd802b05e604ec18f80290396237c15e8d6f00d2347a015c1eb020a00dc1cc839b036622d417783ad06f606e40dd812703ce270406c883904de05047228f83211a45748c0804901aa023412b90b705520abc0d3912b01a2)))) (q (q (ReplayFast.packedGroup 6 0x13cc1ed81a080bb1a6401280a10e4a4a6202bc68500ba01b425a805b257606941bd8381076204c40ce805680db014c961808307b619e4af080790ade0174ae3808d012a13dc23c884a80bb1c1c012c05d0556016c012803900da068c96d807d2536035c00190052022342c326407d80ba009401c805b00da068c96d81311b5a01444a8804901120e9402a80cd274d01b64a8804901120e9403c857100da04c4115861f0c5a020c3f888e5257a1b74029406d92a2012404483a500a61a8402a80618e7e313408e403992a201e402d81130072401406a403992a2012404483a50dfe0b7401c80950ada1944471816b25ca0ccc041402580ba01e402d80250017002c089402580c2068c02e92db1b5a1a1c4a880790556075430f863f0c8218b4036929b01ae000c4c590111a160094091958d0dc6071410f406d80b604c416d8779010a2b12030c05d00f2016c00581130d0e1a4c02d805d00c2254403e8ac50dae01e4005811300fe1a1c54382dd0c3e18fc31680852536262c0f6806c810b031c0988a4b019a4e842ab407f92a201e4115807f010a292c2e280878a9e0082042c09f1a2101fe4a8862d1596187c46b92bd0dba2a7a03ec951150e016c36f8dad0c6e4a1c089873504562b2c19c80c70b610186039805d8a2e017202dc05b00f2182c03040638e1204b439a4061951e016c03c80850eee5784549405b80c22a3c02d8951152501863be808480b71de40424043913a016c06f806100b61c1c38780630b0e4d6402181eb2b120562031cfc700b50186ae1805bab8e1c1c015800100c2016c03f805b0056000404a405b80fa1c1c015800100c2021c04680610056000403e80870e8a016c386816901061b5416c806300a5021e02d86bf26ee1c1c378877d0a9e062c16c86d90322029203ec7070056000403081d30056000404440618056000403c405b80b61c3caf0803680b71c1c015800100b61c3c3be8aa680b71c3c0158001033d000e34382772536000c889402f805e01f40ad805b03de148a02dc0870556018402d87310761021e030802f045603bc0ad89ef0189018601780ef1ad900be0f5802f02b601840439147012d021e3a5808680c3018405989ef018102ce05980ea818300bc0ad808787620d44060812480c300bc8a38417004a0ec2017c15b092600bc24d8097228e045c2a08590805f126c00783ad02b6030c03089d3039e0a741cc8125005e025c8a384170f82027c59d808704d1030e24980c3093e056c04b80f5228d025e06e8096816702cc00083b1197603fa059c1eb093600041c8815b062a030c079849301f206dc07d851b03ba0aac05980fd2b1647e207ed5d901664cfc134873f048903ee0ad809681f3003c07c81cf000a045c00780f9039e164424991e881f300040618493037a06e4023849b093e0e644e9844901eb568433380b30d2503ce187800081db106c0b2803281cf1d342c580e681d7489c0c9404fa44e013a074d2272c4d036691380d881c7489c0eb40e1a44e04a206ad22702bd0166913805881a3489c0f240c7a44e580205fd22719b102f691381888177489c08040b9a44e06a205bd227107102d691389c0815f489c05d40ada44e317204cd2272aa1024e9138a368123489c488408da44e2b32044d227150902169138a908107489c5644081a44e245203dd227164501469138ac2804f01449178027252210ac21682eb006901de07487c1017d00a6913802880570e440874023953e2b2c1ed8aaa8017164c034807b00164dd401583a31c6e20c495e81a526ea1df42c995c72586008c0b88c7700ee315a011c773004600340db9080805701ec034877d0b260aa454180012b8e1dcc5fa802325860ed40b88893037a06dc01580c680171df403d8069070e48ac30f8a830702002c09e407b92a201a203ac0ff076101a63be87790b260aa41ae875100ea040451881a900d2334c6778acf0e0608b43be8271070e000471b85b1056a1e7c177883104ae050c0058801257a0202034c7510b2601d408082dd05520d740d4877d0ef209c49438ccd0cde1b5c0344075a00a0064000835d0552045400c877900f6020c36c800106ba0d043a095b9106220bc40092bd1022189c0428075150d02163bc801900022b2a041c77d0ef209c4154835d173620644bc8bcf1c6e19ec1168703001616c415a88310f3e096440092bd0286020615b819b069603540a7407b86ba00643a8960080170e8c16e877d04e219ec98a934d2ab6055c11689410286095c1a580f91136228c41091e10f1a1e9c3df87cb1c6e0adc095838701aa4e74005876680eb4b9416d867b04e208b438185b1056a4d244a0819b0f3e0adcad88257067a03ec06a84c307f6536a034d609159d018e23c86f70bba4c141684053a44e2a72024d22715a101162c281ae808707ac0bc403b883203bc019403181da07e2016c11b207640fc25c9036803716fc00ac0150036162c022802d26ea00540f593710399006e00d802d813e075200dc01b26ea00540f581e303ce00c40e68043112600ec1d881bd0059010eac0868312321a4a018c01526e1006e00a93750092006c0f5804300020e7c2fc81e70762193407f8183017206240ce8cbb053e409c0ec865d06060c4421f8031016d01260f5882d0762040c0e6401ba6ea00540f5801b00921dec3bc937112be) (q (ReplayFast.packedGroup 5 0x7e00f9148809b0e641c98022804f009c05a802100f5008e000800326ea008c0018025008a03aa012c0030e16009200dc01b004500fe13380ec807b029c024403b8a9e154c03c40398a1206aa01ac1eb008a000a019c06f007500c638283cb045a04fa017c0bd00d20362013c0b51649008e00a800280431ddc55d401da6ea010c001401982fe009a008c019013e004c001802107620e4c00c800f03ce07ac017808b025e1d3c0b18d831b0a146c019933f0dc2001c0118a01078600440cb80db252206dc0bb81b502f600d411b811300620dfc00e8d2a803307ac6b3401383d6359c0f58013004603da009c039001e000401781e703d600dc01081632602073c01184630026032c980846300021bbc03183b1144a0e644e98927091e077406d82110099004e98080210116409c68f80af03ba085c42d87790032004c04e4039805e00040f3800f007200840f58037036e06d401182bd2602022c23180311b22027405783b107321de442d801380262dda01cc02102c6034c01c815d04ba04d201ccd85063d00860f58163004203bc20b803306ae008420b801516cd0086010869880473b340db92568043099c20d8120803f0e4c058401780ce0da2001c1a300ae000c024801f159e1b4425a803d00b6008401c8113002e2ad423c8a870e8e0b741e48a9f0d022b2c0118af4802f00e40898021002e000c02b81eb0b0215646e8945d0ba2197cac5847308ea1464035861f01ca031c0384039ab3a00860018057003e2b3c0868048803f182c03c80570006012400b805b00d201840894003802e015c02d800303d6567408982710c16016453e8777150600843588093158e1a0c0354003802e015c03c803f0ef20aac01c800308ca193200bc057002e012400f8acf0da200fc03c805b150e0b74525826f01d201941b0805d105d019602b959d036101760f582dd009219cc137874706c2026c418854d153e01742c081db0ba6174420f841708ea1464a0680e51595017654f8ab508f221b40f48acb0bb64a1c562401f8c16016c00b80571496246c024807900d2044c6d68ac50dae01742e28065003e0d44098405d80f2021c024401f8d0e0edc04f8692802f015c02d801700f204dc3bc8571007e02440408055004a00e438480e31b5a020c1d280510fe23204470813123c20d444cb8df6802f007c00b4021874a1964933401f803e017200bc46d00b61d1cace811314760e9c33f80210eee24344858a4715360e1433995950a9623848f086a906c2108c047842105c20b7c00b87cf02e90086ace8113074e1bf402a80532b2a2394471886300421d1c211855b00a207aca2192990106) (ReplayFast.packedGroup 4 0x67c06a837502250066004801d026e0122001c01f00064dd4004801f0017009402c4009801201cc00586450005002e005801500120114010400b8266002600495e100f2006402d8003247a002a00cc0430013015c075801900962b2c02b8acf250e2b140048a4b006a00ac09880d1007a235440880cf150d0026341804d003e1a5c0ce8349004602a400483b88033012c565868300322ad4950803a8097015c56786d100322ad4025854d00765674466846d2542044c30f945d27be222c1e38ac50cde17ac447885d276a2a1a025c05d00322ad4025803d119e21d402f8a9f2b9e00e4555405f80ae03aa025c02b00ba292c3398057159e1b4400c8ab500b609bc02585c480bb015c00f803501d5015e00c8ab5004a042c0988057200a2b2c02e861f0c6e190456281510446292a02ed58b00322ad402b8a87004a042c09882d90db20aac381805d0226035c0c3803d00f207540c88aaa80bb0094085811f00322ad4525803d0ce609b4025c8d710da2a7a00cc04b004a042c09880190a9a017430f8637158a054408f8a4a80bb009434c926f098205fc94292910d6e1afc6c2835706b20eb40738077038d012eacf80ea803300643a6804b003215f407540198032000a02bc60b0075001e196874f0e1600541db8359018a012c02f91f5000d))) (q (ReplayFast.packedGroup 3 0xd3c1a680aa800b001c00d8015001e078c0f380b70022002400283ad08d602ac07280e107de15bc01681bf017602e419483270e7e098481040098046079c2358074800f008c3428773001a00143b781e30d261afc019869680070074004800b000e2334003860b00563f1cac4861f0012001cacf809500a6108c0f5802b026200740248039033e15dc7e38339253e0dec0018055007e4a6422f80f10106022494382d90aae0142003c0090032023400e804901121bfc03c80530cfa15cc003876b01461a1c60280c9023a1a4a003c0090032023447292bd000e401400f400780120064003808c803f00240418053003a) (q (ReplayFast.packedGroup 2 0x1c01181eb002a004c00283510081001e0118007076e0d440024007808a011a002c007000a1a6430f945d0176002406c929b0d2e038405e80b9005e1a0c138804f002e00c4aad80bf2ab202da004c007000a02ec22880ad0132006c01b86d105ba00341da8029009a009c04d929b118900160118005076e) (ReplayFast.packedGroup 0 0x600140158000800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37036 : (runProg 6 (evenMask 217) (s37036,get4 s37036 0) p37036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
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
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h64 h78 h79 h88 h91 h95 h96 h102 h103 h106 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u102 Z2782 102) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37036 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,Z7160,(R u1 Z4 1)⟩,⟨Z864,Z4654,Z864,Z864⟩,⟨(R u4 Z1834 4),(R Z5492 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,(R Z6468 u88 88),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z172 68),Z3749,(R Z7353 u95 95),(R u68 Z172 68)⟩,⟨(R u117 Z1064 117),(R (R Z4806 u78 78) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5799,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2822 53),(R Z6719 u88 88),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4016 u78 78),(R Z7568 u88 88),(R u65 Z421 65)⟩,⟨Z1315,(R Z5141 u103 103),Z1315,Z1315⟩,⟨(R Z2265 u42 42),Z6030,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z3013 57),(R Z6853 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z645,(R (R Z4328 u91 91) u103 103),(R Z7702 u95 95),Z645⟩,⟨Z1507,Z5297,Z1507,Z1507⟩,⟨(R u79 Z2431 79),(R Z6260 u95 95),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3319,(R Z7005 u95 95),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3581,Z7224,(R u65 Z24 65)⟩,⟨Z913,Z4692,Z913,Z913⟩,⟨(R u53 Z1883 53),Z5557,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2668,Z6522,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z219 65),Z3791,(R Z7424 u88 88),(R u65 Z219 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4868 u78 78),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u106 Z2178 106),Z5822,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2918 57),Z6744,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4124,(R Z7597 u95 95),(R u106 Z476 106)⟩,⟨Z1339,Z5175,Z1339,Z1339⟩,⟨Z2287,Z6084,Z2287,Z2287⟩,⟨Z3072,Z6910,Z3072,Z3072⟩⟩,⟨⟨Z667,(R Z4368 u91 91),(R Z7739 u95 95),Z667⟩,⟨(R Z1551 u78 78),Z5338,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2461,(R Z6316 u95 95),Z2461,Z2461⟩,⟨Z3375,(R Z7056 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3637,(R Z7248 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z967 u91 91),(R Z4754 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5584,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u120 Z2710 120),(R Z6588 u95 95),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z304,Z3854,(R Z7457 u95 95),Z304⟩,⟨(R Z1178 u88 88),(R Z4891 u78 78),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2202,Z5850,Z2202,Z2202⟩,⟨(R u121 Z2939 121),Z6775,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4198,(R Z7641 u88 88),(R u4 Z551 4)⟩,⟨Z1404,Z5205,Z1404,Z1404⟩,⟨Z2336,Z6146,Z2336,Z2336⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6944,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4418,(R Z7794 u95 95),(R u79 Z744 79)⟩,⟨(R u65 Z1698 65),Z5400,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,Z6370,Z2482,Z2482⟩,⟨Z3424,Z7078,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3696,Z7307,(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),(R Z4782 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2051 u38 38) u56 56),(R Z5736 u103 103),(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R u117 Z2745 117),Z6654,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3882,(R Z7506 u88 88),(R u4 Z352 4)⟩,⟨(R u57 Z1254 57),Z5074,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2228,Z5970,Z2228,Z2228⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6808,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4251,(R Z7660 u88 88),(R u68 Z589 68)⟩,⟨Z1469,(R Z5265 u103 103),Z1469,Z1469⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6202,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R (R Z3208 u118 118) u128 128),(R Z6975 u88 88),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4615,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1789,(R (R Z5457 u91 91) u103 103),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6422,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3475,(R Z7115 u88 88),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,Z7184,(R u1 Z9 1)⟩,⟨Z882,Z4663,Z882,Z882⟩,⟨(R u68 Z1848 68),(R Z5501 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2639,(R Z6478 u88 88),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z176 1),Z3761,(R Z7364 u95 95),(R u1 Z176 1)⟩,⟨Z1070,(R (R Z4815 u78 78) u103 103),Z1070,Z1070⟩,⟨(R u121 Z2125 121),Z5805,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2843 117),Z6727,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4032 u78 78),(R Z7574 u88 88),(R u65 Z428 65)⟩,⟨Z1320,(R Z5147 u103 103),Z1320,Z1320⟩,⟨(R u106 Z2269 106),Z6042,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3027 121),Z6888,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z655,(R Z4340 u91 91),Z7713,Z655⟩,⟨Z1517,Z5304,Z1517,Z1517⟩,⟨Z2439,Z6274,Z2439,Z2439⟩,⟨Z3335,Z7019,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3586,(R (R Z7229 u88 88) u95 95),(R u65 Z28 65)⟩,⟨Z917,Z4706,Z917,Z917⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5564,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u120 Z2693 120),Z6538,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z242,Z3803,(R Z7431 u88 88),Z242⟩,⟨Z1129,(R Z4874 u78 78),Z1129,Z1129⟩,⟨(R u106 Z2183 106),Z5830,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2927 57),Z6749,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4154,(R Z7601 u95 95),(R Z514 u15 15)⟩,⟨Z1347,Z5180,Z1347,Z1347⟩,⟨Z2302,Z6094,Z2302,Z2302⟩,⟨Z3088,(R Z6920 u88 88),Z3088,Z3088⟩⟩,⟨⟨Z671,Z4392,(R Z7769 u95 95),Z671⟩,⟨Z1571,(R Z5371 u103 103),Z1571,Z1571⟩,⟨Z2465,Z6330,Z2465,Z2465⟩,⟨Z3384,Z7062,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3644,(R Z7261 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R Z4766 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5718 u103 103),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u53 Z2724 53),Z6602,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3861,Z7475,(R u79 Z315 79)⟩,⟨Z1183,(R Z4896 u78 78),Z1183,Z1183⟩,⟨Z2212,Z5856,Z2212,Z2212⟩,⟨(R u121 Z2943 121),(R Z6781 u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4224,(R Z7646 u88 88),(R u4 Z560 4)⟩,⟨(R Z1419 u32 32),(R Z5215 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2346,Z6162,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6959 u88 88),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4528 u103 103),Z7843,(R (R u79 Z754 79) u95 95)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5407,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2489,Z6386,Z2489,Z2489⟩,⟨Z3430,(R Z7086 u95 95),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3725,Z7322,(R u68 Z160 68)⟩,⟨(R Z1018 u88 88),(R (R Z4788 u78 78) u103 103),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5744 u103 103),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u117 Z2750 117),Z6674,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3886,(R Z7513 u95 95),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),Z5087,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,Z5986,Z2237,Z2237⟩,⟨(R u121 Z2979 121),(R (R Z6820 u88 88) u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z605,Z4286,(R Z7668 u88 88),Z605⟩,⟨Z1473,Z5278,Z1473,Z1473⟩,⟨Z2402,Z6214,Z2402,Z2402⟩,⟨(R u64 Z3221 64),(R Z6980 u88 88),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u79 Z793 79),Z4620,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1813 u103 103),(R Z5474 u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2576,Z6432,Z2576,Z2576⟩,⟨Z3495,Z7125,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,Z7202,(R u1 Z14 1)⟩,⟨Z892,Z4670,Z892,Z892⟩,⟨(R u68 Z1857 68),(R Z5508 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2649,Z6494,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z202 65),Z3776,Z7398,(R u65 Z202 65)⟩,⟨Z1090,(R Z4824 u78 78),Z1090,Z1090⟩,⟨(R u106 Z2164 106),Z5810,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u120 (R Z2906 u118 118) 120) u128 128),Z6733,(R (R u120 (R Z2906 u118 118) 120) u128 128),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩⟩,⟨⟨Z440,(R Z4041 u78 78),(R Z7579 u95 95),Z440⟩,⟨Z1328,Z5163,Z1328,Z1328⟩,⟨Z2274,(R Z6054 u88 88),Z2274,Z2274⟩,⟨(R u121 Z3039 121),Z6896,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z659,(R Z4348 u91 91),Z7727,Z659⟩,⟨(R u96 Z1527 96),Z5311,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2448 u103 103),Z6286,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3351,Z7034,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R Z7235 u88 88),(R u65 Z32 65)⟩,⟨Z940,Z4725,Z940,Z940⟩,⟨(R u102 Z1954 102),Z5569,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u120 Z2699 120),Z6558,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z254 u38 38),Z3823,Z7445,(R Z254 u38 38)⟩,⟨Z1137,(R Z4880 u78 78),Z1137,Z1137⟩,⟨(R u106 Z2187 106),Z5837,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2931 121),Z6761,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z519 u15 15),Z4170,(R Z7633 u88 88),(R Z519 u15 15)⟩,⟨Z1363,Z5185,Z1363,Z1363⟩,⟨Z2319,Z6114,Z2319,Z2319⟩,⟨Z3098,Z6932,Z3098,Z3098⟩⟩,⟨⟨Z678,Z4400,(R Z7778 u95 95),Z678⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),Z5388,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨Z2469,Z6342,Z2469,Z2469⟩,⟨Z3390,Z7066,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3682,(R Z7295 u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R Z4770 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1988,(R Z5723 u103 103),Z1988,Z1988⟩,⟨(R u53 Z2729 53),Z6618,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3874,Z7483,(R u4 Z335 4)⟩,⟨(R Z1205 u56 56),(R Z4903 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2219,Z5866,Z2219,Z2219⟩,⟨(R u57 Z2947 57),Z6788,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4232,(R Z7650 u88 88),(R u4 Z566 4)⟩,⟨(R u96 Z1433 96),Z5228,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2352,Z6182,Z2352,Z2352⟩,⟨Z3158,Z6965,Z3158,Z3158⟩⟩,⟨⟨Z758,(R Z4552 u103 103),Z758,Z758⟩,⟨(R u102 Z1744 102),Z5415,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2503 u128 128),(R Z6404 u88 88),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3451,(R Z7098 u95 95),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3730,(R Z7332 u88 88),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),(R Z4793 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u120 (R u102 Z2072 102) 120),(R Z5751 u103 103),(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R u53 Z2760 53),Z6692,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z384 u88 88),(R Z3980 u78 78),Z7528,(R Z384 u88 88)⟩,⟨Z1299,(R Z5099 u91 91),Z1299,Z1299⟩,⟨Z2241,Z5998,Z2241,Z2241⟩,⟨Z2999,(R Z6827 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z609,Z4294,(R Z7678 u88 88),Z609⟩,⟨(R Z1495 u95 95),Z5285,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2407,Z6226,Z2407,Z2407⟩,⟨(R (R Z3260 u95 95) u128 128),Z6986,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z811,Z4632,Z811,Z811⟩,⟨(R Z1817 u103 103),(R Z5480 u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2601,Z6442,Z2601,Z2601⟩,⟨Z3503,(R Z7139 u95 95),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z7212,(R u65 Z20 65)⟩,⟨Z903,Z4682,Z903,Z903⟩,⟨(R u68 Z1863 68),(R Z5540 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2661,Z6506,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z212 65),Z3784,(R Z7411 u88 88),(R u65 Z212 65)⟩,⟨Z1108,(R (R Z4852 u78 78) u103 103),Z1108,Z1108⟩,⟨(R u106 Z2174 106),Z5817,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128),Z6737,(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4046 u78 78),Z7586,(R Z464 u42 42)⟩,⟨Z1335,Z5169,Z1335,Z1335⟩,⟨(R u106 Z2281 106),Z6070,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3066,Z6904,Z3066,Z3066⟩⟩,⟨⟨Z663,(R Z4360 u91 91),(R Z7734 u95 95),Z663⟩,⟨(R u96 Z1537 96),(R Z5325 u91 91),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u64 Z2457 64),Z6306,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3357,Z7048,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3613,Z7242,(R u4 (R u1 Z37 1) 4)⟩,⟨Z950,Z4732,Z950,Z950⟩,⟨(R u102 Z1961 102),Z5576,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u120 Z2704 120),(R Z6578 u95 95),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R Z275 u78 78),Z3837,Z7449,(R Z275 u78 78)⟩,⟨Z1167,(R Z4884 u78 78),Z1167,Z1167⟩,⟨Z2194,Z5842,Z2194,Z2194⟩,⟨(R u121 Z2935 121),Z6768,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4186,(R Z7637 u88 88),(R u79 Z532 79)⟩,⟨Z1394,Z5192,Z1394,Z1394⟩,⟨Z2323,Z6130,Z2323,Z2323⟩,⟨Z3102,(R Z6937 u95 95),Z3102,Z3102⟩⟩,⟨⟨(R u79 Z736 79),Z4412,(R Z7784 u95 95),(R u79 Z736 79)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z5395,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u64 Z2473 64),Z6358,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3417,Z7072,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3689,Z7302,(R u4 Z152 4)⟩,⟨(R u4 Z989 4),(R Z4777 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2001,(R Z5730 u103 103),Z2001,Z2001⟩,⟨(R u53 Z2736 53),Z6638,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3878,Z7494,(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),Z5067,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,Z5954,Z2223,Z2223⟩,⟨(R u57 Z2953 57),Z6793,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4246,(R (R Z7655 u88 88) u95 95),(R u68 Z581 68)⟩,⟨(R u96 Z1439 96),Z5234,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2375 106),Z6190,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u64 Z3174 64),(R Z6971 u88 88),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R Z780 u15 15),Z4604,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1765,(R Z5428 u91 91),Z1765,Z1765⟩,⟨Z2507,Z6412,Z2507,Z2507⟩,⟨Z3470,(R (R Z7109 u88 88) u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3737,(R Z7340 u88 88),(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),(R Z4798 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2095 57),Z5794,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2818 53),Z6714,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3990 u78 78) u91 91),(R Z7536 u95 95),(R u1 Z398 1)⟩,⟨Z1310,Z5109,Z1310,Z1310⟩,⟨Z2249,Z6014,Z2249,Z2249⟩,⟨(R u57 Z3003 57),(R Z6839 u95 95),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4309,(R Z7698 u95 95),(R u79 Z638 79)⟩,⟨(R Z1499 u95 95),Z5292,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2415,(R Z6246 u88 88),Z2415,Z2415⟩,⟨(R u64 Z3267 64),(R Z6992 u95 95),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4646,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1827 4),(R Z5487 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2608 u118 118),(R (R Z6458 u88 88) u95 95),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3531,Z7145,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,Z7167,(R u1 Z5 1)⟩,⟨Z869,Z4656,Z869,Z869⟩,⟨(R u4 Z1836 4),(R Z5493 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2623,(R Z6470 u88 88),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z173 68),Z3756,Z7356,(R u68 Z173 68)⟩,⟨(R u117 Z1065 117),(R (R Z4810 u78 78) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5800,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6720,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4024 u78 78),(R (R Z7569 u88 88) u95 95),(R u65 Z422 65)⟩,⟨Z1316,(R Z5142 u103 103),Z1316,Z1316⟩,⟨(R Z2266 u42 42),Z6034,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3014 57),Z6878,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4334 u91 91),(R Z7703 u95 95),(R Z650 u78 78)⟩,⟨Z1508,Z5300,Z1508,Z1508⟩,⟨Z2433,Z6262,Z2433,Z2433⟩,⟨Z3321,(R Z7006 u95 95),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3582,Z7225,(R u65 Z25 65)⟩,⟨Z914,Z4698,Z914,Z914⟩,⟨(R u53 Z1885 53),Z5558,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2669,Z6524,Z2669,Z2669⟩⟩,⟨⟨Z225,Z3792,(R (R Z7425 u88 88) u95 95),Z225⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4869 u78 78),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u106 Z2179 106),Z5826,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2920 57),Z6745,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4126,(R Z7598 u95 95),(R u106 Z482 106)⟩,⟨Z1340,Z5176,Z1340,Z1340⟩,⟨Z2293,Z6086,Z2293,Z2293⟩,⟨Z3076,Z6913,Z3076,Z3076⟩⟩,⟨⟨Z668,(R Z4378 u103 103),Z7750,Z668⟩,⟨Z1564,Z5339,Z1564,Z1564⟩,⟨(R u64 Z2462 64),Z6318,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3376,Z7057,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3639,(R Z7257 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z968 u91 91),(R Z4761 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R u102 Z1973 102) u118 118),Z5585,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z2716,(R Z6590 u95 95),Z2716,Z2716⟩⟩,⟨⟨(R Z306 u15 15),Z3858,(R Z7458 u95 95),(R Z306 u15 15)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4892 u78 78),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2204,Z5851,Z2204,Z2204⟩,⟨(R u121 Z2940 121),Z6776,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4200,(R (R Z7643 u88 88) u95 95),(R u4 Z554 4)⟩,⟨(R Z1415 u32 32),Z5206,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2342,Z6150,Z2342,Z2342⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6946,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4420,Z7828,(R u79 Z746 79)⟩,⟨(R u65 Z1700 65),Z5401,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,Z6374,Z2484,Z2484⟩,⟨Z3425,Z7079,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3719,(R Z7311 u95 95),(R u4 Z157 4)⟩,⟨(R u68 Z1010 68),(R Z4783 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2052 u38 38),(R Z5737 u103 103),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2747 117),Z6658,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3883,(R Z7508 u88 88),(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),Z5079,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2232,Z5974,Z2232,Z2232⟩,⟨(R u121 Z2976 121),(R Z6809 u95 95),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4252,(R Z7662 u88 88),(R u68 Z590 68)⟩,⟨Z1470,(R Z5266 u103 103),Z1470,Z1470⟩,⟨(R u106 Z2386 106),Z6206,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3209 u118 118),(R Z6977 u88 88),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4616,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1790,(R (R Z5461 u91 91) u103 103),Z1790,Z1790⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6424,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,(R Z7116 u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3548,(R Z7190 u88 88),(R u1 Z11 1)⟩,⟨Z885,Z4664,Z885,Z885⟩,⟨(R u68 Z1851 68),(R Z5502 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2645,(R Z6482 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z180 1),Z3762,(R Z7366 u95 95),(R u1 Z180 1)⟩,⟨Z1076,(R Z4818 u78 78),Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z5806,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2845 117),Z6728,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4037 u78 78),(R Z7575 u88 88),(R u65 Z430 65)⟩,⟨Z1322,Z5158,Z1322,Z1322⟩,⟨(R u106 Z2270 106),Z6046,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3028 121),(R Z6889 u88 88),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z656,(R Z4342 u91 91),Z7714,Z656⟩,⟨Z1518,Z5305,Z1518,Z1518⟩,⟨(R u79 Z2440 79),Z6278,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3337,Z7024,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R Z7230 u88 88),(R u65 Z29 65)⟩,⟨Z926,Z4708,Z926,Z926⟩,⟨(R u117 Z1914 117),Z5565,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2694,Z6546,Z2694,Z2694⟩⟩,⟨⟨Z249,Z3805,(R Z7432 u88 88),Z249⟩,⟨Z1132,(R Z4875 u78 78),Z1132,Z1132⟩,⟨(R u106 Z2184 106),Z5831,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2928 57),(R Z6752 u88 88),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4162,(R Z7602 u95 95),(R Z515 u15 15)⟩,⟨Z1349,Z5181,Z1349,Z1349⟩,⟨Z2306,Z6102,Z2306,Z2306⟩,⟨Z3092,(R Z6923 u95 95),Z3092,Z3092⟩⟩,⟨⟨Z672,Z4394,(R Z7771 u95 95),Z672⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5372 u103 103),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u64 Z2466 64),Z6334,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3385,Z7063,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3645,(R Z7262 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R Z4767 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1982,(R Z5719 u103 103),Z1982,Z1982⟩,⟨(R u53 Z2725 53),Z6606,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3866,Z7476,(R u79 Z321 79)⟩,⟨Z1185,(R Z4897 u78 78),Z1185,Z1185⟩,⟨Z2215,Z5860,Z2215,Z2215⟩,⟨(R u121 Z2944 121),Z6782,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4226,(R Z7647 u88 88),(R u4 Z561 4)⟩,⟨(R Z1420 u32 32),(R Z5216 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2347,Z6170,Z2347,Z2347⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6960,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z4530 u103 103),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R Z1736 u42 42),Z5409,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2493,Z6390,Z2493,Z2493⟩,⟨Z3441,Z7087,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3726,(R Z7323 u95 95),(R u68 Z161 68)⟩,⟨Z1023,(R Z4790 u78 78),Z1023,Z1023⟩,⟨(R u120 (R u102 Z2068 102) 120),(R Z5745 u103 103),(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R u117 Z2751 117),Z6678,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3891,Z7518,(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R Z5088 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,Z5990,Z2238,Z2238⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6824 u88 88),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z606,Z4288,(R Z7670 u88 88),Z606⟩,⟨Z1478,Z5282,Z1478,Z1478⟩,⟨Z2403,Z6218,Z2403,Z2403⟩,⟨Z3237,(R Z6983 u95 95),Z3237,Z3237⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4624,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1814 u103 103),(R Z5476 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2581,Z6434,Z2581,Z2581⟩,⟨Z3496,(R Z7128 u95 95),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R Z7203 u88 88),(R u1 Z15 1)⟩,⟨Z895,Z4672,Z895,Z895⟩,⟨(R u68 Z1859 68),(R Z5534 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2658,(R Z6498 u95 95),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z206 65),Z3778,(R Z7399 u88 88),(R u65 Z206 65)⟩,⟨Z1093,(R Z4825 u78 78),Z1093,Z1093⟩,⟨(R u106 Z2166 106),Z5814,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128),Z6734,(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨Z452,(R Z4042 u78 78),Z7580,Z452⟩,⟨Z1329,Z5164,Z1329,Z1329⟩,⟨Z2276,Z6058,Z2276,Z2276⟩,⟨(R Z3050 u91 91),Z6897,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z660,(R Z4350 u91 91),Z7728,Z660⟩,⟨(R u96 Z1528 96),Z5312,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2454,Z6294,Z2454,Z2454⟩,⟨Z3352,Z7038,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3595,Z7238,(R u65 Z33 65)⟩,⟨Z941,Z4726,Z941,Z941⟩,⟨(R u102 Z1955 102),Z5570,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2700,(R Z6570 u95 95),Z2700,Z2700⟩⟩,⟨⟨(R u102 Z258 102),Z3830,Z7446,(R u102 Z258 102)⟩,⟨Z1146,(R Z4881 u78 78),Z1146,Z1146⟩,⟨(R u106 Z2188 106),Z5838,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2932 121),Z6764,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z520 79),Z4178,(R (R Z7634 u88 88) u95 95),(R u79 Z520 79)⟩,⟨Z1364,Z5186,Z1364,Z1364⟩,⟨Z2320,Z6118,Z2320,Z2320⟩,⟨(R Z3099 u128 128),Z6933,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u79 Z732 79),Z4402,(R Z7779 u95 95),(R u79 Z732 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5389,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u64 Z2470 64),Z6350,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3412,Z7069,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3683,Z7297,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4773 u78 78) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1990,(R Z5724 u103 103),Z1990,Z1990⟩,⟨(R u53 Z2731 53),Z6622,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3875,Z7490,(R u4 Z339 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5058 u91 91),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2220,Z5867,Z2220,Z2220⟩,⟨(R u57 Z2948 57),Z6789,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4234,(R (R Z7652 u88 88) u95 95),(R u68 Z574 68)⟩,⟨Z1435,Z5229,Z1435,Z1435⟩,⟨Z2358,Z6184,Z2358,Z2358⟩,⟨(R u64 Z3169 64),Z6966,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z771,Z4592,Z771,Z771⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5416,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R Z2504 u128 128),Z6406,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3452,Z7099,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3732,(R Z7333 u88 88),(R u68 Z165 68)⟩,⟨(R u53 Z1041 53),(R Z4794 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u120 Z2073 120),(R Z5752 u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u53 Z2762 53),Z6694,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z387,(R Z3982 u78 78),(R Z7533 u95 95),Z387⟩,⟨Z1300,(R Z5100 u91 91),Z1300,Z1300⟩,⟨Z2242,Z6002,Z2242,Z2242⟩,⟨(R u57 Z3000 57),(R Z6830 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4302,(R Z7682 u88 88),(R Z620 u15 15)⟩,⟨(R Z1496 u95 95),Z5289,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2409,Z6234,Z2409,Z2409⟩,⟨(R (R Z3261 u95 95) u128 128),Z6987,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4640,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z5481 u91 91),Z1818,Z1818⟩,⟨Z2602,(R Z6450 u88 88),Z2602,Z2602⟩,⟨Z3505,(R Z7140 u95 95),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,Z7217,(R u65 Z21 65)⟩,⟨Z905,Z4686,Z905,Z905⟩,⟨(R u68 Z1864 68),(R Z5541 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2663,Z6508,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z213 65),Z3786,Z7413,(R u65 Z213 65)⟩,⟨Z1110,(R (R Z4856 u78 78) u103 103),Z1110,Z1110⟩,⟨(R u106 Z2175 106),Z5818,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2914 57),Z6738,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4047 u78 78),(R Z7588 u95 95),(R Z466 u42 42)⟩,⟨Z1336,Z5170,Z1336,Z1336⟩,⟨(R u106 Z2282 106),Z6074,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u64 Z3069 64),(R Z6905 u88 88),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z664,(R Z4362 u91 91),(R Z7735 u95 95),Z664⟩,⟨(R u96 Z1539 96),(R Z5326 u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2458,Z6310,Z2458,Z2458⟩,⟨Z3359,Z7049,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3620,Z7243,(R u4 (R u1 Z38 1) 4)⟩,⟨Z956,(R Z4751 u78 78),Z956,Z956⟩,⟨(R u102 Z1963 102),Z5578,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u120 Z2705 120),(R Z6582 u95 95),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z281,Z3839,Z7450,Z281⟩,⟨Z1174,(R Z4886 u78 78),Z1174,Z1174⟩,⟨Z2196,Z5844,Z2196,Z2196⟩,⟨(R u121 Z2936 121),Z6769,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4190,(R Z7638 u88 88),(R Z543 u91 91)⟩,⟨Z1396,(R Z5193 u91 91),Z1396,Z1396⟩,⟨Z2325,(R Z6134 u95 95),Z2325,Z2325⟩,⟨(R Z3103 u128 128),Z6938,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u79 Z738 79),Z4414,(R Z7787 u95 95),(R u79 Z738 79)⟩,⟨(R u1 Z1663 1),Z5396,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2474 64),Z6362,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3418,(R Z7073 u95 95),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3691,Z7303,(R u4 Z153 4)⟩,⟨(R u4 Z990 4),(R Z4778 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2002,(R Z5731 u103 103),Z2002,Z2002⟩,⟨(R u117 Z2742 117),Z6642,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3879,Z7498,(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z5070,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z5958,Z2224,Z2224⟩,⟨(R u57 Z2955 57),(R Z6797 u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4248,(R (R Z7656 u88 88) u95 95),(R u68 Z583 68)⟩,⟨(R Z1444 u91 91),(R Z5259 u103 103),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u102 Z2376 102),Z6194,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3183,(R Z6972 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4612,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1782,(R Z5429 u91 91),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6414 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3471,(R Z7112 u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3738,(R Z7344 u95 95),(R u68 Z169 68)⟩,⟨(R u117 Z1058 117),(R (R Z4799 u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2100 57),Z5795,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2819 53),Z6715,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z3992 u78 78) u91 91),Z7549,(R u1 Z402 1)⟩,⟨Z1311,Z5112,Z1311,Z1311⟩,⟨Z2261,Z6018,Z2261,Z2261⟩,⟨(R u57 Z3010 57),Z6845,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4310,(R Z7699 u95 95),(R u79 Z639 79)⟩,⟨Z1500,Z5293,Z1500,Z1500⟩,⟨Z2418,Z6250,Z2418,Z2418⟩,⟨(R u64 Z3270 64),Z6997,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4648,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1828 4),(R Z5488 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2609 u118 118),(R (R Z6460 u88 88) u95 95),(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3534,Z7149,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3545,Z7174,(R u1 Z7 1)⟩,⟨Z873,Z4661,Z873,Z873⟩,⟨(R u4 Z1837 4),(R Z5497 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2634,(R Z6473 u88 88),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z174 68),Z3758,Z7358,(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),(R (R Z4811 u78 78) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2121 121),Z5801,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6722 u95 95),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4028 u78 78),(R Z7571 u88 88),(R u65 Z424 65)⟩,⟨Z1317,(R Z5145 u103 103),Z1317,Z1317⟩,⟨Z2267,Z6036,Z2267,Z2267⟩,⟨(R u57 Z3015 57),Z6884,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z653,(R Z4336 u91 91),Z7705,Z653⟩,⟨Z1509,Z5301,Z1509,Z1509⟩,⟨(R u79 Z2434 79),Z6266,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3323,(R Z7007 u95 95),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3583,(R Z7227 u88 88),(R u65 Z26 65)⟩,⟨Z915,Z4702,Z915,Z915⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5559,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2675,Z6526,Z2675,Z2675⟩⟩,⟨⟨Z228,Z3794,(R Z7429 u88 88),Z228⟩,⟨(R Z1127 u118 118),(R Z4871 u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u106 Z2180 106),Z5827,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2921 57),Z6746,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4130 u91 91),(R Z7599 u95 95),(R Z487 u78 78)⟩,⟨Z1344,Z5177,Z1344,Z1344⟩,⟨Z2295,Z6090,Z2295,Z2295⟩,⟨Z3086,Z6914,Z3086,Z3086⟩⟩,⟨⟨Z669,(R Z4380 u103 103),Z7754,Z669⟩,⟨Z1566,(R Z5366 u103 103),Z1566,Z1566⟩,⟨Z2463,Z6322,Z2463,Z2463⟩,⟨Z3380,Z7058,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3641,(R Z7259 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z969 u91 91),(R Z4763 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R u102 Z1974 102) u118 118),Z5586,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u53 Z2721 53),(R Z6592 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3859,(R Z7459 u95 95),(R Z307 u15 15)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4893 u78 78),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2207,Z5852,Z2207,Z2207⟩,⟨(R u121 Z2941 121),Z6777,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4212 u103 103),(R Z7644 u88 88),(R u4 Z555 4)⟩,⟨(R Z1417 u32 32),Z5207,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2344,Z6154,Z2344,Z2344⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6950 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4520 u103 103),Z7833,(R u79 Z749 79)⟩,⟨Z1706,Z5402,Z1706,Z1706⟩,⟨Z2485,Z6378,Z2485,Z2485⟩,⟨Z3427,Z7080,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3721,Z7317,(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),(R (R Z4784 u78 78) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5741 u103 103),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u117 Z2748 117),Z6662,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3884,(R Z7509 u88 88),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),Z5081,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,Z5978,Z2233,Z2233⟩,⟨(R u121 Z2977 121),(R Z6818 u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4254 u91 91),(R Z7664 u88 88),(R u68 Z592 68)⟩,⟨Z1471,(R Z5267 u103 103),Z1471,Z1471⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6208,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3211,(R Z6978 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z791 79),Z4618,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1799,(R (R Z5462 u91 91) u103 103),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6426,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,(R Z7119 u95 95),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,Z7197,(R u1 Z12 1)⟩,⟨Z887,Z4666,Z887,Z887⟩,⟨(R u68 Z1853 68),(R Z5506 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2647,(R Z6484 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z186 1),Z3763,(R Z7367 u95 95),(R u1 Z186 1)⟩,⟨Z1087,(R Z4819 u78 78),Z1087,Z1087⟩,⟨(R u121 Z2128 121),Z5808,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2847 117),Z6731,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4039 u78 78),(R Z7576 u88 88),(R u65 Z431 65)⟩,⟨Z1325,Z5159,Z1325,Z1325⟩,⟨(R u106 Z2271 106),Z6050,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3036 121),Z6890,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z657,(R Z4344 u91 91),Z7715,Z657⟩,⟨Z1519,Z5306,Z1519,Z1519⟩,⟨(R u79 Z2443 79),Z6280,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3339,Z7027,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R Z7231 u88 88),(R u65 Z30 65)⟩,⟨Z935,Z4722,Z935,Z935⟩,⟨(R u117 Z1917 117),Z5566,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2697 120),Z6550,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R Z250 u38 38),Z3806,Z7440,(R Z250 u38 38)⟩,⟨Z1134,(R Z4876 u78 78),Z1134,Z1134⟩,⟨(R u106 Z2185 106),Z5835,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2929 57),(R Z6755 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z517,Z4166,(R Z7603 u95 95),Z517⟩,⟨Z1355,Z5182,Z1355,Z1355⟩,⟨Z2316,Z6106,Z2316,Z2316⟩,⟨Z3093,Z6928,Z3093,Z3093⟩⟩,⟨⟨Z675,Z4396,(R Z7773 u95 95),Z675⟩,⟨(R u96 Z1644 96),Z5383,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2467,Z6338,Z2467,Z2467⟩,⟨Z3386,Z7064,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3647,Z7275,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R Z4768 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1984,(R Z5720 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2726 53),Z6610,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z330 u103 103),Z3868,Z7479,(R Z330 u103 103)⟩,⟨(R Z1203 u32 32),(R Z4901 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2216,Z5861,Z2216,Z2216⟩,⟨(R u121 Z2945 121),Z6783,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4228,(R Z7648 u88 88),(R u4 Z563 4)⟩,⟨(R u96 Z1431 96),(R Z5219 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2348,Z6174,Z2348,Z2348⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6961,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4546 u103 103),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R (R Z1738 u38 38) u42 42),Z5410,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2495,Z6394,Z2495,Z2495⟩,⟨Z3445,Z7091,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3727,Z7328,(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),(R Z4791 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u120 (R u102 Z2070 102) 120),(R Z5746 u103 103),(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R (R u117 Z2752 117) u118 118),Z6682,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R u68 Z373 68),Z3966,Z7519,(R u68 Z373 68)⟩,⟨(R Z1282 u91 91),(R Z5095 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2239,Z5992,Z2239,Z2239⟩,⟨(R u121 Z2981 121),(R Z6825 u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z607,Z4290,(R Z7671 u88 88),Z607⟩,⟨Z1479,Z5283,Z1479,Z1479⟩,⟨Z2404,Z6222,Z2404,Z2404⟩,⟨(R Z3258 u128 128),Z6984,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),Z4626,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1815,(R Z5478 u91 91),Z1815,Z1815⟩,⟨Z2582,Z6438,Z2582,Z2582⟩,⟨Z3498,Z7131,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,Z7205,(R u1 Z17 1)⟩,⟨Z899,Z4674,Z899,Z899⟩,⟨(R u68 Z1860 68),(R Z5535 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2659,(R Z6500 u95 95),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z207 65),Z3780,Z7400,(R u65 Z207 65)⟩,⟨Z1098,(R (R Z4850 u78 78) u103 103),Z1098,Z1098⟩,⟨(R u106 Z2167 106),Z5815,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u120 (R (R Z2908 u88 88) u118 118) 120),Z6735,(R u120 (R (R Z2908 u88 88) u118 118) 120),(R u120 (R (R Z2908 u88 88) u118 118) 120)⟩⟩,⟨⟨Z461,(R Z4043 u78 78),Z7582,Z461⟩,⟨Z1331,Z5165,Z1331,Z1331⟩,⟨Z2278,(R Z6066 u95 95),Z2278,Z2278⟩,⟨Z3052,Z6898,Z3052,Z3052⟩⟩,⟨⟨Z661,(R Z4352 u91 91),Z7730,Z661⟩,⟨(R u96 Z1530 96),(R Z5320 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2455,Z6298,Z2455,Z2455⟩,⟨Z3353,(R Z7041 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R Z7239 u95 95),(R u65 Z34 65)⟩,⟨Z942,Z4728,Z942,Z942⟩,⟨(R u102 Z1957 102),Z5571,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2701,(R Z6574 u95 95),Z2701,Z2701⟩⟩,⟨⟨(R u102 Z264 102),Z3833,Z7447,(R u102 Z264 102)⟩,⟨Z1151,(R Z4882 u78 78),Z1151,Z1151⟩,⟨Z2189,Z5840,Z2189,Z2189⟩,⟨(R u121 Z2933 121),Z6766,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z523,Z4182,(R Z7635 u88 88),Z523⟩,⟨Z1365,Z5190,Z1365,Z1365⟩,⟨Z2321,(R Z6122 u88 88),Z2321,Z2321⟩,⟨(R Z3100 u128 128),(R Z6934 u88 88),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u79 Z733 79),Z4404,(R Z7780 u95 95),(R u79 Z733 79)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z5390,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u64 Z2471 64),Z6351,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3413,(R Z7070 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3684,(R Z7298 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R Z4775 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1995,(R Z5725 u103 103),Z1995,Z1995⟩,⟨(R u53 Z2732 53),Z6630,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3876,Z7491,(R u4 Z340 4)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5059,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2221,Z5868,Z2221,Z2221⟩,⟨(R u57 Z2950 57),Z6790,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4236,(R (R Z7653 u88 88) u95 95),(R u68 Z577 68)⟩,⟨Z1436,Z5232,Z1436,Z1436⟩,⟨Z2364,(R Z6186 u88 88),Z2364,Z2364⟩,⟨(R u64 Z3170 64),Z6967,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z773,Z4596,Z773,Z773⟩,⟨(R u102 Z1750 102),Z5417,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2505 u128 128),Z6408,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3456,(R Z7107 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3733,(R (R Z7334 u88 88) u95 95),(R u68 Z166 68)⟩,⟨(R u53 Z1043 53),(R Z4796 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u120 Z2076 120),Z5789,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2806,Z6702,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),(R Z3984 u78 78),(R Z7534 u95 95),(R u1 Z389 1)⟩,⟨Z1302,(R Z5101 u91 91),Z1302,Z1302⟩,⟨Z2247,Z6006,Z2247,Z2247⟩,⟨(R u57 Z3001 57),Z6835,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z621 u15 15),Z4306,(R Z7688 u95 95),(R Z621 u15 15)⟩,⟨(R Z1497 u95 95),Z5290,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2412,Z6238,Z2412,Z2412⟩,⟨(R Z3263 u95 95),Z6988,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u65 Z840 65),Z4642,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),(R Z5485 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2606,(R Z6454 u88 88),Z2606,Z2606⟩,⟨Z3506,(R Z7141 u95 95),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R Z7218 u95 95),(R u65 Z22 65)⟩,⟨Z908,Z4688,Z908,Z908⟩,⟨Z1865,Z5552,Z1865,Z1865⟩,⟨Z2665,Z6514,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z214 65),Z3787,(R Z7414 u95 95),(R u65 Z214 65)⟩,⟨Z1119,(R (R Z4857 u78 78) u103 103),Z1119,Z1119⟩,⟨(R u106 Z2176 106),Z5820,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2916 57),(R Z6739 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z469,(R Z4048 u78 78),Z7593,Z469⟩,⟨Z1337,Z5172,Z1337,Z1337⟩,⟨(R u106 Z2284 106),Z6076,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u64 Z3070 64),Z6906,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z665,(R Z4364 u91 91),(R Z7737 u95 95),Z665⟩,⟨(R u96 Z1541 96),Z5333,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2459,Z6312,Z2459,Z2459⟩,⟨Z3372,Z7053,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3632,Z7244,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z964 u91 91),(R Z4752 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u102 Z1965 102),Z5579,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2706,(R Z6584 u95 95),Z2706,Z2706⟩⟩,⟨⟨(R Z302 u15 15),Z3840,(R Z7454 u95 95),(R Z302 u15 15)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4887 u78 78),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2198,Z5845,Z2198,Z2198⟩,⟨(R u121 Z2937 121),(R Z6770 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z546,(R Z4194 u91 91),(R Z7639 u88 88),Z546⟩,⟨Z1397,Z5194,Z1397,Z1397⟩,⟨Z2330,Z6138,Z2330,Z2330⟩,⟨(R Z3104 u128 128),Z6941,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u79 Z740 79),Z4415,(R Z7788 u95 95),(R u79 Z740 79)⟩,⟨(R u1 Z1668 1),Z5397,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2476,(R Z6366 u95 95),Z2476,Z2476⟩,⟨Z3420,Z7076,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3692,Z7304,(R u4 Z154 4)⟩,⟨(R u68 Z999 68),(R Z4779 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2003,(R Z5732 u103 103),Z2003,Z2003⟩,⟨(R u117 Z2743 117),Z6644,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3880,(R Z7502 u88 88),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),Z5071,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,Z5962,Z2225,Z2225⟩,⟨(R u121 Z2973 121),Z6798,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4249,(R (R Z7657 u88 88) u95 95),(R u68 Z586 68)⟩,⟨Z1447,(R Z5260 u103 103),Z1447,Z1447⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6198 u95 95),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R (R Z3205 u118 118) u128 128),(R (R Z6973 u88 88) u95 95),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4613,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1787,(R Z5430 u91 91),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6416 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3472,(R Z7113 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3739,Z7349,(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5796,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2820 53),Z6716,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3996 u78 78),Z7558,(R u65 Z415 65)⟩,⟨Z1313,Z5113,Z1313,Z1313⟩,⟨(R Z2263 u42 42),Z6020,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 Z3011 57),(R Z6851 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4314 u91 91),(R Z7700 u95 95),(R u79 Z640 79)⟩,⟨Z1505,Z5295,Z1505,Z1505⟩,⟨Z2428,Z6254,Z2428,Z2428⟩,⟨(R u64 Z3276 64),Z6998,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4650,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1831 4),(R Z5489 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2610,(R Z6462 u88 88),Z2610,Z2610⟩,⟨Z3538,Z7150,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3546,Z7178,(R u1 Z8 1)⟩,⟨Z879,Z4662,Z879,Z879⟩,⟨(R u4 Z1838 4),(R Z5498 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2635,(R Z6474 u88 88),Z2635,Z2635⟩⟩,⟨⟨Z175,Z3759,Z7359,Z175⟩,⟨(R u117 Z1069 117),(R (R Z4812 u78 78) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2123 121),Z5804,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6726,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4030 u78 78),(R Z7573 u88 88),(R u65 Z427 65)⟩,⟨Z1319,(R Z5146 u103 103),Z1319,Z1319⟩,⟨(R Z2268 u42 42),Z6038,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3026 121),Z6886,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z654,(R Z4338 u91 91),Z7709,Z654⟩,⟨Z1510,Z5302,Z1510,Z1510⟩,⟨(R u79 Z2437 79),Z6270,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3331,Z7013,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3585,(R Z7228 u88 88),(R u65 Z27 65)⟩,⟨Z916,Z4704,Z916,Z916⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5563,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R Z2691 u56 56),(R Z6534 u95 95),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z236,Z3801,(R Z7430 u88 88),Z236⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z4873 u78 78),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u106 Z2181 106),Z5829,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2926 57),Z6748,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z493,Z4134,(R Z7600 u95 95),Z493⟩,⟨Z1346,Z5178,Z1346,Z1346⟩,⟨Z2299,Z6092,Z2299,Z2299⟩,⟨Z3087,Z6919,Z3087,Z3087⟩⟩,⟨⟨Z670,Z4388,Z7763,Z670⟩,⟨Z1568,(R Z5370 u103 103),Z1568,Z1568⟩,⟨(R u64 Z2464 64),Z6326,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3382,(R Z7059 u95 95),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3642,(R Z7260 u95 95),Z88⟩,⟨Z970,(R Z4765 u78 78),Z970,Z970⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5717 u103 103),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u53 Z2722 53),(R Z6594 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u79 Z309 79),Z3860,Z7474,(R u79 Z309 79)⟩,⟨(R Z1181 u95 95),(R Z4895 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2210,Z5855,Z2210,Z2210⟩,⟨(R u121 Z2942 121),Z6780,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4220,(R Z7645 u88 88),(R u4 Z557 4)⟩,⟨Z1418,(R Z5213 u91 91),Z1418,Z1418⟩,⟨Z2345,Z6158,Z2345,Z2345⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6956,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4524 u103 103),Z7834,(R (R u79 Z752 79) u95 95)⟩,⟨Z1712,Z5406,Z1712,Z1712⟩,⟨Z2487,Z6382,Z2487,Z2487⟩,⟨Z3428,Z7082,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3722,(R Z7320 u88 88),(R u68 Z159 68)⟩,⟨(R u68 Z1016 68),(R Z4785 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5742 u103 103),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u117 Z2749 117),Z6666,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3885,Z7512,(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),Z5086,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,(R Z5982 u88 88),Z2236,Z2236⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6819 u88 88),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z599,Z4258,(R Z7665 u88 88),Z599⟩,⟨Z1472,Z5277,Z1472,Z1472⟩,⟨Z2401,Z6210,Z2401,Z2401⟩,⟨(R u64 Z3216 64),(R Z6979 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4619,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1805,(R (R Z5463 u91 91) u103 103),Z1805,Z1805⟩,⟨Z2560,Z6430,Z2560,Z2560⟩,⟨Z3493,Z7124,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3563,Z7198,(R u1 Z13 1)⟩,⟨Z891,Z4668,Z891,Z891⟩,⟨(R u68 Z1854 68),(R Z5507 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2648,(R Z6486 u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z193 1),Z3775,Z7392,(R u1 Z193 1)⟩,⟨Z1088,(R Z4823 u78 78),Z1088,Z1088⟩,⟨(R u106 Z2163 106),Z5809,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u120 Z2891 120),Z6732,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z436,(R Z4040 u78 78),Z7578,Z436⟩,⟨Z1326,Z5162,Z1326,Z1326⟩,⟨(R u106 Z2272 106),Z6052,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3037 121),(R Z6892 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z658,(R Z4346 u91 91),Z7724,Z658⟩,⟨Z1520,Z5310,Z1520,Z1520⟩,⟨(R u79 Z2446 79),Z6282,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3341,Z7031,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R Z7233 u88 88),(R u65 Z31 65)⟩,⟨Z938,Z4724,Z938,Z938⟩,⟨(R u102 Z1952 102),Z5567,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u120 Z2698 120),Z6554,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z251 u38 38),Z3808,(R Z7444 u95 95),(R Z251 u38 38)⟩,⟨Z1135,(R Z4877 u78 78),Z1135,Z1135⟩,⟨(R u106 Z2186 106),Z5836,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2930 121),Z6760,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4168,Z7605,(R Z518 u15 15)⟩,⟨Z1358,Z5184,Z1358,Z1358⟩,⟨Z2318,Z6110,Z2318,Z2318⟩,⟨Z3094,Z6929,Z3094,Z3094⟩⟩,⟨⟨Z676,Z4398,(R Z7777 u95 95),Z676⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z5387,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u64 Z2468 64),Z6340,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3388,Z7065,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3651,Z7294,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4769 u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1986,(R Z5722 u103 103),Z1986,Z1986⟩,⟨(R u53 Z2728 53),Z6614,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z334,Z3873,Z7480,Z334⟩,⟨(R (R Z1204 u32 32) u56 56),(R Z4902 u78 78),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2217,Z5862,Z2217,Z2217⟩,⟨Z2946,(R Z6784 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z564 4),Z4230,(R Z7649 u88 88),(R u4 Z564 4)⟩,⟨(R u96 Z1432 96),(R Z5220 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2351,Z6178,Z2351,Z2351⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6962 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4548 u103 103),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5411,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2498,(R Z6402 u88 88),Z2498,Z2498⟩,⟨Z3446,(R Z7095 u88 88),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3729,Z7329,(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R Z4792 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z2071 102),(R Z5750 u103 103),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u53 Z2758 53),Z6690,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3978 u78 78),(R Z7522 u95 95),(R u68 Z378 68)⟩,⟨Z1288,(R Z5096 u91 91),Z1288,Z1288⟩,⟨Z2240,(R Z5994 u95 95),Z2240,Z2240⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6826 u88 88),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z608,Z4292,(R Z7673 u88 88),Z608⟩,⟨Z1481,Z5284,Z1481,Z1481⟩,⟨Z2406,Z6224,Z2406,Z2406⟩,⟨(R (R Z3259 u95 95) u128 128),Z6985,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4628,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1816 u103 103),(R Z5479 u91 91),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2585,Z6440,Z2585,Z2585⟩,⟨Z3501,Z7133,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R Z7206 u95 95),(R u1 Z18 1)⟩,⟨Z901,Z4676,Z901,Z901⟩,⟨(R u68 Z1862 68),(R Z5539 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2660,Z6502,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z208 65),Z3782,(R Z7402 u95 95),(R u65 Z208 65)⟩,⟨Z1101,(R (R Z4851 u78 78) u103 103),Z1101,Z1101⟩,⟨(R u106 Z2173 106),Z5816,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128),(R Z6736 u88 88),(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4044 u78 78),Z7584,(R Z462 u42 42)⟩,⟨Z1334,Z5166,Z1334,Z1334⟩,⟨(R u106 Z2280 106),(R Z6068 u95 95),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u64 Z3065 64),Z6903,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z662,(R Z4358 u91 91),(R Z7733 u95 95),Z662⟩,⟨Z1533,(R Z5324 u91 91),Z1533,Z1533⟩,⟨Z2456,(R Z6302 u88 88),Z2456,Z2456⟩,⟨Z3355,(R Z7044 u95 95),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3606,Z7241,(R u4 (R u1 Z36 1) 4)⟩,⟨Z944,Z4730,Z944,Z944⟩,⟨(R u102 Z1959 102),Z5575,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u120 Z2703 120),(R Z6576 u95 95),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u102 Z270 102),Z3835,Z7448,(R u102 Z270 102)⟩,⟨Z1155,(R Z4883 u78 78),Z1155,Z1155⟩,⟨Z2190,Z5841,Z2190,Z2190⟩,⟨(R u121 Z2934 121),(R Z6767 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4184,(R Z7636 u88 88),(R u79 Z526 79)⟩,⟨Z1367,Z5191,Z1367,Z1367⟩,⟨Z2322,Z6126,Z2322,Z2322⟩,⟨(R Z3101 u128 128),Z6936,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u79 Z735 79),Z4410,(R Z7782 u95 95),(R u79 Z735 79)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z5394,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨Z2472,(R Z6354 u88 88),Z2472,Z2472⟩,⟨Z3415,Z7071,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3686,Z7301,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),(R Z4776 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1998,(R Z5729 u103 103),Z1998,Z1998⟩,⟨(R u53 Z2735 53),Z6634,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3877,(R Z7492 u95 95),(R u4 Z341 4)⟩,⟨Z1235,Z5066,Z1235,Z1235⟩,⟨Z2222,Z5872,Z2222,Z2222⟩,⟨(R u57 Z2951 57),Z6791,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4242,(R (R Z7654 u88 88) u95 95),(R u68 Z580 68)⟩,⟨(R u96 Z1438 96),Z5233,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6188 u88 88),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u64 Z3172 64),Z6968,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4600,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5424 u91 91),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R Z2506 u128 128),Z6410,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3469,(R Z7108 u88 88),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3735,(R Z7339 u88 88),(R u68 Z167 68)⟩,⟨(R u117 Z1053 117),(R Z4797 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2083,Z5793,Z2083,Z2083⟩,⟨(R u53 Z2817 53),Z6713,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3987 u78 78),(R Z7535 u95 95),(R u1 Z392 1)⟩,⟨Z1305,Z5108,Z1305,Z1305⟩,⟨Z2248,Z6010,Z2248,Z2248⟩,⟨(R u57 Z3002 57),Z6836,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4308,(R Z7697 u95 95),(R u79 Z637 79)⟩,⟨Z1498,Z5291,Z1498,Z1498⟩,⟨Z2413,Z6242,Z2413,Z2413⟩,⟨(R u64 Z3265 64),Z6989,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4644,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1825 4),(R Z5486 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2607 u118 118),(R Z6456 u88 88),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3530,(R Z7142 u95 95),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z7221,(R u65 Z23 65)⟩,⟨Z911,Z4690,Z911,Z911⟩,⟨Z1871,Z5556,Z1871,Z1871⟩,⟨Z2666,Z6518,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z218 65),Z3789,(R Z7423 u88 88),(R u65 Z218 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z4858 u78 78) u103 103),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u106 Z2177 106),Z5821,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2917 57),Z6743,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4122,Z7594,(R u106 Z470 106)⟩,⟨Z1338,Z5173,Z1338,Z1338⟩,⟨Z2285,Z6082,Z2285,Z2285⟩,⟨(R u64 Z3071 64),(R Z6908 u95 95),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z666,(R Z4366 u91 91),(R Z7738 u95 95),Z666⟩,⟨Z1544,Z5334,Z1544,Z1544⟩,⟨(R u64 Z2460 64),(R Z6314 u95 95),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3373,Z7055,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3633,Z7245,(R u68 (R u65 Z62 65) 68)⟩,⟨Z966,(R (R Z4753 u78 78) u91 91),Z966,Z966⟩,⟨(R u102 Z1968 102),Z5580,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u120 Z2709 120),(R Z6586 u95 95),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R Z303 u15 15),Z3841,(R Z7456 u95 95),(R Z303 u15 15)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4888 u78 78),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2200,Z5846,Z2200,Z2200⟩,⟨(R u121 Z2938 121),Z6774,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4196 u91 91),(R Z7640 u88 88),(R u4 Z548 4)⟩,⟨Z1398,Z5201,Z1398,Z1398⟩,⟨Z2334,Z6142,Z2334,Z2334⟩,⟨Z3105,Z6942,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z742 79),Z4416,(R Z7789 u95 95),(R u79 Z742 79)⟩,⟨(R u65 Z1689 65),Z5398,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2481,(R Z6368 u95 95),Z2481,Z2481⟩,⟨Z3422,Z7077,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3694,Z7305,(R u4 Z155 4)⟩,⟨(R u68 Z1004 68),(R Z4781 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2030,(R Z5735 u103 103),Z2030,Z2030⟩,⟨(R u117 Z2744 117),Z6646,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3881,(R (R Z7503 u88 88) u95 95),(R u4 Z351 4)⟩,⟨(R u57 Z1253 57),Z5072,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2226,Z5966,Z2226,Z2226⟩,⟨(R u121 Z2974 121),Z6803,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4250,(R (R Z7658 u88 88) u95 95),(R u68 Z587 68)⟩,⟨Z1450,(R Z5261 u103 103),Z1450,Z1450⟩,⟨(R u106 Z2380 106),(R Z6200 u95 95),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z6974 u88 88),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4614,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1788,(R (R Z5456 u91 91) u103 103),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6418,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3473,(R Z7114 u88 88),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3741,Z7350,(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),(R (R Z4805 u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5797,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2821 53),Z6718,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4008 u78 78) u103 103),(R Z7567 u88 88),(R u65 Z418 65)⟩,⟨Z1314,Z5114,Z1314,Z1314⟩,⟨(R Z2264 u42 42),Z6022,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3012 57),(R Z6852 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4316 u91 91),(R Z7701 u95 95),(R u79 Z641 79)⟩,⟨Z1506,Z5296,Z1506,Z1506⟩,⟨Z2430,Z6256,Z2430,Z2430⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),(R Z7004 u95 95),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨Z859,Z4652,Z859,Z859⟩,⟨(R u4 Z1833 4),(R Z5491 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2611 u118 118),(R Z6466 u88 88),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3539,Z7155,Z3539,Z3539⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37036 ok37036)
