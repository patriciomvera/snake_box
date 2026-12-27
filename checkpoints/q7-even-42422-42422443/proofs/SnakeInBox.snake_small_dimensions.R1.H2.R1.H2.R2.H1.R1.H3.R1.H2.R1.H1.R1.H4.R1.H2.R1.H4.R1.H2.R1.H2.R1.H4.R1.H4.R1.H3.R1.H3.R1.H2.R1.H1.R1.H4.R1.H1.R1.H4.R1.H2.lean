import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s40658 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293461) (lf 8560081973902582349860) (lf 90117)) (node (lf 88255274414891845003001860) (lf 138547391594580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325179) (lf 1022425976594284558) (lf 17114325179) (lf 17114325179)) (node (lf 128108474179749) (lf 1153002877996924942) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1646727) (lf 3211601) (lf 8560172059089269456956) (lf 1646727)) (node (lf 12550758539) (lf 8855464070661142249516) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769540) (lf 1022413883174158368) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1663147) (lf 8191029990041315360788) (lf 1663147) (lf 1663147))) (node (node (lf 11879456909) (lf 3187075) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 102261024522298) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716465226405969936) (lf 1022425979412856888) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419314385) (lf 8191147084731138834454) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12550627467) (lf 12483354682) (lf 12550627467) (lf 12550627467)) (node (lf 12819259543) (lf 1080983764853276756) (lf 12819259543) (lf 12819259543)) (node (lf 119311374549144) (lf 140754334449752) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056315) (lf 1153035864151556122) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597573) (lf 3227943) (lf 7305703377987562766374) (lf 1597573)) (node (lf 1368103) (lf 125353251864672) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 1130511268542185492) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071984270166999238) (lf 6493947546356924235790) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 5033271307) (lf 3277145) (lf 1153030369009254462) (lf 5033271307)) (node (lf 97318390292621) (lf 9298122879135705120814) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 1044959918857977888) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 6789194534027151147028) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013756563) (lf 1105925) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 125358016593996) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1130517868296405052) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 8560145016600784257046) (lf 974899) (lf 974899))) (node (node (lf 12684894357) (lf 14362402902) (lf 12684894357) (lf 12684894357)) (node (lf 1515701) (lf 9372081014206750490710) (lf 1515701) (lf 1515701)) (node (lf 16980336845) (lf 1153002877862707212) (lf 16980336845) (lf 16980336845)) (node (lf 17249050813) (lf 7010555469509138186272) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1155205) (lf 3227961) (lf 7969849220534656024624) (lf 1155205)) (node (lf 3825541159) (lf 1135033558861054054) (lf 3825541159) (lf 3825541159)) (node (lf 12027736542807803314182) (lf 846759199962005526) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257893) (lf 8560009904213916385294) (lf 15638257893) (lf 15638257893))) (node (node (lf 9887797105876965343236) (lf 3514795) (lf 8191291226307494019142) (lf 9887797105876965343236)) (node (lf 8707709976289488486540) (lf 8043699249423435006004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906513101) (lf 1044959919126413348) (lf 15906513101) (lf 15906513101)) (node (lf 17114734831) (lf 5903651740395191353366) (lf 17114734831) (lf 17114734831))) (node (node (lf 14429659287) (lf 11678048302) (lf 14429659287) (lf 14429659287)) (node (lf 31339638579221) (lf 126458199326806) (lf 31339638579221) (lf 31339638579221)) (node (lf 65427317907479) (lf 972881979761164350) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007157) (lf 6936696432321592819738) (lf 2007157) (lf 2007157))) (node (node (lf 6375612439) (lf 16107044869) (lf 6375612439) (lf 6375612439)) (node (lf 103916399648923) (lf 1022398488668962828) (lf 103916399648923) (lf 103916399648923)) (node (lf 12913288357932669026390) (lf 8191048000041778364428) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 1148555359906676926) (lf 7674692299359418548256) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 335879) (lf 3195205) (lf 8191201146618365050936) (lf 335879)) (node (lf 15637815465) (lf 112161729380396) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 1022413882771505178) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 7969849201842958352398) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 3359083) (lf 1187857) (lf 1187857)) (node (lf 131403519221903) (lf 9371972909123995729972) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966939791) (lf 1022418282294476848) (lf 14966939791) (lf 14966939791)) (node (lf 13577312605488510992464) (lf 7231844335302459260950) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416393367) (lf 98964972666932) (lf 12416393367) (lf 12416393367)) (node (lf 134702591025317) (lf 131956697071716) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917878962176150) (lf 1022435875957178438) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1684415537855905878) (lf 1153022670011826202) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 6509830161) (lf 112156629106695) (lf 6509830161) (lf 6509830161)) (node (lf 12685107381) (lf 1022439170599796748) (lf 12685107381) (lf 12685107381)) (node (lf 811075) (lf 8191147079233580695564) (lf 811075) (lf 811075)) (node (lf 3260681) (lf 1153029267484344352) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286727) (lf 3277079) (lf 8560118002699601379364) (lf 286727)) (node (lf 99517413499043) (lf 1026938371845161046) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 1044959917650018318) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 6493929531958414721038) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1646725) (lf 3342673) (lf 1153030368875036732) (lf 1646725)) (node (lf 26941055131661) (lf 102266258800686) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107521035) (lf 1130506871300915232) (lf 6107521035) (lf 6107521035)) (node (lf 8389533805) (lf 6051252713483388846100) (lf 8389533805) (lf 8389533805))) (node (node (lf 14027202705) (lf 3416479) (lf 14027202705) (lf 14027202705)) (node (lf 97318524526737) (lf 8412679170193105797178) (lf 97318524526737) (lf 97318524526737)) (node (lf 16174948557) (lf 1022439173552586808) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107210014928) (lf 8191183113528157863958) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 120409073868939) (lf 1135009369605242938) (lf 120409073868939) (lf 120409073868939)) (node (lf 104465954128022) (lf 1035953265466703956) (lf 104465954128022) (lf 104465954128022)) (node (lf 12765696389844703002650) (lf 140754334498910) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007675) (lf 1153049058291286042) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597575) (lf 3440941) (lf 8560118003799113007142) (lf 1597575)) (node (lf 10847144904496058220550) (lf 126450683084807) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681115941660810297348) (lf 1022435872601735188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 7231817309306648477710) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3391835) (lf 1153040264614051902) (lf 10403029131)) (node (lf 97318390243469) (lf 102266661453876) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386436) (lf 1022413883442593828) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484301) (lf 7969822183543728963604) (lf 16980484301) (lf 16980484301))) (node (node (lf 46732801122323) (lf 11543814188) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959840803) (lf 139651667968076) (lf 3959840803) (lf 3959840803)) (node (lf 48933972369429) (lf 1022439173821022268) (lf 48933972369429) (lf 48933972369429)) (node (lf 111830139851395718072385586) (lf 1153029266813255702) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1548449) (lf 14630838362) (lf 1548449) (lf 1548449)) (node (lf 12416622745) (lf 1144034160576036954) (lf 12416622745) (lf 12416622745)) (node (lf 16913219788) (lf 6124994649384040972300) (lf 16913219788) (lf 16913219788)) (node (lf 14093884496544902529118) (lf 8191147090228696973344) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1153029268558086192) (lf 1105927)) (node (lf 7046766629) (lf 1144052852743716988) (lf 7046766629) (lf 7046766629)) (node (lf 14430052551) (lf 1022431474689376278) (lf 14430052551) (lf 14430052551)) (node (lf 16175145189) (lf 1153012773601722382) (lf 16175145189) (lf 16175145189))) (node (node (lf 11610988683) (lf 3457381) (lf 1153040265822011472) (lf 11610988683)) (node (lf 34637904994343) (lf 1080962874132299828) (lf 34637904994343) (lf 34637904994343)) (node (lf 15906480269) (lf 1022418281623388198) (lf 15906480269) (lf 15906480269)) (node (lf 1958119) (lf 6936669408524805292054) (lf 1958119) (lf 1958119))) (node (node (lf 1677910037) (lf 963865986829303854) (lf 1677910037) (lf 1677910037)) (node (lf 31339638464533) (lf 14630518874) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 1130525565012131902) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852564565) (lf 7969714100451206758426) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812127759) (lf 16912449541) (lf 1812127759) (lf 1812127759)) (node (lf 9224227824150620029082) (lf 1022407284762116108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114587351) (lf 6936696424625011425292) (lf 17114587351) (lf 17114587351)) (node (lf 17249050865) (lf 1153024869437767712) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 335877) (lf 3342661) (lf 8560181064089500958776) (lf 335877)) (node (lf 3154485291) (lf 11543511084) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 1022424877887946778) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 1153029266276384782) (lf 1941731) (lf 1941731))) (node (node (lf 5435957263) (lf 3375473) (lf 5435957263) (lf 5435957263)) (node (lf 131404458745999) (lf 112162668904506) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978771065159878) (lf 1022425978875985968) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13577312604388730732592) (lf 8191075027137100775446) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14563877013) (lf 98964972765236) (lf 14563877013) (lf 14563877013)) (node (lf 9002857885867424759972) (lf 138553901154406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 140754334302278) (lf 1777753) (lf 1777753)) (node (lf 16443580633) (lf 7231979445490303877146) (lf 16443580633) (lf 16443580633))) (node (node (lf 2617548835) (lf 1035940073407561804) (lf 2617548835) (lf 2617548835)) (node (lf 16980091067) (lf 140754333827084) (lf 16980091067) (lf 16980091067)) (node (lf 1859779) (lf 1153024868095590412) (lf 1859779) (lf 1859779)) (node (lf 3178765) (lf 8191291205416773091360) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548875) (lf 3244321) (lf 1153024869706203172) (lf 548875)) (node (lf 125905692598437) (lf 119855693693018) (lf 125905692598437) (lf 125905692598437)) (node (lf 13356277955) (lf 1022407285298987028) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 7231799294908138962958) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1384601) (lf 3490133) (lf 1153035866433257532) (lf 1384601)) (node (lf 26941055082509) (lf 117659421818926) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 1022424878290599968) (lf 14698520779) (lf 14698520779)) (node (lf 7315693645) (lf 7674566191972782178324) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812127763) (lf 3539325) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833321) (lf 1144016568389992506) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579089) (lf 140754334187576) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464106941382832) (lf 7305757412386998288406) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1319067) (lf 13691314252) (lf 1319067) (lf 1319067)) (node (lf 1515577) (lf 981902372954128470) (lf 1515577) (lf 1515577)) (node (lf 14967070931) (lf 6051171644292049518604) (lf 14967070931) (lf 14967070931)) (node (lf 2056379) (lf 7231862355198526914592) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335443) (lf 3211569) (lf 8560181054193896308774) (lf 1335443)) (node (lf 11745419427) (lf 138546787385351) (lf 11745419427) (lf 11745419427)) (node (lf 918844288368394372) (lf 140752723279892) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243913) (lf 6493974567954688507918) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476787339) (lf 3539291) (lf 1153030369411907652) (lf 11476787339)) (node (lf 130304007577741) (lf 117659824472116) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531337228) (lf 1130506871569350692) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1957999) (lf 8191201126827155750932) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645284720644) (lf 94566926155820) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12148170915) (lf 15301640276) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623764) (lf 1130531062436134972) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007219) (lf 1153035863883120662) (lf 2007219) (lf 2007219))) (node (node (lf 1548429) (lf 1106016) (lf 1548429) (lf 1548429)) (node (lf 94905178124558541550665754) (lf 1144052852273938528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338139) (lf 8559964867118130970636) (lf 6510338139) (lf 6510338139)) (node (lf 115457101795695841518534718) (lf 7231952427191074488352) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 581639) (lf 3506491) (lf 8560226095687728234544) (lf 581639)) (node (lf 11342766245) (lf 95669054717996) (lf 11342766245) (lf 11342766245)) (node (lf 127008023044291) (lf 1130525562327777302) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175145129) (lf 8191147080333092323342) (lf 16175145129) (lf 16175145129))) (node (node (lf 13758734477) (lf 3408231) (lf 13758734477) (lf 13758734477)) (node (lf 91277957943850287122169870) (lf 9371909858729212428340) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966988999) (lf 1022421580158320678) (lf 14966988999) (lf 14966988999)) (node (lf 1958063) (lf 8191048005539336503318) (lf 1958063) (lf 1958063))) (node (node (lf 2214797333) (lf 1144009971319816199) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025198314593222676) (lf 138553095848026) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881991) (lf 1022431477776384068) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007269) (lf 8191093043734633545754) (lf 2007269) (lf 2007269))) (node (node (lf 6375563279) (lf 17046683653) (lf 6375563279) (lf 6375563279)) (node (lf 1548349) (lf 846753702403866636) (lf 1548349) (lf 1548349)) (node (lf 53332689952801) (lf 8191075021639542636556) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227907) (lf 7969849211738563002400) (lf 3227907) (lf 3227907)))) (node (node (node (lf 335897) (lf 3260743) (lf 8191327247407931654200) (lf 335897)) (node (lf 11745468587) (lf 138550008840236) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 1022435873004388378) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 8560289127390813863950) (lf 1958115) (lf 1958115))) (node (node (lf 3288604689) (lf 3482023) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959233624260750) (lf 12483035194) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065127054) (lf 1044959919931719728) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 141303419363505) (lf 6494001593950499291158) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7969822190145161576596) (lf 1026919680147488820) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9002857885867424645268) (lf 139654889193596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332425) (lf 1130525566220091472) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248886969) (lf 8560145018799807512602) (lf 17248886969) (lf 17248886969))) (node (node (lf 11476983971) (lf 1144026464464650316) (lf 11476983971) (lf 11476983971)) (node (lf 16980091053) (lf 1022405085873045518) (lf 16980091053) (lf 16980091053)) (node (lf 57731139018789) (lf 1153035863212032012) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293453) (lf 1153040262600785952) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 1153029267752779812) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 1135026961791287386) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161633475) (lf 846758100450377748) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 8191029986742780477454) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1138699) (lf 3490135) (lf 1153043563014766652) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 126455514972206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663115) (lf 1022435873407041568) (lf 1663115) (lf 1663115)) (node (lf 7315497005) (lf 1153009475469443092) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 8855234388183685070992) (lf 13690896460) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107603027) (lf 891816086956720188) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 1153024868766679062) (lf 958547) (lf 958547))) (node (node (lf 12684845197) (lf 1106004) (lf 12684845197) (lf 12684845197)) (node (lf 171527639466008) (lf 1135024762163822678) (lf 171527639466008) (lf 171527639466008)) (node (lf 14698569883) (lf 8190993956846249820172) (lf 14698569883) (lf 14698569883)) (node (lf 1711436586065756220) (lf 7305658338692754096160) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 106501) (lf 3424565) (lf 8560118009296671146032) (lf 106501)) (node (lf 8486285992611741450374) (lf 1035953267547095140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026932878649892996) (lf 1130491477466808342) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13282128667113555558440) (lf 7231844330904412749838) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 8191327254005001420868) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 126455917625396) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980237) (lf 1022425978070679588) (lf 13758980237) (lf 13758980237)) (node (lf 8523735143) (lf 8560172037099036901396) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237015) (lf 1080958476085460999) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 17046683732) (lf 1466515) (lf 1466515)) (node (lf 52232775721031) (lf 1022424880303865918) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 1153043560464629782) (lf 1859795) (lf 1859795))) (node (node (lf 4228128795) (lf 15301927012) (lf 4228128795) (lf 4228128795)) (node (lf 105016045559987) (lf 9372081028500401651824) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825364451415) (lf 6125012663782550487052) (lf 69825364451415) (lf 69825364451415)) (node (lf 140203773386943) (lf 8560118000500578123808) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1630343) (lf 3350935) (lf 1153043562209460272) (lf 1630343)) (node (lf 11879653541) (lf 7896017206044386557996) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 1022405086678351898) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 7010609502809062080526) (lf 893003) (lf 893003))) (node (node (lf 9731956875) (lf 3228009) (lf 9731956875) (lf 9731956875)) (node (lf 97318524477583) (lf 1080962874132398132) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966988943) (lf 1022435873809694758) (lf 14966988943) (lf 14966988943)) (node (lf 62129722695761) (lf 6493974572352735019030) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5972959257) (lf 12080021511) (lf 5972959257) (lf 5972959257)) (node (lf 99517816152213) (lf 16107044960) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631447) (lf 1044959921273897028) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443547829) (lf 7969786158045244817434) (lf 16443547829) (lf 16443547829))) (node (node (lf 6375858199) (lf 112159112200268) (lf 6375858199) (lf 6375858199)) (node (lf 68723570810925) (lf 1130511268005314572) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585320401457315872) (lf 7674584201973245181964) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3383707) (lf 7305793446681575456800) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1106053) (lf 3375437) (lf 7969849227131725791292) (lf 1106053)) (node (lf 11745452195) (lf 8412679162496524402732) (lf 11745452195) (lf 11745452195)) (node (lf 15638012101) (lf 140752723329050) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 5903633724897170210836) (lf 1859787) (lf 1859787))) (node (node (lf 10805715087) (lf 3506547) (lf 10805715087) (lf 10805715087)) (node (lf 62125695672361) (lf 138550948364346) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192781) (lf 140754334122032) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 8191102048734865047574) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6107389979) (lf 1144013269854748679) (lf 6107389979) (lf 6107389979)) (node (lf 12819308711) (lf 1144026463994642508) (lf 12819308711) (lf 12819308711)) (node (lf 12691792317210438467608) (lf 1022439175700070488) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140753864818872) (lf 7674737332057157451802) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 55528894308389) (lf 6443139079) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705583) (lf 1022418280012775438) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 5534689832924518449166) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178773) (lf 6789194542823244169252) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 548869) (lf 3326229) (lf 1153018272636338212) (lf 548869)) (node (lf 88255274414894044026257412) (lf 138547525812308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200551866543) (lf 1022431474152505358) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307497435301) (lf 5682272792713718054926) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187973) (lf 3244369) (lf 1153029269363392572) (lf 1187973)) (node (lf 6862972516324592599178) (lf 98967723868206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 1022418281220735008) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 5903651739295679725588) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940557) (lf 3219847) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 1080966172667183162) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396716473473078722576) (lf 1022431476971077688) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419314353) (lf 1153018271696814102) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14698111115) (lf 918836587491065914) (lf 14698111115) (lf 14698111115)) (node (lf 12013854871) (lf 1135026961187029076) (lf 12013854871) (lf 12013854871)) (node (lf 1794139) (lf 1044959923018727518) (lf 1794139) (lf 1794139)) (node (lf 1024123) (lf 1153040262198132762) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1138823) (lf 3260711) (lf 7674638259462424887334) (lf 1138823)) (node (lf 56627600613411) (lf 125351037239303) (lf 56627600613411) (lf 56627600613411)) (node (lf 55531042086981) (lf 1022425976996937748) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071984270166999206) (lf 6789095451536813932558) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1812062219) (lf 3293529) (lf 8191291221909447508030) (lf 1812062219)) (node (lf 103915460059301) (lf 1080959575597514798) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 140752723378208) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 6936768486617095995412) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161240211) (lf 783720902088310828) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 126457528238156) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 972880880249536572) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 1153025968278323222) (lf 811091) (lf 811091))) (node (node (lf 1319061) (lf 14630469637) (lf 1319061) (lf 1319061)) (node (lf 1515689) (lf 1026940568519573594) (lf 1515689) (lf 1515689)) (node (lf 1794253) (lf 5682272791614206427148) (lf 1794253) (lf 1794253)) (node (lf 16980484285) (lf 7231916398394055458848) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1220741) (lf 3277113) (lf 1153025970023153712) (lf 1220741)) (node (lf 7046766631) (lf 1135033558995271782) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 1022420479572934678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145191) (lf 1153009475066789902) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 1153043563685855302) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 9371864822732938641460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432077) (lf 140752723410980) (lf 14027432077) (lf 14027432077)) (node (lf 1974511) (lf 6125012669280108625942) (lf 1974511) (lf 1974511))) (node (node (lf 14429642899) (lf 918829990421299246) (lf 14429642899) (lf 14429642899)) (node (lf 33538661834773) (lf 131955757547606) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215151174) (lf 1022435875420307518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566565) (lf 7010483408616565243930) (lf 8389566565) (lf 8389566565))) (node (node (lf 4228128783) (lf 16107217008) (lf 4228128783) (lf 4228128783)) (node (lf 105015911276699) (lf 1022399588180606988) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070935) (lf 6051252709085342334988) (lf 14967070935) (lf 14967070935)) (node (lf 17249067261) (lf 7969840204539308245024) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 598023) (lf 3227973) (lf 1153024871048380472) (lf 598023)) (node (lf 15637881001) (lf 11543412780) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 846761398985261082) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 8191210130727875624974) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 3391851) (lf 1140973581) (lf 1140973581)) (node (lf 96218744414351) (lf 9371981916323250487348) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966907023) (lf 846773493613166640) (lf 14966907023) (lf 14966907023)) (node (lf 13577312605488510992432) (lf 7305631311597431685142) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563877015) (lf 98961684070407) (lf 14563877015) (lf 14563877015)) (node (lf 134702591025301) (lf 138553766936676) (lf 134702591025301) (lf 134702591025301)) (node (lf 972895731106496662) (lf 1022439174492110918) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17248985321) (lf 7010609509406131847194) (lf 17248985321) (lf 17248985321))) (node (node (lf 1297089471455625232) (lf 112159246516300) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 139100906021045) (lf 1130525561656688652) (lf 139100906021045) (lf 139100906021045)) (node (lf 811043) (lf 1153018271025725452) (lf 811043) (lf 811043)) (node (lf 3293449) (lf 7674737335355692335136) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548871) (lf 3326231) (lf 7231970443788607258660) (lf 548871)) (node (lf 125905692565667) (lf 1035945570965700694) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 140752723230734) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 6789077437138304417806) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1253521) (lf 3375445) (lf 7969930291925018607676) (lf 1253521)) (node (lf 24741897609229) (lf 9297996778346138517550) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256454401242972170) (lf 855771896774901792) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 7584194637) (lf 6493974571253223391252) (lf 7584194637) (lf 7584194637))) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 9298140900131284402234) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027432081) (lf 1130525564609478712) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107210014896) (lf 1153022669743390742) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 981886983751221386) (lf 13690830853) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 101167016493206) (lf 1144039658134208596) (lf 101167016493206) (lf 101167016493206)) (node (lf 12765696389844702937114) (lf 140753059471464) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2072827) (lf 6493992592248802672672) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1204363) (lf 3457325) (lf 1153022670817132582) (lf 1204363)) (node (lf 10847144907794660253702) (lf 126452897726560) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 97926681115943860034904068) (lf 1022439171136667668) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454243941) (lf 7969687072256372719630) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476770955) (lf 3440987) (lf 1153043563148984382) (lf 11476770955)) (node (lf 130304007577765) (lf 8412553066105004310580) (lf 130304007577765) (lf 130304007577765)) (node (lf 12248998395249496195084) (lf 1022418281489170468) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16980484269) (lf 8560117993903508357140) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182836929063844724740) (lf 11543830572) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3959840787) (lf 14362001492) (lf 3959840787) (lf 3959840787)) (node (lf 48933972254741) (lf 1130525564877914172) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 7674737329858134196246) (lf 2056437) (lf 2056437))) (node (node (lf 12684796045) (lf 786437) (lf 12684796045) (lf 12684796045)) (node (lf 1531963) (lf 8486529214475047567450) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 7010438364923710062604) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529086) (lf 8560081971703559094304) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 122887) (lf 3391803) (lf 1153030368069730352) (lf 122887)) (node (lf 3825606697) (lf 1144052852273938439) (lf 3825606697) (lf 3825606697)) (node (lf 15503794375) (lf 1130517865746268182) (lf 15503794375) (lf 15503794375)) (node (lf 15638241481) (lf 6936768483318561112078) (lf 15638241481) (lf 15638241481))) (node (node (lf 13758472331) (lf 3506533) (lf 1153043564356943952) (lf 13758472331)) (node (lf 26941189316623) (lf 1144013269855010868) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 846767996055027750) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 7010456384819777716246) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797335) (lf 95666572099630) (lf 2214797335) (lf 2214797335)) (node (lf 33538661720085) (lf 125358956118106) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110882003) (lf 1044959920871243838) (lf 122610110882003) (lf 122610110882003)) (node (lf 7852564533) (lf 8191075029336124031002) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228079639) (lf 16912523388) (lf 4228079639) (lf 4228079639)) (node (lf 9224227824150619963546) (lf 1022408384273760268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139652943790294) (lf 7010483400919983849484) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304291885296) (lf 7231979448788838760480) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 204817) (lf 3162439) (lf 7969930289725995352120) (lf 204817)) (node (lf 3959791659) (lf 125355869110316) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 1022425977399590938) (lf 7047159881) (lf 7047159881)) (node (lf 2056429) (lf 1153030365788028942) (lf 2056429) (lf 2056429))) (node (node (lf 2214731789) (lf 3408241) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 12482936890) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 999913480043151502) (lf 1022431476434206768) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 141303419363561) (lf 8560009908611962896406) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416458905) (lf 98962489376775) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424759956) (lf 139653412798566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 1022435876628267088) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580601) (lf 7674701303260138422298) (lf 16443580601) (lf 16443580601))) (node (node (lf 11208532131) (lf 1080976068271767559) (lf 11208532131) (lf 11208532131)) (node (lf 12685058221) (lf 1022398488803180558) (lf 12685058221) (lf 12685058221)) (node (lf 1859747) (lf 7674701295563557027852) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 8560226086891635212320) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 7969849213937586257956) (lf 286739)) (node (lf 125906229469349) (lf 119855827910746) (lf 125906229469349) (lf 125906229469349)) (node (lf 13624713411) (lf 1022408384810631188) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 7305586271203111387150) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1646745) (lf 3359063) (lf 8191327249606954909756) (lf 1646745)) (node (lf 33538393350157) (lf 119858445107246) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 1022425977802244128) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 7969714097152671875092) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 9371972912422530613306) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823225868432) (lf 855787289937690684) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818463007429755056) (lf 7969840199041750106134) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10403094669) (lf 688133) (lf 10403094669) (lf 10403094669)) (node (lf 1405154423310975000) (lf 9298140915524447191126) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14967070923) (lf 6493893502061884063756) (lf 14967070923) (lf 14967070923)) (node (lf 2072701) (lf 8560027928508030550048) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3244337) (lf 1153035864956862502) (lf 1597587)) (node (lf 127005338427555) (lf 138547525812320) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412634141899923931268) (lf 140754333892628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243881) (lf 6789122473134578204686) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624270987) (lf 3244383) (lf 7969930296323065118788) (lf 13624270987)) (node (lf 103915460010125) (lf 119858847760436) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 1022421580024102948) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211047) (lf 1153024868632461332) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147925139) (lf 94564442800135) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 15435874388) (lf 12148170899) (lf 12148170899)) (node (lf 12544308434414017740820) (lf 140750105632828) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056419) (lf 8191327228716233981974) (lf 2056419) (lf 2056419))) (node (node (lf 846764701211852940) (lf 15301640197) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 94905178124558541550600218) (lf 9298194966416557129828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701911) (lf 1153003977374351372) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887647) (lf 7674674284960909033504) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1171591) (lf 3522875) (lf 1153035865627951152) (lf 1171591)) (node (lf 11879653543) (lf 98967589650476) (lf 11879653543) (lf 11879653543)) (node (lf 15503909063) (lf 1044959918186889238) (lf 15503909063) (lf 15503909063)) (node (lf 8855486620552901755048) (lf 1153018271159943182) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7527046280383705464964) (lf 3424615) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015240155307) (lf 9298140896832749518900) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040730823) (lf 1022424878693253158) (lf 16040730823) (lf 16040730823)) (node (lf 1974385) (lf 8559982887014198624278) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 837768495663366196) (lf 3825410069) (lf 3825410069)) (node (lf 101716973740197) (lf 139652607492186) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 1022435875822960708) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007221) (lf 6789194537325686030362) (lf 2007221) (lf 2007221))) (node (node (lf 6375858203) (lf 17046741118) (lf 6375858203) (lf 6375858203)) (node (lf 33539064504365) (lf 1022420478901846028) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287299617) (lf 1153009474932572172) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293443) (lf 8191210140623480274976) (lf 3293443) (lf 3293443)))) (node (node (node (lf 598041) (lf 3293511) (lf 1153040264211398712) (lf 598041)) (node (lf 11611234467) (lf 139649520484396) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 1022439171539320858) (lf 15638012103) (lf 15638012103)) (node (lf 2056431) (lf 1153043559927758862) (lf 2056431) (lf 2056431))) (node (node (lf 5436088337) (lf 3359091) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 125356808634426) (lf 1450033) (lf 1450033)) (node (lf 1071978770662473870) (lf 140749300326448) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507191877809) (lf 6789149499130388987926) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 1035926877187244039) (lf 1269787) (lf 1269787)) (node (lf 12819308723) (lf 8412697194487219961932) (lf 12819308723) (lf 12819308723)) (node (lf 53332287332377) (lf 1044959922079203408) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248755897) (lf 1153025968546758682) (lf 17248755897) (lf 17248755897))) (node (node (lf 12013887651) (lf 117656804573268) (lf 12013887651) (lf 12013887651)) (node (lf 1135011022429913260) (lf 1022407284896333838) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280644) (lf 1153040261258608652) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326221) (lf 8560289137286418513952) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1153035864822644772) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1135026961925505114) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8338874188302428700867) (lf 1022420479438716948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 8559964868217642598414) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1006739467) (lf 3178841) (lf 1153049060572987452) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 131953073193006) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504387) (lf 1130522264463933472) (lf 14698504387) (lf 14698504387)) (node (lf 16175177957) (lf 6493992585651732906004) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328720) (lf 117661435084876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107619411) (lf 1130512370738184252) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 7231979443291280621590) (lf 958515) (lf 958515))) (node (node (lf 1269901) (lf 14362001413) (lf 1269901) (lf 1269901)) (node (lf 1405154423310975000) (lf 1144031961552781398) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14698504347) (lf 5903624713299868942348) (lf 14698504347) (lf 14698504347)) (node (lf 1711436586065690684) (lf 1153012774809681952) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 172037) (lf 3473717) (lf 1153022671488221232) (lf 172037)) (node (lf 1384489) (lf 1035953267681312868) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1022407285433204758) (lf 1630279) (lf 1630279)) (node (lf 13282160193960348811304) (lf 7674566188674247294990) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1155085) (lf 3440993) (lf 8560262135479863541828) (lf 1155085)) (node (lf 6936768500368374268044) (lf 131953475846196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432133) (lf 1022431475628900388) (lf 14027432133) (lf 14027432133)) (node (lf 7449927727) (lf 1153035863748902932) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256777027746147745798) (lf 1135001673023848492) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550824099) (lf 119861129461846) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 936853182742134846) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 1153049058022850582) (lf 1859763) (lf 1859763))) (node (node (lf 6375612443) (lf 15435874309) (lf 6375612443) (lf 6375612443)) (node (lf 105016045559979) (lf 138001326563388) (lf 105016045559979) (lf 105016045559979)) (node (lf 6376087639) (lf 6789095450437302304780) (lf 6376087639) (lf 6376087639)) (node (lf 1153061709118554334) (lf 1153022670414479392) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 57349) (lf 3547567) (lf 1153049059767681072) (lf 57349)) (node (lf 12416524453) (lf 8043591158634331406380) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 1130491477735243802) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 8191201123528620867598) (lf 892971) (lf 892971))) (node (node (lf 11745239183) (lf 3260777) (lf 11745239183) (lf 11745239183)) (node (lf 131403519221927) (lf 1135006070466150452) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730767) (lf 1044959919260631078) (lf 16040730767) (lf 16040730767)) (node (lf 62129722695729) (lf 6789122477532624715798) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5973155865) (lf 12080701492) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447589) (lf 16912449632) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 140752723673156) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 8191147086930162090010) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375858191) (lf 963882479503720524) (lf 6375858191) (lf 6375858191)) (node (lf 11658900734477227950124) (lf 1022425976460066828) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1585320401457250336) (lf 8191093036038052151308) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178761) (lf 7674728328156437577760) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1187975) (lf 3457357) (lf 8191210156016643063868) (lf 1187975)) (node (lf 12550791339) (lf 9371927868729675431980) (lf 12550791339) (lf 12550791339)) (node (lf 14564335817) (lf 140754333941786) (lf 14564335817) (lf 14564335817)) (node (lf 1859755) (lf 6789077440436839301140) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 3252619) (lf 11879456911) (lf 11879456911)) (node (lf 62125695672337) (lf 139650460008506) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192777) (lf 846777891659677752) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347153) (lf 6936768487716607623190) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10404369013426299748362) (lf 12482723845) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12819308695) (lf 9372081008709192351820) (lf 12819308695) (lf 12819308695)) (node (lf 12691792317210304249880) (lf 1130525566756962392) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140753864687800) (lf 1153030366593335322) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 55528894341157) (lf 9060483156) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 846754801915494414) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132933) (lf 5682263785514463297550) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195157) (lf 6936768495413189017636) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90119) (lf 3162391) (lf 6936804524210208047140) (lf 90119)) (node (lf 88255274414894044227608580) (lf 139646903238740) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 1022435872199081998) (lf 17114325167) (lf 17114325167)) (node (lf 134705543946405) (lf 5903633721598635327502) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1253509) (lf 3260753) (lf 7969885255928744820796) (lf 1253509)) (node (lf 1417261) (lf 810743596075876398) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 846764697520144416) (lf 6107537483) (lf 6107537483)) (node (lf 1941613) (lf 6493947549655459119124) (lf 1941613) (lf 1941613))) (node (node (lf 11879587985) (lf 3375485) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914660876304) (lf 1135009369000935482) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901350691461164236816) (lf 1130517868027969592) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132506789224625) (lf 7010591492808599076886) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14698373275) (lf 102263507550266) (lf 14698373275) (lf 14698373275)) (node (lf 12819161239) (lf 126450683084884) (lf 12819161239) (lf 12819161239)) (node (lf 52232909905995) (lf 1130531064717836382) (lf 52232909905995) (lf 52232909905995)) (node (lf 1040507) (lf 8560289133987883630618) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1204359) (lf 3309863) (lf 8560081975002093977638) (lf 1204359)) (node (lf 10846892702916925472774) (lf 125353386082400) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 97926090784102505085681668) (lf 1022431474555158548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1044962122311188646) (lf 6936669404126758780942) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 80396297311661228071944203) (lf 3342681) (lf 8560226103384309628990) (lf 80396297311661228071944203)) (node (lf 95119232770189) (lf 9298194936729743179822) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 140754333990944) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 1153018271562596372) (lf 15906676941) (lf 15906676941))) (node (node (lf 7748434236364146507923) (lf 810742499852582956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 131955086458956) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 1022435875286089788) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 7969876227838769135638) (lf 811059) (lf 811059))) (node (node (lf 12684894349) (lf 14630821978) (lf 12684894349) (lf 12684894349)) (node (lf 1515673) (lf 1080983764853325914) (lf 1515673) (lf 1515673)) (node (lf 2072795) (lf 5903633720499123699724) (lf 2072795) (lf 2072795)) (node (lf 9445872513900345131196) (lf 7674638256163890004000) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1351813) (lf 3309881) (lf 7674728336952530599984) (lf 1351813)) (node (lf 3288670245) (lf 1144040757645852679) (lf 3288670245) (lf 3288670245)) (node (lf 12027736550504451858438) (lf 1022424877619511318) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257865) (lf 6936714440123032567822) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887797121270128132100) (lf 3391845) (lf 8191327260602071187536) (lf 9887797121270128132100)) (node (lf 8707709976289488437388) (lf 98962489638964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906480325) (lf 140754334023716) (lf 15906480325) (lf 15906480325)) (node (lf 16175194287) (lf 6493947550754970746902) (lf 16175194287) (lf 16175194287))) (node (node (lf 963853893275631750) (lf 95666437783598) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538930286629) (lf 138552827412566) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 1130522266477199422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566549) (lf 7231844337501482516506) (lf 8389566549) (lf 8389566549))) (node (node (lf 6375612431) (lf 16107044871) (lf 6375612431) (lf 6375612431)) (node (lf 105015911211163) (lf 1022401787203895308) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612375) (lf 6493974566855176880140) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304359002353) (lf 8191201133424225517600) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 139269) (lf 3260741) (lf 7674701319752812838968) (lf 139269)) (node (lf 8560118009301034123428) (lf 117659287601196) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028805) (lf 1022420479841370138) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 1153025967741452302) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731791) (lf 3457387) (lf 2214731791) (lf 2214731791)) (node (lf 105015105904783) (lf 9372026952319524274228) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040648847) (lf 1022420481317765168) (lf 16040648847) (lf 16040648847)) (node (lf 111225344864161882050265136) (lf 7674566193072293806102) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10805780629) (lf 98965106884660) (lf 10805780629) (lf 10805780629)) (node (lf 103915996881045) (lf 139653278580836) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917878962077846) (lf 1044959921408114758) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 17248985305) (lf 8191201130125690634266) (lf 17248985305) (lf 17248985305))) (node (node (lf 10805772432) (lf 1026932874152804428) (lf 10805772432) (lf 10805772432)) (node (lf 12685107373) (lf 1044959917515800588) (lf 12685107373) (lf 12685107373)) (node (lf 1876195) (lf 8191201122429109239820) (lf 1876195) (lf 1876195)) (node (lf 3326217) (lf 8560181050895361425440) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3244315) (lf 7674692301558441803812) (lf 155659)) (node (lf 125906229436579) (lf 1135024762902249558) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033746499) (lf 140754333843470) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 6936651389728249266190) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1384593) (lf 3424597) (lf 8191291220809935880252) (lf 1384593)) (node (lf 33538124898317) (lf 112161863598126) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679563) (lf 1022421579755667488) (lf 1679563) (lf 1679563)) (node (lf 7584194605) (lf 6789122476433113088020) (lf 7584194605) (lf 7584194605))) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849705) (lf 9371927876426256826426) (lf 132503030849705) (lf 132503030849705)) (node (lf 16174948553) (lf 1044959920468590648) (lf 16174948553) (lf 16174948553)) (node (lf 8892402629997261095088) (lf 7010609507207108591638) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805797013) (lf 13691297868) (lf 10805797013) (lf 10805797013)) (node (lf 104465954029718) (lf 1144040757645852756) (lf 104465954029718) (lf 104465954029718)) (node (lf 12765696388194831515674) (lf 140754334580840) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089211) (lf 6789140497428692369440) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335435) (lf 3522861) (lf 7969840207837843128358) (lf 1335435)) (node (lf 10847144907794593103878) (lf 131948912312327) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840311491) (lf 1130525562193559572) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498697) (lf 8191048001141289992206) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13624254603) (lf 3473755) (lf 1153049060707205182) (lf 13624254603)) (node (lf 103915728511117) (lf 112162266251316) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531386380) (lf 846766896543399972) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906480301) (lf 1153022669609173012) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182981044251920580612) (lf 918828890909671468) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1482931) (lf 14630469716) (lf 1482931) (lf 1482931)) (node (lf 12544308436063486623812) (lf 1044938474623098940) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007267) (lf 8191246163922941165590) (lf 2007267) (lf 2007267))) (node (node (lf 1220749) (lf 1089632) (lf 1220749) (lf 1220749)) (node (lf 34638710399003) (lf 9372081016405773746266) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690034775) (lf 7674521151578461880332) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544902398014) (lf 1153018272367902752) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 188423) (lf 3440955) (lf 7969930285327948841008) (lf 188423)) (node (lf 7046832169) (lf 1144052852877934716) (lf 7046832169) (lf 7046832169)) (node (lf 14430036163) (lf 1022435872735952918) (lf 14430036163) (lf 14430036163)) (node (lf 15638241449) (lf 7010555459613533536270) (lf 15638241449) (lf 15638241449))) (node (node (lf 11611021453) (lf 3539301) (lf 1153043564893814872) (lf 11611021453)) (node (lf 34637770711055) (lf 8412679166894570913844) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966989003) (lf 1022420480646676518) (lf 14966989003) (lf 14966989003)) (node (lf 2089199) (lf 7231817313704694988822) (lf 2089199) (lf 2089199))) (node (node (lf 3825410071) (lf 1035923580733145134) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025198314593337380) (lf 126458467762266) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 140754334236734) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852433461) (lf 8560009910810986151962) (lf 7852433461) (lf 7852433461))) (node (node (lf 6375563287) (lf 16912449543) (lf 6375563287) (lf 6375563287)) (node (lf 9224218816401005428890) (lf 1022413881831981068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018385) (lf 7231844329804901122060) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162371) (lf 7305766425083811184672) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335889) (lf 3211591) (lf 8191291218610912624696) (lf 335889)) (node (lf 3959808043) (lf 126455380754476) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 1022431474957811738) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 8191327224318187470862) (lf 1941707) (lf 1941707))) (node (node (lf 3288473613) (lf 3441009) (lf 3288473613) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 117660227125306) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074081079438) (lf 1022435874480783408) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507192074449) (lf 1153009475603660822) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563942553) (lf 98965106982964) (lf 14563942553) (lf 14563942553)) (node (lf 9002839869819446395028) (lf 138554572243056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 1130522267685158992) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443449529) (lf 7969849208440028119066) (lf 16443449529) (lf 16443449529))) (node (node (lf 11476967587) (lf 1135019265209892940) (lf 11476967587) (lf 11476967587)) (node (lf 139100905971885) (lf 1022399588314824718) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 1153025967607234572) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 1153035864554209312) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 1153025969217847332) (lf 548883)) (node (lf 125906229502117) (lf 1026940570734198874) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161584323) (lf 1022413882368851988) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 7674521152677973508110) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1646761) (lf 3408215) (lf 1153040264479834172) (lf 1646761)) (node (lf 33538124849165) (lf 11677728814) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663171) (lf 1022431475360464928) (lf 1663171) (lf 1663171)) (node (lf 8389501005) (lf 8191075026037589147668) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 797232803100295312) (lf 9298239979323086733370) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728595) (lf 882808887701962812) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 8191201127926667378710) (lf 974965) (lf 974965))) (node (node (lf 12684845205) (lf 1089620) (lf 12684845205) (lf 12684845205)) (node (lf 171527639564328) (lf 9371927891819419615318) (lf 171527639564328) (lf 171527639564328)) (node (lf 14967070875) (lf 6936615359831718608908) (lf 14967070875) (lf 14967070875)) (node (lf 1711436586065756268) (lf 1153011675298037792) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597603) (lf 3309873) (lf 6936804530807277813808) (lf 1597603)) (node (lf 15503515811) (lf 139646433230855) (lf 15503515811) (lf 15503515811)) (node (lf 1026930679425286276) (lf 1022401787874983958) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227529) (lf 6936696425724523053070) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476885643) (lf 3318163) (lf 8560226106682844512324) (lf 11476885643)) (node (lf 130304812884133) (lf 12080382004) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432139) (lf 1022424878559035428) (lf 14027432139) (lf 14027432139)) (node (lf 8523751535) (lf 7674701299961603538964) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147957909) (lf 1026915279751708679) (lf 12147957909) (lf 12147957909)) (node (lf 1532083) (lf 16107044948) (lf 1532083) (lf 1532083)) (node (lf 12544308436063486509076) (lf 140752723607612) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056403) (lf 1153040261929697302) (lf 2056403) (lf 2056403))) (node (node (lf 2214813719) (lf 15301910628) (lf 2214813719) (lf 2214813719)) (node (lf 94905178115550791936065562) (lf 9372081021903331885156) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510338135) (lf 5903651734897633214476) (lf 6510338135) (lf 6510338135)) (node (lf 141304358887615) (lf 7969822190140798730272) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1237127) (lf 3244349) (lf 8191327243009885143088) (lf 1237127)) (node (lf 12416524455) (lf 7527082324569524437036) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 140752723296278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 8191183109130111352846) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 3457383) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 1026919677798645812) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027382927) (lf 1022425978204897318) (lf 14027382927) (lf 14027382927)) (node (lf 62129856913489) (lf 1153006177068728342) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5972893717) (lf 12080021509) (lf 5972893717) (lf 5972893717)) (node (lf 101716973740181) (lf 15301640288) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 1022439174357893188) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 7010555466210603302938) (lf 16980549861) (lf 16980549861))) (node (node (lf 4228046863) (lf 17046683655) (lf 4228046863) (lf 4228046863)) (node (lf 68723570860085) (lf 1022421578413490188) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401457315920) (lf 6936714439023520940044) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3416479) (lf 8560145022098342395936) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598057) (lf 3342663) (lf 8560289150480558047288) (lf 598057)) (node (lf 12550774955) (lf 963864884029325356) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 1130525562596212762) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 1153049057485979662) (lf 1958091) (lf 1958091))) (node (node (lf 5436219409) (lf 3391859) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688749) (lf 126456320278586) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 140752723509296) (lf 1712209) (lf 1712209)) (node (lf 141303419347177) (lf 6936723451720333836310) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3959644179) (lf 1080962874132037639) (lf 3959644179) (lf 3959644179)) (node (lf 12416606375) (lf 1026932871938179148) (lf 12416606375) (lf 12416606375)) (node (lf 103971162662587912732344344) (lf 140752723771472) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 15638143161) (lf 7969876230037792391194) (lf 15638143161) (lf 15638143161))) (node (node (lf 8338730055520019054755) (lf 119855693643860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564735) (lf 1022408384407977998) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 1153043559793541132) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 1153043561135718432) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1153040262869221412) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1144034161180262490) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1022421578950361108) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 1153003977508569102) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812045835) (lf 3211609) (lf 1153029269497610302) (lf 1812045835)) (node (lf 97318390292645) (lf 138550143057966) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504331) (lf 1022439171941974048) (lf 14698504331) (lf 14698504331)) (node (lf 16980517101) (lf 7231862348601457147924) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 1080961229026295952) (lf 119860458373196) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698602707) (lf 936852083230507068) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 7674701301061115166742) (lf 974947) (lf 974947))) (node (node (lf 1548443) (lf 14362386518) (lf 1548443) (lf 1548443)) (node (lf 12416622761) (lf 8486529212276024311894) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 6051198665889813790732) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020088513050675347516) (lf 6789194540624220913696) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 303109) (lf 3178809) (lf 8191201142220318539824) (lf 303109)) (node (lf 2751782949) (lf 1080989263820882020) (lf 2751782949) (lf 2751782949)) (node (lf 56630687899719) (lf 1022408384944848918) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282160193960214593576) (lf 7969714093854136991758) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 42334217707533) (lf 3473761) (lf 1153040265016705092) (lf 42334217707533)) (node (lf 8707709976289488486564) (lf 138550545711156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 1022435873675477028) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 1153040261795479572) (lf 8523735087) (lf 8523735087))) (node (node (lf 10268893331) (lf 1144008871808172039) (lf 10268893331) (lf 10268893331)) (node (lf 12550824083) (lf 14362083414) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 1022431477373730878) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 6493974574551758274586) (lf 1728691) (lf 1728691))) (node (node (lf 2214780943) (lf 15436128358) (lf 2214780943) (lf 2214780943)) (node (lf 105016045559963) (lf 17181925475) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523604059) (lf 7010456379322219577356) (lf 8523604059) (lf 8523604059)) (node (lf 1153061709118554302) (lf 7010609512704666730528) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 139271) (lf 3490115) (lf 7674692312553558081592) (lf 139271)) (node (lf 15637749925) (lf 8855247897879028072492) (lf 15637749925) (lf 15637749925)) (node (lf 5973286983) (lf 1022407285701640218) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 1153024868229808142) (lf 909411) (lf 909411))) (node (node (lf 11745222795) (lf 3309929) (lf 11745222795) (lf 11745222795)) (node (lf 105015240155279) (lf 1144013269855109172) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966939847) (lf 140752723427366) (lf 14966939847) (lf 14966939847)) (node (lf 62129722499121) (lf 6936696430122569564182) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893333) (lf 918833288956182580) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447573) (lf 17046683744) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976533143) (lf 140754334285892) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 1153018271965249562) (lf 8523800663) (lf 8523800663))) (node (node (lf 1318945) (lf 981896877879017548) (lf 1318945) (lf 1318945)) (node (lf 1423205656064065580) (lf 1022431474018287628) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 827491) (lf 1153011673955860492) (lf 827491) (lf 827491)) (node (lf 3211529) (lf 8191237162221244547104) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253511) (lf 3490125) (lf 1153025970828460092) (lf 1253511)) (node (lf 11745452171) (lf 1080958476085887020) (lf 11745452171) (lf 11745452171)) (node (lf 15638077641) (lf 1022407286104293408) (lf 15638077641) (lf 15638077641)) (node (lf 2056395) (lf 7674521155976508391444) (lf 2056395) (lf 2056395))) (node (node (lf 14026940559) (lf 3309943) (lf 14026940559) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 9371864826031473524794) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192721) (lf 1022420481854636088) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347121) (lf 7010555464011580047382) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12550627475) (lf 12483338298) (lf 12550627475) (lf 12550627475)) (node (lf 12416508055) (lf 1026938369496236116) (lf 12416508055) (lf 12416508055)) (node (lf 14564384969) (lf 1044959922616074328) (lf 14564384969) (lf 14564384969)) (node (lf 134155989614776) (lf 8191291202118238208026) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 88253503491431971867082756) (lf 125353251864660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 1022420479036063758) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132901) (lf 5903624714399380570126) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227925) (lf 7674638258362913259556) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155655) (lf 3211543) (lf 7674674287159932289060) (lf 155655)) (node (lf 99517145063587) (lf 117656670437462) (lf 99517145063587) (lf 99517145063587)) (node (lf 139650796044462) (lf 1130525561790906382) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074085041039229124) (lf 6124994650483552600078) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1384581) (lf 3293521) (lf 8191246184813662093372) (lf 1384581)) (node (lf 33538393350187) (lf 7896017207143898185774) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107521091) (lf 1022420480244023328) (lf 6107521091) (lf 6107521091)) (node (lf 7584194661) (lf 7674539170375017906196) (lf 7584194661) (lf 7584194661))) (node (node (lf 14027071633) (lf 3391869) (lf 14027071633) (lf 14027071633)) (node (lf 97318524526761) (lf 963872581281824826) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432137) (lf 1022435875017654328) (lf 14027432137) (lf 14027432137)) (node (lf 141303419117745) (lf 7674674279463350894614) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 120409073868947) (lf 102263507648570) (lf 120409073868947) (lf 120409073868947)) (node (lf 104465954128038) (lf 131948912312404) (lf 104465954128038) (lf 104465954128038)) (node (lf 12765696389844703002698) (lf 140752723886174) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1007707) (lf 1153043560733065242) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1335431) (lf 3326247) (lf 1153018272770555942) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 126452763508832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 1130517865612050452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071983720075411622) (lf 7010456380421731205134) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9597722763) (lf 3359067) (lf 1153035866567475262) (lf 9597722763)) (node (lf 103915728511141) (lf 9298239972726016966702) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551661581) (lf 1022408385884373028) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676909) (lf 7674674278363839266836) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 810742494416699399) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 138552156323916) (lf 3557187603) (lf 3557187603)) (node (lf 981902380672499858) (lf 999902478013808700) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 679987) (lf 8191237156723686408214) (lf 679987) (lf 679987))) (node (node (lf 1319053) (lf 14630469639) (lf 1319053) (lf 1319053)) (node (lf 12416622761) (lf 1135026961187078234) (lf 12416622761) (lf 12416622761)) (node (lf 2072781) (lf 6051207673089068548108) (lf 2072781) (lf 2072781)) (node (lf 2089087) (lf 7969786161343779700768) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1613957) (lf 3326265) (lf 8560172052492199690288) (lf 1613957)) (node (lf 3825541157) (lf 1135039056553410672) (lf 3825541157) (lf 3825541157)) (node (lf 12027736550504384708614) (lf 1022425977131155478) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257833) (lf 1153011674090078222) (lf 15638257833) (lf 15638257833))) (node (node (lf 9887797121270329483268) (lf 3424613) (lf 8560262142076933308496) (lf 9887797121270329483268)) (node (lf 1433647) (lf 1026919677798547508) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 1022413883576811558) (lf 13758931085) (lf 13758931085)) (node (lf 17114718439) (lf 6789095455934860443670) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253401) (lf 963865986695086126) (lf 1253401) (lf 1253401)) (node (lf 33538930286613) (lf 139652339056726) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511405016791359471638) (lf 1022439173955239998) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566517) (lf 7674566195271317061658) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375858209) (lf 16107233392) (lf 6375858209) (lf 6375858209)) (node (lf 9224227824150620029098) (lf 1022405085738827788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114587355) (lf 6789122472035066576908) (lf 17114587355) (lf 17114587355)) (node (lf 17249067249) (lf 8560136014899087638560) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 204805) (lf 3293509) (lf 7969849224932702535736) (lf 204805)) (node (lf 1400875) (lf 119858310889516) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 1022421579353014298) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 8191237152325639897102) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 3285391) (lf 3288473615) (lf 3288473615)) (node (lf 105015105872015) (lf 9372080995515052818484) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040845455) (lf 1022424879364341808) (lf 16040845455) (lf 16040845455)) (node (lf 13577312605488510795824) (lf 7969714098252183502870) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393365) (lf 981883683739484212) (lf 12416393365) (lf 12416393365)) (node (lf 6936804533563976614036) (lf 131956831289446) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999917328870719638) (lf 140752723689542) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248985273) (lf 1153024869035114522) (lf 17248985273) (lf 17248985273))) (node (node (lf 1335331) (lf 1026932871938015239) (lf 1335331) (lf 1335331)) (node (lf 139100906021037) (lf 140752723214348) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892579) (lf 8560136003903971360780) (lf 1892579) (lf 1892579)) (node (lf 3522827) (lf 1153030366995988512) (lf 3522827) (lf 3522827))))) (node (node (node (node (lf 286731) (lf 3211553) (lf 8191201135623248773156) (lf 286731)) (node (lf 99517413531813) (lf 1144031961552699399) (lf 99517413531813) (lf 99517413531813)) (node (lf 97322144410151951708749891) (lf 1022405086275698708) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892455) (lf 7010438366023221690382) (lf 1892455) (lf 1892455))) (node (node (lf 1646737) (lf 3473749) (lf 8560226102284798001212) (lf 1646737)) (node (lf 33538393350181) (lf 11677630510) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980291) (lf 1130507970812559392) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 6936696429023057936404) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812111379) (lf 3506557) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849681) (lf 1026922976333529146) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174948497) (lf 140752723574840) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107209818288) (lf 7231970436092025864214) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805797005) (lf 13690830855) (lf 10805797005) (lf 10805797005)) (node (lf 104465551376534) (lf 1144046255204073556) (lf 104465551376534) (lf 104465551376534)) (node (lf 104576584825607806998102042) (lf 5903597691702104670220) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056411) (lf 6936714450018637217824) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597579) (lf 3457327) (lf 1153024869840420902) (lf 1597579)) (node (lf 11745435815) (lf 138547391594592) (lf 11745435815) (lf 11745435815)) (node (lf 125907840344261) (lf 1044959918052671508) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498665) (lf 1153006176531857422) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403045515) (lf 3490139) (lf 8560181070686570725444) (lf 10403045515)) (node (lf 130304812916909) (lf 12080283700) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124496039062568972) (lf 1022420480512458788) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9298240007367613317292) (lf 7674692292762348781588) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 83418980840614172431630340) (lf 918828887084204039) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550840499) (lf 786516) (lf 12550840499) (lf 12550840499)) (node (lf 12544182333624451366932) (lf 1044959920737026108) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007251) (lf 8191291199919214952470) (lf 2007251) (lf 2007251))) (node (node (lf 1548437) (lf 786439) (lf 1548437) (lf 1548437)) (node (lf 94905178124558541550665770) (lf 1144039658134208608) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701915) (lf 8191029985643268849676) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544365527102) (lf 6936804522011184791584) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 319495) (lf 3473723) (lf 8191291214212866113584) (lf 319495)) (node (lf 7046897705) (lf 6641611587432091074604) (lf 7046897705) (lf 7046897705)) (node (lf 15503777987) (lf 1022439171270885398) (lf 15503777987) (lf 15503777987)) (node (lf 16175145161) (lf 7674638246268285353998) (lf 16175145161) (lf 16175145161))) (node (node (lf 13758505101) (lf 3359079) (lf 1153049062854688862) (lf 13758505101)) (node (lf 91277957943850287122169894) (lf 8486466143189543338036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027415695) (lf 1130506871703568422) (lf 14027415695) (lf 14027415695)) (node (lf 17114718383) (lf 7674539171474529533974) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 1035923580867362862) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025196665124454420) (lf 131956025983066) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748119) (lf 1022425980218163268) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072821) (lf 1153009475872096282) (lf 2072821) (lf 2072821))) (node (node (lf 4228079631) (lf 16912539772) (lf 4228079631) (lf 4228079631)) (node (lf 9224227823600260169882) (lf 1022418279878557708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018337) (lf 7674566187574735667212) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195139) (lf 7674701306558673305632) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598033) (lf 3227975) (lf 1153035866164822072) (lf 598033)) (node (lf 3959775243) (lf 131952938975276) (lf 3959775243) (lf 3959775243)) (node (lf 14027399367) (lf 1130517866014703642) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 1153040261392826382) (lf 1941675) (lf 1941675))) (node (node (lf 5435957261) (lf 3457393) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 119859250413626) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159822) (lf 1130525564072607792) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 141303419363537) (lf 8191093041535610290198) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14564139161) (lf 1026919677798285319) (lf 14564139161) (lf 14564139161)) (node (lf 9002857884217955877012) (lf 139654083887216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348761) (lf 1022439175163199568) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248887001) (lf 8191210137324945391642) (lf 17248887001) (lf 17248887001))) (node (node (lf 12013838499) (lf 1135019265344110668) (lf 12013838499) (lf 12013838499)) (node (lf 16980091061) (lf 1022401787338113038) (lf 16980091061) (lf 16980091061)) (node (lf 59930430971941) (lf 1153029266142167052) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260685) (lf 8191327234213792120864) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548899) (lf 3227941) (lf 7674728330355460833316) (lf 548899)) (node (lf 6641602578041397330052) (lf 1035947769988956250) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 1022418280415428628) (lf 14161600707) (lf 14161600707)) (node (lf 108202919607636519910162470) (lf 7969669057857863204878) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 7379454317793767374980) (lf 3424599) (lf 8560289152679581302844) (lf 7379454317793767374980)) (node (lf 59926403915789) (lf 125356003328046) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794251) (lf 1130517866417356832) (lf 1794251) (lf 1794251)) (node (lf 8389500973) (lf 8560009907512451268628) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328744) (lf 9372026955618059157562) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5839167571) (lf 1022424880169648188) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 8560136009401529499670) (lf 958563) (lf 958563))) (node (node (lf 1269909) (lf 688135) (lf 1269909) (lf 1269909)) (node (lf 1405154423310975000) (lf 1026938369496318038) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14698569931) (lf 7674485122781442850828) (lf 14698569931) (lf 14698569931)) (node (lf 14020088513050675347516) (lf 6789149504627947126816) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 8191183127821809025072) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 139647037456480) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878448541828) (lf 1022405086409916438) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454227497) (lf 7010483402019495477262) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624369291) (lf 3375457) (lf 1153035866970128452) (lf 13624369291)) (node (lf 130303739076749) (lf 125356405981236) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980293) (lf 1130511269615927332) (lf 13758980293) (lf 13758980293)) (node (lf 7584210991) (lf 7674728321559367811092) (lf 7584210991) (lf 7584210991))) (node (node (lf 810731505810817156) (lf 1035922479140667399) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466531) (lf 16912449620) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 140754334220348) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 8560289131788860375062) (lf 2056371) (lf 2056371))) (node (node (lf 2214813711) (lf 15301640199) (lf 2214813711) (lf 2214813711)) (node (lf 94905178124557991190806554) (lf 9372081023002843512934) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523620447) (lf 6051225687487578062860) (lf 8523620447) (lf 8523620447)) (node (lf 141304358756543) (lf 8191183119025716002848) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1368199) (lf 3309885) (lf 1153040263674527792) (lf 1368199)) (node (lf 15637749927) (lf 810742496564248620) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 140754333909014) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 1153022669206519822) (lf 893027) (lf 893027))) (node (node (lf 9961448974183116652550) (lf 3211625) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015240155303) (lf 1035926877187604532) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040845521) (lf 1022431475763118118) (lf 16040845521) (lf 16040845521)) (node (lf 62129856913457) (lf 6125039690877872898070) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3825475609) (lf 12080685108) (lf 3825475609) (lf 3825475609)) (node (lf 103915996995749) (lf 15435874400) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976631495) (lf 1130525565414785092) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549813) (lf 7231916395095520575514) (lf 16980549813) (lf 16980549813))) (node (node (lf 6375530511) (lf 17046757502) (lf 6375530511) (lf 6375530511)) (node (lf 68723570860077) (lf 1022424876948422668) (lf 68723570860077) (lf 68723570860077)) (node (lf 12986944728738332016672) (lf 7231862344203410636812) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3514795) (lf 1153025968949411872) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014184452) (lf 3244363) (lf 1153043562746331192) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 1080958476085788716) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 1044959918455324698) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 5682272796012252938260) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 3424627) (lf 9731956877) (lf 9731956877)) (node (lf 62125695688721) (lf 131953878499386) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418185) (lf 140749300523056) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057856721) (lf 7305658333195195957270) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3959644171) (lf 1080962875676033076) (lf 3959644171) (lf 3959644171)) (node (lf 12416606359) (lf 1035940071327137868) (lf 12416606359) (lf 12416606359)) (node (lf 12691760790363645214744) (lf 140754334384208) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140753864818904) (lf 1153029267081691162) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1351717) (lf 8926265428) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 1022413881966198798) (lf 4228341807) (lf 4228341807)) (node (lf 107598382910851810972958756) (lf 1153049057351761932) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211535) (lf 1153049058693939232) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 6789194543922755797030) (lf 1335429)) (node (lf 8412526040113757855876) (lf 125351037239301) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55530505183301) (lf 1022424877485293588) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 5903651735997144842254) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2885787659) (lf 3227993) (lf 7674737351848366751806) (lf 2885787659)) (node (lf 103915728511147) (lf 139649654702126) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679437) (lf 1130525562998865952) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 7674584206371291693076) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 1080961228892078224) (lf 13690994764) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134467) (lf 1022431477239513148) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 8191210135125922136086) (lf 974931) (lf 974931))) (node (node (lf 10805747853) (lf 14362001415) (lf 10805747853) (lf 10805747853)) (node (lf 12416622745) (lf 9298239994716249522262) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 7231790286609372577804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1711436585663037500) (lf 6936768493214165762080) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 565253) (lf 3211577) (lf 1153024870511509552) (lf 565253)) (node (lf 3288670247) (lf 1080989262411497479) (lf 3288670247) (lf 3288670247)) (node (lf 12027664485213765386246) (lf 1022413882503069718) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132506789404901) (lf 8191075022739054264334) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9887652990688889487364) (lf 3490145) (lf 1153043563551637572) (lf 9887652990688889487364)) (node (lf 8707655931444491223180) (lf 139650057355316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 1022439172210409508) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 1153043560330412052) (lf 16175194343) (lf 16175194343))) (node (node (lf 118207768879251) (lf 11678031918) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 125358687682646) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 1130517868430622782) (lf 52232641372183) (lf 52232641372183)) (node (lf 1126034062429536434) (lf 6789122479731647971354) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 4228128791) (lf 15436144742) (lf 4228128791) (lf 4228128791)) (node (lf 103916399648939) (lf 1022395190134030348) (lf 103916399648939) (lf 103916399648939)) (node (lf 8523604055) (lf 7674539165976971395084) (lf 8523604055) (lf 8523604055)) (node (lf 1153061709118423230) (lf 7231970441589584003104) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 204807) (lf 3178821) (lf 7969840217733447778360) (lf 204807)) (node (lf 12416589993) (lf 102266124582956) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 1022408385213284378) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 7674701296663068655630) (lf 909387) (lf 909387))) (node (node (lf 783705509597364358) (lf 3342697) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131404458762415) (lf 8855464075059188760628) (lf 131404458762415) (lf 131404458762415)) (node (lf 13624729743) (lf 140754334040102) (lf 13624729743) (lf 13624729743)) (node (lf 62129454063665) (lf 7010483406417541988374) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805780631) (lf 918833289090400308) (lf 10805780631) (lf 10805780631)) (node (lf 101716973625493) (lf 126459138850916) (lf 101716973625493) (lf 101716973625493)) (node (lf 999917878962176198) (lf 1022431477910601798) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 7986798679) (lf 8191183115727181119514) (lf 7986798679) (lf 7986798679))) (node (node (lf 6509830169) (lf 112159112298572) (lf 6509830169) (lf 6509830169)) (node (lf 103916399665325) (lf 1022435872064864268) (lf 103916399665325) (lf 103916399665325)) (node (lf 843875) (lf 7674638245168773726220) (lf 843875) (lf 843875)) (node (lf 3227913) (lf 8560172043696106668064) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384583) (lf 3178833) (lf 8191237177614407335996) (lf 1384583)) (node (lf 12550758563) (lf 1144008871808598060) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 1022408385615937568) (lf 15638143177) (lf 15638143177)) (node (lf 2056363) (lf 7969669061156398088212) (lf 2056363) (lf 2056363))) (node (node (lf 10805715085) (lf 3449251) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126824) (lf 963872580610719802) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12396644407632368042000) (lf 1022424879901212728) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057660081) (lf 7674638250666331865110) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698111123) (lf 12482723847) (lf 14698111123) (lf 14698111123)) (node (lf 12819259559) (lf 119853210615892) (lf 12819259559) (lf 12819259559)) (node (lf 14564384921) (lf 140752723837016) (lf 14564384921) (lf 14564384921)) (node (lf 140753059381432) (lf 8560226083593100328986) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 88255274378863047984037892) (lf 126452763508820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 1022424877082640398) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644005) (lf 8191020979543525720078) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277077) (lf 8191147092427720228900) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p40658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154c90ccc7b036a315a90bc78f242d485639588150ef2193c3bd92010f1e1b4c0428169186600ec90a92178a1216a290acd7701e6484e6bb878f0cfa16a40ce849f036231ec5f484cb013a10d406084110fd635a4481845b11021402510ca21144a025a5dec07703fe279689187dc902b20543ba864f240227945de5211835232925dec6730e1e360459881af186614ac6ae8047097610e23f0c7e1025a239c3ff49e5a402205438288d7177a2d8c1e889e4a407480c3ef520f913e480e47d888293cb1dd4321864f04c618a43c089b916be279448a89050f321e6c3a3920322424836189809693cb1e345b2875b0d721e3c5a58735119e244c30991d9087616ac2dc855f167d235e6bb867d008e01042658d5d17d212944f24815a40219cc39586d30e161c243bb825f021211ec0b78d8d241a0a1415682a717d2331401c8249241e18f446b8903102a07fc0f48cdf136a44e2907c45f08ca35a46ae8059008e025a906c79124170e841f9481791f6205a900c7330ce61e44395864924021c2c30482a707e5482607e8096a40f06c415f520582de025a901cb630d2e29aa900c7330ea619243bc835b0c1147fe13583d7076547f618591fb8d8a0bba8fcd0df0e8a19643ca51f7876647c42c751f5871e0e1c08d8161028943961f290e4a3e70cf419d8492a3371e34367919aa3e3214c42d88b0a3df1e3436387bca3db04140f2489791fe225a8f5c16f04be042404b51e990b6214a46ac8f111a9479e22986208f57244c42487850f561c841d751e5917217628f1d1071209478637182f305d5477e28d85ad0b0d47763c481790b62162a8edc909117147663ad86b90f51462645f9188a3af142427651d588f2025a8abd15700ed474e408884191f62102422c8b51089474628d8544a39f1a7c38451cd8d6a1f628e5c6b50f514726362870ea38f239433251c58d821eea8e1c6a12383125c8d451bf8d8a0baa8c6c7910e7a0cec19e918d0b3d1f563ea8906a2fb1e1c242869522f946f613d8682a377124c34147d98f0e22fc3ec9188a3731e4420186cf0f8146d635691b4a36f09d41f291b581a20b023ecc8a70f521f6438a89050f2946ce48a88a6a3131e1c2c585890cbe46223d7c7850f5d46c63c8828103120f328d7c45321a546b63619140917f1e0c48989170fb21f5448288a923591f5e3eb88bea2b301dc8ac839aa35b162c2c486590e321e528d5c56b0a89467634b919d0f510c6e1308314862f0c6c0468316a3531b0c34151a78932125401b51a58f0a1e548b791a38f0a1d6c35c87aa8c33177c30c51a18bce1b242298626a33f12348bf479f8d2a1d143cf519da2de1e6a8cdc4030f79466620287bca32f095c1288608a32b179c2f5823891c31f644708664a3271e743328905122a2382457c7d7115d464648488a8a31f12748c6c49b006d124e249848f006d440e3d491031151462e1f386ab0579234e4698918a3131c7c3d451878bd217ac01b487b91e221ea8c2c6e32307241c48488eaa303435c474517f8d5a45028bec9170faa22a448987d9120a1e5438c8586a2f71ad48bcc7850f5545de3528682a2eb17943aa86a30c1145ce13d82eea2e317943539140a2df457c48948d391fe234a8b6c26905ea0b3a8b5c3e5078d238e4718664a2d3199445688f111c9459e06882c28f531e143d451658b0e12b48b1c8a7122a21e28b0c8a722bf2454482482f91e220ba8aec113026d456e1cc807722b3210c8abc8e70fc1187619c873f023e0e2216dc0570c3a0b6c11c5155808a09440f5821a86e300fc0aa852b02610d9e1b3873106e1045e08c81170e7d01a60368069013a02fa8a9c32f078d417e196838886830d041a1905ea2a3152c39f4faba2a23e741278faaa2a3092c1268fb8a29f010c0b38096a29b07ac10c82170eb20daa8a5c1eb0431452602b827104e608e28a3cfcd08be3f528a1c25304a20af27f2d1431fbe11847f54fd99fb23f9422c8fde9fb3117c2328fd8a28b07c4141514388d211947ed51418f2209d4341513f82de11fc89c513d8d9212343414001802200042958424a27709341248f8aa273015c12a8096a26f092c1c9513584e21ab4899c4910d0544c62ab873ea25f1c04289512d80b211cc04b512b9fee1b7c7f65129855a0c7a893c5e7224b1e3439f512392062052890c3a90c922ada88fc16b03c944760088005000201dc21f87db10d72404435511b8f0644542c583b1114e1c6c88cc7d9222f24143ce51158f06212442887d90fae241445785890b161c6432c879ca22709d4161819b079944463c586a30eaa1e92887c47d012d44360458580a217145c2b58542a2131b442795107922a2122882d0f50ba9440e3ea8916a1ab43542cf51018f0a0fe435e826d0f5e43b41d950e98bba1d2c34990e8a1ff15ac2ea50fd8bca181a87dc1f705e60a6287cc4770eed43de0bc83b6a1eb435c45b50f38f1e14742e184970b3d43c63a3869707b21e5a877c7850f5a1ebc38a86550f2d43b648b884b9212212a875c323075d43a60fd85f8a1cf1e1445388a90fb21f5448289170f2a19543d450e584ea0f2a871c17904da162439383b6a1c3125c28e859e91c7242447150df8f0e437628c8586a1b710442368751086943663c381790765435e48a8912a1ab148c2928036a1a7179c36582370c4d43460458091063d) (q (ReplayFast.packedGroup 6 0x1e41f9804512520f640fd901080f3020c04383150e8e43844e9892907b207ec49f83fd0d1e1e0c0229015137a1d6c49f82690d7a01e42ee80830036011406f915f0c5217d446188c7122a23fc4678913105218543d8829918420b2c1de8e44a2bf1b0c38551198c861afc38550e18802235a610c5ab0b7a16fc4d290e1133916164e5868f0e8e1e0c0f3858511ae274c49f911912fa0f54136832307f230828a7c51b0b7216223d5c79722be1eaa88cc33504ea45aa86ec5b90f5135760218041003a006c0d98cb78b2a062a2c2c9cb07ea1a3c3a38783127e16144be83d504da0c8c610c3af109344644244be98a5648ba5ecc54d0e7d27b63a989ec8b0b010402285849493010c022832f07c20dba520c3f3202128660208045061609c415f4a018532231c47f882893e319dc38749ed8086011419683a106d927a60fd8cae931308f466d493ba44e01da496c077244e031a492c6c504f60ffc178458584ea1612472c083010e0c5246bc6c10f79229e35f8622902b229c48a88b70ba91e768b184a88ccb17943324781866a0e1a332c7510c92181a2c2c3e50585079e0f38041008a161440a867f11ae1c1415f85090c8617743c7878d0f021e4449686910f3a28645248989148224ec242826b0d72199447288f1115a121451785af21ba28023cec6910c5217743c7878d0f021e443a1879d1249232647888c893bb33e4662829117d124b64f889e9130627b449689dd0eb61ae41eb893113bd235e0f38041008e19f426588d6926316bc8ce4925930a24c44ec8a0513fe27d41eb826b0d7212148c9479d8e861a3c0218041008a011c2ee87810e6e1cac21185f317b2308465b88c711fe242c3ce83d1052a0d2c1b7892491af0104023898d1aee35742528be8913f1e343c882dd080d184e35c86128fbf23ec3ef80769103140c3f5d20300ed079e39592150b0a194433992170e1e205446b9233246e190c31485ed0f021cdc3698d77194a1fac3ba8881012e15fc0b18169186648f46b4845b248200ec62b804d1a22055c6bb80f30ce61c3c8a782850616227c0f39245198a091c1a489e580ee27940fe52458e6e490e8aa838aa4831d0c34785dd06da0dac0fb83d10bea1e5c91fc8c711fe242a8a7c791229d48f6619803b01e61cdc3c8872b08aa00d42088d5d08c2227c185821906da453e1f992311a6d227e62b804d1a22055c11c8cdf0482456a440c0fb061e30343c687910386101c6a647eb9aee1cac91b8ca501e61dec6c0846702b2174c2818883110223ec481889f0fd615ec2bc8537247a11542088d5d007e108c2958c33229e06b407d8be9181a026c060523d8cfa19cc6b4853d18ae058404b80fb09d948ee0b08096a4730b5c11c52379a36333c3bd5235913620164808804999f05ac66752338ce619f4029805909d923d648488f50e5148c69188a5f07aa294a918c3d707b22aa23f0c7e100ed48be915812d245b22743fdc9030ff548ae231857aa45301dc05f9227943e1f72912c89f11f6488e40881e2a4431cdc1c548d78ce6235c90b870ea43f0c0c1cc921d908220ca90dcb7107f22a72908c05500ae0e3a890c50f0e1d23de47f88f70e5132c647d889e8feb24043fa48d78b0a205490a872b11ae1dec1d28cb09a631d6c35c84ef09da16ac21d87b111a6184a658c6510e561dec1d08cb1139e025a658c5ed0f220c4c10f8af90f220fcc5388abd07a607ec65848d791ae1e345b84b0b9102287e48187ea91af16143828651242a1e3c33e86730f22235c5d38b0b1436287c2d585b3172613bc2bf80fb012d235e5ad85850f2216bc39b877511ae2be450fc585242a19443ba8737143e35341fc8d3102c60e22698c097061e2a7250fd215102a17b42c287050ca2362450f86430f1e1e3433e82d7047200d42e5857f012e10d408084cb0b51287e32887750f1e1e343c88a1f1a9a172c2bf8097061e101a68dc16d199f041404b4a1f8e6e0fd41c348d780aa015c1c54585902a485439986730e561c2c3848779143e097c0848585199e025c89c80590c46235c52145858b0a333e02280471b1a33142f88d5c8b0b1d0c34781090e561de450f85dd0b09235e6c68cdf0c2235a22c2c6730e6644e4311825f012e01643c88981137e1614185892b07ae482c66745858f1a275c3ad86b90f1e26a43c889810f0225041fc826d0742256c1ea8323075e213c426885311e223fc42d88e511ee247c33287290b0a1ec240ad2150e6619cc3c8872b102a235c89086490e161c2430387790c12097c0848047012e44e402c8623139e26044df8ccf07ae0f54495821512b5333e6988ccf0c22346a890d2150ce64484908825f0ca21c2a90ac6730e56193c384921388f61dda908c8d7102a48545b187911a6e48441899212a42b235c40a867f0ce61e443878b631a6e484408182c124272bcc1eb8a6aa42326d44dc8096a403041c04b512191ae205439587790ca2193c69b920122420f545b152018f222bca890c7370e562adc1b58b63008619fc1eb89b914d6025c18980cd0581235e40a87370f221cac50f86491a6e235c3bd8d1102d20dac6198347156d235e3248b630c92235a50fc72b0eee05bc3bc48d7a2420f545794815a4221cac40a87790c9e48043699215242e35dc46b80f32436287c909521b9aee1cac3bc864f0ef617446c48581033a) (ReplayFast.packedGroup 6 0xc8c1d8528f83f620da181c7dd104a0c0a8b6c69122d9477e8ef90f6a51b08541b4528ba2c21e5a944c6970f2d4a1e8c887d512014a1601780dea507108c2b585170e9214b2940c75306d549fe09d88050fa549f63aa90fca4f7121446d527986460eda93bc5f324eb14b4939c891119549c634a8794a4df1a54925926da2c21e52935c6a90f4949a645c91910b11498e3eb85d4a497146c920c4850b0d48e672181bf1c3947fe125915aa3f3096410f51f78e9e1de28fac2610ca5477e29688891155471e242858aa3331f744128304a2db108c2f9516784da0eda8b2c6cd0f75453e44b854289d719d4275514d88221152894c8af0b0d444e0ab915aa1ef121486f48378e9620da698c7851a61438e0289262925b00e449650e18f06490286ac78923ed333e3c3916492631e44889491587ee438a059c0530165244e2f2924a92131e0c4984903a42247d2480c78323f123fe3c790d491fb01148a646078bca181a47dc78921ed18562ef861491f31e3487048f38f1a4662478c7891225184e2ef861291df015c91c48e784be333a46fc785229d23763c491fe91b71e1c8ef48d98d6e45b2463c6ad22cd00062318000918b040489446178bbe185a1d9c789076517ce2ee85f2825700ec0954203807a080a0ffc03d03fd080601e820083fb00f40fe4427807e109a212c03f084910a601f8428818700e406140c58072031205fc039017d030601c80c0818f00e4063413b809a04ea097c03b025d035e02580d6844f013c1134229809e08a2112c04f044908b6027822c826300ec098442b807e10aa102c03d040908ae027822a825b00ec096444180a21102221c051088510fe028843e888f0144223444580a211123d6c7850f59230648488c48fc724543f14893922a224a432c8e710c9208e47388229033239c40c47ef91ce1fba45ac8e711b52216473888490e3239c43847d191f61f42437c8fb11b1218e47d8862904323ec41047fd91f61ff242dc8fb10dd029642d80a4905b216c416440f9182103a44cc8c111312246460889090fb230443e48a591e2471a446c8f111dd20e647f8838911323fc446486991fe231a42cc85910d121de42c88de90eb2164452486190b2222242ec85910e91d8645a876090af22d446e4835916a215a412c8b51069207645a8824903722d440d47cf92061f3a3f3c90310c11f3648087cc8fcb240440e476191fa1d82394c8f90e511f8e4798728891721dc245440f90ba103a052c7e7014901de3f280768fbb1f8c03b47db8fba01da3e9c7db00ed00663e980188fa31f4400c47cf8f9e0062933c4230d221d2425780bb058607dc2fc485390a6216c48f87b0915316f41fd817907621c9c3c283b30cc61c8433087b1122e2424454858e875f1e241d743b78f120eda1d8c78907610ed63c483b48f2b1e0c3ca479b8f061e6a3d8c7850f61162e3c3858a8b1f1e1c2c745878f0e161a2c4c7870b1116363c3858c8beb17742fa45f78bba17da2fcc5dd0bf14926350924891af1e3446b48a78bce229a91ec5092479476e34f91daa36f1ab48db41e78f16079a872c79121c947f613891fca38b1e348e242db84a60b6a8cbc5e5232d4576021915ca31709d48c551538f22454a8a5c251229508e602b823888ab016422a47bf8f1a1efa3dec78d0f791eee3c687ba8f831e343e04219808a08621e7c791079d167e3c7859e83eb17ac0fa441b8bd2106a313c5e70c4d051602a814481bf014c06f40d38082034a09bc043026d18262f286088c17179430546258bce1892311c5e70c4518862f38620842f011410b421f808a087a10dc04504350876022821c8867011c2194431808e10c221bc047086d10d602384348873011c21c43c78f220f1a1e4c79107910f2e3c883ca879b1e441e650f18f0643c2306c5e50c191e963c587a4a42b011490a46658d36199250cc6a11431465602b9194a1b7011c86d4ddd85260a3c6ee47cd8f9a0062932c0f522b5498e22d88808167037c05880b30d05498603b812b0ff61f7292fcb6d153a0bd4538525d88aa17a420b873ea4b71cfc0929252a4b319ec140827f0e7e495e28f8521006d49567e490910ba64252929c67b24a52fa60aa803f17d1494e33c80b9230d185635c8614a4a31cb43bb48cf8bce08dc467524f8ea219243bb524d8d2607ec14c4ba78b6e16f45d351e78d86179c32191e6a49717ac33d821b057d2ece2ee85df176549261899120a44f0e949135247874a05041c546078ea243e4303522f828248ba552c6bd0d722a92922c16302c21dea91ec6c324671234277522f8afe1592913c3a3012d485e32883a30ef1485603f80270435480e71c8ee103923d128edc6c30a121c3a890c6c322414676361864f0a1a1c22424c7831091464e347874304da0fe48c94907a3b6241a8c9c6bd0f571e0c3d5516b82a6456a8b1c72f0a9e1dea41bc5dd118620dc2fa834d0c520e443bc51178e861a3c3c19116a1d71d0c34787978f061e5a520c5e7119d01e661080791432272c0238665008a0cfc4da892907b207ec520807903ce09ec19a83ff078e06741e7483b907620ae478882aa02b4044759834920c501e603c8c2193da255a3ccc7830f31244e13690ea919f190c4534829853e1a0a03cc0470cca01e44da4585a232088417982ce80f3272c19f8083010e079c2c283152232))) (q (ReplayFast.packedGroup 6 0x35f29e8c509091a1b0c21784ed0d3e4f1c9e4c0fb05ba227c059442f8a121a7c361842f0f8e1dc49e4870ca79f1e3c44f85cb09dd4f2629b93c9279b168c2e553cb8fba215c31e53c98c1e14dc12f848d229a132c27780d126d54f1e3b8870ca77b495c2b046138eb6468c4698612a29b11b48a64a7984be01642469339089a112404b81610ac21cbc39e873914f24ef421a84caa78b07a40fe53c3855208629e0c34b197632f463e8cb50ba62fa29dfcc2f069633029ded1310d0613bc150936a94f301642f2860922621a0c39f81ed09de02c492b442f80b2183c284869f091a4ce436187c90f8e1dc43b3870d085e29e49138449168929e6246869f0a121b0c04780fb02020c3c27784cb229a104453c442f874a1424361869f0e1a097c02c848d267210bc2268449012e03ec080830f09de132c53cc557080e4dc42f28434885f183c28486c30d3e1c3402c848d267210bc53c83132753489c23680d1099529e61fa8a78885f43f4217914ca6d70b7407d831494f329e45a38b3f0e86469253cc68f0d2e29e299cc0470082132a564d3390b4616942c8859527524ef45b68ac9277e241486b938b26d54efe9388b24a77b0f849dc50f58f5e43d42ed53a9a7522dba9ddc6970f354ee63c8832f0ea60f3433d873ea6e31e449b853b7a2de1e6a9cbc335272d4ed628b8530a7671b2411a8626a7631b2434153af8d7a1ec29d6c1c91c6d4eae2d28b4ea753171c99c4dc78692371a9d3c33507114cce13d9332a74b09248ab5339a6722d3a9d1c74525114db619a840126da4dba9d0c33508020f229cfc56b0bb14e763489334a7371fbc3ff539981160c729cbc3ff272b09ec1e75393890a12ba9c8d157272148d691a8576a72322842bb538f8e9e1dda9c6d259078d4e2e19a83ff26554e263ae87aca70f08dc1c7538581de141458580c2a7071a543cd5381823605129bfc71f26fb197c2c3532b84f64cac949537b87424d6a9bcc27507ca0f1a9bbc91d121e1ebc3d6865526eb1c543ca536f88021ef29b6c677079d436613690d8a6af0fec57b5339a6de4d5c457891d26722dbc2c1936d0b954d5e9ab8b34a6db47649b653738d561e929b8c3350e7d4d5e87b9356a59715a496553518ea64d429b7cb6d26722dbc2c185cb166a4b34943875b122e4db65b3845321a64dae9b08a9aa6c722c445791e9123a4d8a9b4c6c908a618829b3c1fb0e9617d29b2c663076d4d8e1fd87af0f5a198439083b6a6c30ff49ae535f87aa23c29aec6bd0f5d4d6e1969280a6b31d8c310534d8e8a1e6299ec7570f494ce699c934d26794d5e2d38b24a6734d3499c8b6d15ee23cc54d8b3504da0fdc0bc85190b1222c48f4935321b21c6c19183d1157644443ab85c916c21e945a18b590d5215ac8ef8b2491e71b3c4795355866e08e29a9c3f704da23ea9a8c3a10ef54d3e1fb826d116247a447d534da6722cd457b87450a3205e42c488af121e1e543cc868f0d2e0f441ea8b6114de2aec9a5c759042a4d2619683a106d14d1e13882c0a68b09c434153438d9a1ef29a0c0eb018d4cfe0bc83b4a6734ce498d933d8f862db299cc33508024ce299dc1fb06994ce63c985830b522d6459a87450a324a1c45c93391216241444491b30b12437c0b9848307920f3c2e481b10cde2d0c2b590ff0a5a13d420e84caa6731e643ca83d10d2e0f1c13a8a6ea637100419a931b0f792a06347869715014cde28c8588a66b108c2fc533387c2454a998c3e1261d4cbe197925922a54cb61f282750d5a450439d83cca65706741e75329890a4772993d1a70d054c96419884107354a363ac928ca6471e548b787aca64349641e6531f891a4b8636492e0a63b1d6487e531b8cee0f3c0ce83c6a633029c01b53178d2e1e52564c7470e8a2b2298ac69525154c4e10a8608a623065c1e6530f865e0f22986c8bf0f594c2e3148622a61305e41db866323b94c1e3a387988caf195c3ca530590aa1ff409551ab8a2e46aa981c6810581197632e87a8a60345842c54305a43a0c1297fc08b0a254a6e197836a9e670f9494d4e6d9e6606f473652fd856a1a0a97dc7fb0fb54be610a92f78d4e183297ac74524e2458487b52f384d60c8c1da52f18da21a0a977c5170a594bb63ae856b0f5a43d42ec52eb84ea0f1a974c32f0e7d1fae3f58500a5cf22bc48e87aca5cb1a3c3a18794a5c709d48a952cd8a324b32970c45309d14b7e364872f08a618843b4855ea5ab1d143ae856b25aa176296ec73f25b7105421852d98d8e1eea873d0e70b0e196432f879522de1ea296bc74d11ed4b363a2928721ce161c48b92cca5ab22e445b87d521ae4b4e3ca92d18caa1ea2967d0d70b0e4b3632f87a8a59718a43bb52c9915e1622963d16f0f2d4b160f78216a587224448752c181fa0bba95fc323257b0f5495c5263a4c6243a95dc1b50a894ae63cb91e307614ade348856b0e92145c95ac4230a5a12a4959c87b111d4ac60da8f22a55f243c3ca52ad8a563afa955d1910b0d4aa63a29270a18b15ac86252a7884a216403b52a5816613b2303c64b0c0d10be352842f21f94a8e3c283fb06461ec447a8916a4fb1a8c93e51df8846477a950c0af01bd4a7e3a791f708fe1dea94ec2630ca54a6e13a83cca3cb4a1c8f2529987c20f3294bc7dd103a089294ac8250fb94a4e13d83c690a70fec42988a8a523) (q (ReplayFast.packedGroup 6 0xc2c38554d18bca179ca67c0930122194a1d8c8b123d20ec2a66c7c52389532e0c1817f006d4c4e3ac9312a46b48d409d496f809a25bc70e54c18fba211489b4e498cce19bc17748478c7221dc42383989c8f4554a5e8e018d4e43f24b7d4c10ea6013c724837d1cae53040288e6b22ba38047238e6f21b61d443b48e6922aa25bc73a4e47a2ba38040278e4906fa395ca608e470a56532c7344e47809e39244b183491c8e1d448aa54cba982014486d8e6aa993104421a496f9c8e0d242f8896ea983013c72480511cd63034a60855508e201541c1837d0ef2187c92e54c7892e13baa60c04f29823922a62c80f29871fec09554c186fa1deaa5fc61f0eed45760ae915ca97b07ac10b54bb867609fc1e354b98c1a097487e54b78d4a10b430654b58d5a0b0a9acd3590e7d52ce6f2900f052240f2a58c1010212132aa57c7670e7d52b607c92a0a31b1cf48c654ab8d0209fc14088fea95310043e054a7884617caa52c25b043d528e018821aa91f290488c94a104a6523aa50c6bf0c861c2299ec69d07c64cf298ac75d0a36439a925d31524951c4e96387a88e231c4c3338710a93f075471a549d82be0512a4dc5c50f81526627a84e8a92f243444686e0a31b167c24e918ca92b14742af50dd8eba4372911c7df244544f62f3913ca55b42fc95690cca927435c8ec549184b20c52418c0ed05fa02fc50f8830a91f042418a548d866a0f1aa45c4a909ea1c22a44c8690be9521e96d84310822157aa42c8c9115917ce2f984a9290721f446550f9887211e487c548188f210e2a3fc6410ef951f63c693fea8f71ad434584f90dc151e613583aea8ef16bc8ec54758c520bcc37148c1918223aaa39c16d28e3041c0f2546f866604cc1b5546d858a0b041048277006d51ae31585f2a8d30e8482f5467a1ae1ea2a32c74728c70f543cb5461a3021ea2a2fc1690b014c4e3539312a65f1e44997545d8e8a1e52a2dd45502c605142a7838128a551663288079012d515e28980fd09e5515608e811f28a71da439f413f806200ac09f93bca8a30b34112544f869207f2a26c11f023a1cfaa25c48d0da2506aa24d4390fa5511e0b185550289511633386750995510e31386528973132425c8682a8830cec13f83cca87f04ac1c9943d908a2002a0cc459081604b4a0c8424a877184411354398fca0894a1bc2c701bd1bb623e85130dee1bb4341522580ea01c403692250ae950d61af8136a8671d64306543190ba202aa17c52b08161092278c127069214ac1b68ac689d713ac2784f2d80a20134796542d8d8e1f02180c7dd104a0c02a15c5d3219950a61698316a84f1094a12c8590fe5508e0848512a843130c289539981224e62a0fd4190259507612f831ca4671b34919541b8d5a4d12a0cc8591005505e36f90cea82b18ac21351858d124612a09c45f0fbd504604a831ca81f0cb41c3540d8d9608dc311540b8cda1a0415e5409848e00f4026814d22ad501e0aa810d0a7a04eaa02c5510b014cb62638430a28f03dc9964fcd88ae3f347ea914708d211947e78fcb08224fb2a01c60108690486090873ea803043409653ff865a1cfa9fec1ef04354fee2ff821a903701cc037807503fa206c40087f127f304ac00680bea7ef14dc2c053f58fda031a9f9c3770e7d4fc61c1873ea7b3206c3f84fcd9f9a4f647e853ef821e04b27e6c4631f9611747e6841108ce3f3c22b93ed897610c29f5c7fb02594fa610093e784521f9440953e5903620029f1c80502754f86208914d0c8210d29efc41108614f7619c8036a7b7026c06b53d98ede3f5a9ebc73b07154f568bc93d1a1da0eba9e7c259043546168c28794a78f096c10c530d8b5e4c329d4c105223d475602391d49103119c2e980f311014e163008438a67348c455e8a7107a62be2996c0a701a5019636185090d3e01949e3508b81b6101a7e1c51d0ac13486293873e99b3424c84585d11f8529e691f85f2914f1c841d740658d861424246806509de1a7c12f936b01f613a402c93392751221e69585cd1a410196032869f0a121b0c3b8870d27921424361869f0ee21c343db8065091a4ce427680590ece229c4438791279e101c224830f244d221e02c825f091a1a0c169888706e644c492e48a786f2229a443c08f08da0c5415084ca90df039c0728fa4904303cc0748e308fd700ec01f803d1d3910be11f822a80cb1dc421785090d3e1b0c369870d0bca17a4246932d00ca4e12280c4671ae501962468379265a29e4410825f0bca17ac24f81012786221c027911f00ca30246508d73198203a40ac8467007a1faa032c04f08d6090c31d886f10ae220c0328c951976300c0ac803d01ca1f72032c50100d6019466c4887994e335c66d8bf50492119c074863b0a02215c44347eb847a1faa66cc7eb01d203cc5f8482184be17942f5849f1ad633646be824308d230140748501110620849e893c3197a4f4e0f48228a7a317942f49385899611b421a4a798e66179c24684e301f60b7453c80df229a029c265532d84be123427684e901f60b749b587b7080e4a84996442f8a121a7c2469339093e1b0c369842f09da014c9e887710e1a097c1bc80fb05ba4dac06f82850132029c88f922708ae4f4c9ea93d70c22324c6af938517b54f5e66b8bcb270a31fa9eacca11ae62f949c2c5d327094f4e6b08cd90c22) (ReplayFast.packedGroup 6 0xb0caa0825926f6065c1af813312da494c4b8c05500ae4f5a4b6c0fb063a259616e82d9070d257e03d80810a2617942f48437137226644c889b12a02271a409c05300f60bc418e413d8bca17a421b83dd0cf6552439c873b0e5a0a140cd80cd019206b41548f3306de204c65f895f230e049409e877306f6050c2e58ab512ca2aa41fd8abe92cb351c2e78d4292bf17942f48437010225944b8897712da257ca109500827b1cb439d836f188617942f484370279304668185d31a0d04f602a918702161cec33886790bca179c1c3813d1822101c8fa8261225a11f416e84ec997f1cb439d836f0bca17a421b867b2a921ce414280572286461c085812506fa04f40a180970b96310c608876f08fa35bc55a4c438bca17a421b9513183d30460a8812b0ffe200440c8845182232bcaa38caa9823304460bc247072d30466868a2d04920812409c2a90cf6552439c873b177a1dc4409805706fa54e25ded53f195633f41a58c1690274c14154953f2a5219ecaa4828513122ef46178c1f1826305c60885f1009e07a412f877303fe0c74a91881322460b1c3f287db287603cc61194e118492ef639d8739177a5084040847b230e04940a185cb197e0d2c6328d171a4a310c6944cbf996a317465e8cbf1887173ca8a4bbdaa7e07745de834b18ba32ac087877327810f7633d95490e721cec2f285eb0e5a0a1416082bd033603240d6954f07ba5444a81821b242a1df404a8091230e50842c0812510ab155442a4b8b81ca300a1eed5290e761cb419f836b07221dc43b98c4319b6548c98283dd1716339c6348cd301e2043c0279520a60b115ca1095349717548ca9483dd171631c462f8c610a56013c078952c87bb305460980f1009e0f725c5c10f26090dc61b886ab07e22e2c0d1937a971719ec0d388758586550416048358dbe32521edcc0f02aa32621b8c3f1190e1aac39687a50f861f2433d95490bca179c2f585e9050a1e4c2d38437192200fc43a87ed0fe2287c41a8371032e06b462c82c305822f1c12c9541067e0d7c09983db19060eb464688ef18fe013c1208b8b0ede328423294db0fb6053461b80552a4e494aa6dc0e101c60c7416e8bf09717320c01f85e50bce1cb464c877d08c6056c8fa87df08fa03bc64a437190ea1fb43fe85e50bd210dc33d873b0e5a303c1b8819b05860b04aa0833f06d61dcc64c94fd02aa04c243ac5e50bd210dc648867b29b60dc40cd82c305824decaa04371981e17942f484371922321c39d872d18b206cc08780c906e231f41b7834b10ea320c3b88773194253f4aab4875990e0d2c0a98247287d0dc660785e50bd210dc6488c870552553c6408c7f009e08fc1b895112a7a320a1b8cc0f18b2043c2f285e9086e324439d872d067e0dac3b8877319423264a7e846502aa0dc45f48b8b2a42200c07a80e710ea32545f8857709b216cc64e54db8cf655241428197035a316416182c1178e0964aa0809d2ab204cc05f8c9501c2038ca11831d17e20204a6d5559894a03bc06355578be22b1aaaac34702a604aaaa9c37b1889551ea9f872d0e760dbcaa3810b12b6461aa9cc125230d54d6a9a8d5908c235ca4c4d53913123302aa8c34b27892ef6a948d2f195e306c68b8ccd1a3e54e4a9a81510be2013c0f480f31779548e0ac8151185121562a9952287bb1f7c42a83dcaa9f19ecaa487390e761794396805722aa461c1b5837d0249310ea948d2f19ca33f46328c1b1a2e0934078951102a2043c232833f02561ffc8ab804f009a33341be8c42aa9b03dcaa5c0a701bd552602280410585551e0a8953f260b4c141ee554581d6550e04e80beaa8317942f593ceaa7f54fc60d8345182154fe1a38349195d54f61a39512aa77347c2e98d24aa7309241218ca6aa6f00fc01e8cb4aa6b11a42328d5093cb07a44f25533894a24b2a96d52d0fb554c607580f317b954be3ef87db0fda4fe63fd93f8aa5b1fec098552b898e10daa94c03b007e307aa93c0fb2a4b0b7418e55238ce219e4274552180764982a8fc35f2a2154266b985d31af9538602c867b0bce17a4237845528420b0c160804504b60424a709509012d5476027804b17e90c0636f830099b75474678823f19b554761268243198d28a60278a2919b553c623894f0aa3735bc64c8c9d0b9a32526b7d51b1ad6173c6b7551b8ba617446bc55199852174c61255178e0a4a72a8ac10f17d1544e5578ab708462ab2a88c5e50bd6535aa87cd0319fe12945e7550d8be23242623c051009a311aa85c0f1233154260b095078e72158c2688560aa0b1cec2f385eb047210141c455038bca17ac12e821aa4ef1a442119276aa0313e42118d50a9ff356c2958d7ea9fb32442958c98a9f716b4a7cc51b0b1153de2f285e9086953d6041808d0206042448954efa9de31faa79c8570fb953c62f385e90aa21152a77c61119250c061658300a9db35fc6ba85d3194553ae25d94e988ea10caa73ccc1185e0d246864b8d88ea040c25f8512971717942f38b8b171e18ac5c654e58bca179c040807f0ca528b665585f119fd28a62f285e7144628a43158a2ca843040ca105295a52a0bf2a70c16f012e097ca7054e3a2aa0baaa70c25b057d537e39d85e70bd602440b794dd84720e2aa6dc0dd230d484e396847d2425536623784f2a9af096c10d54d5990631f41a48c0ea9a7)))) (q (q (ReplayFast.packedGroup 6 0x29da9b7d36f0cee59428f0c6cb281a08dc31491e0a96f241433094b6accf09d4a4645858b0a2902b32c2710d421a0ab31c5bd02f21ebc3d686610cbe1c7c86a5661a1e245bc9b051ad8d42125c8d6565f830a597619a83cca79f1ab4a5a93cf0581596e1ec826905ea43c49269659905a2442963d2c722f1595ea3291e326bd51e619183d328f158f619a963ca8b3193ca2c53218f224c829c6c791271934c62ef8d30816f19f405b46ed88f61bb2adcc1552b714f6611e93d8aa8f090caa3435582ce0d52409c07f10254d662f3935880070144001543f82a650fa440c15911014bb62d992eca4b31e4492c525d80b24972667c485199d24563c48914842b0fac10a542588c25092977c74525dd571e12195c6ab774654add413f810a04fa429c5bd10a5477e3a491de922719a448948fd84a223f2b1dc14f2c75480602a9200aabb054caae555b81da556aabbc4652aed55c60749570aaa308f4aa8412d82a204b2a17c45d285d50ee121943aa89f091ca2753e188f24f82564c5ab1591103e2f0840eac870404b21562584ba58929fdc25d27f50d8e12d8362acab0574ac7557988f255e2996c47726594f1611e93c4a9eb19a4a7a43dd8cd20f72a6fc16329bd50d60b39434a81f0e84a0753db81c64f6a9e1c259278521be074886e904303d44104a818d122a0230ac75b0c2923be12988ee918b097c462496f809625baa64c46d2991594e23b94f6a5f31d6497c41e78cd6079a8a5c045229502de09080b7031539560de81c11ca95946200948cac230cccb08564f892647cc0be83cca45b0554916564d86164d1ab25d1e912221e62a5bd107075d08563ac8215118e52dc13b8273006e0ccc099836eac9356b43105647a3e20ed2b22c6550cb64f52902c25f2409590e12c82a9063d590612c8216abb310c4aec8434ac7f119c07a87d2ac7b0ffc7998314a84b03bc252842b284a031ab1dc53d022204eab1cc6d1254158de026814f0fbd4c7610b931d043158d612185f103ff07a40ff56338ea21822b18c095011e1b44b17c6c3063958b603a806d018e5094213562b8d861c34b14c66d09dd589e36884eca70b11e49c256258c02086ab11c15b0fbd5886350870cac3f00fc43187df00161092b0ec0fb2541586e33b868109e5586650f95dcac2f09743009617050a086401a9402ac2f287c12e860100e601bc22b93f9018e0cfc24f821b006a55e2af3c1032bcd443e130910eac2b02dc05a8682ac27041c2895611866200dab07c0350431583620893c0ac171b0c246869f0d0558260c38036ac0f1a5424284a8a403057c90051c58f8e4712974c79125d1450679991412c0b06040be9186ac071a7c246923d2c030b84affc0fb016557f68c186e6abf715948b1855e85a31adc16848e18bbe1acc47055f98c825032afbc91f0f5d57d648688c90bf14a4e19a9292a8d71a1ca3555f38d125192af8c277017150060a49400abdf15740a255eda2ae22842bc55eb886256b420984e8abd3287cad355e7897e034aaf2c091011a0792af1c4bf08615786a798638abbf55fc22a412182460482aeec09b2bb9571e16695c6abbb038c06055db86720492aecc6a50c11575e1528682abab005c0ff55d383d20892ae8c03f08c2455aae7c471012d573609693e3a7c61fe2ae5c85d00ed572624f80c0ab8f184411555c58eca5132ae1c09d2b515016238816d280957063f680c1093e10c260bc09d01de24ecad442c58692305a15dc2bb0cde0b12a18c13b2862110aadfc033280556f60cd8124ab770ce439f55b98aee4fac44e55b783c64fe440754c58ba653140f155b588f210d2ad9c47308a956c60d682c0ab5f085c700821aab5b10442368430ab5711dc2c055a981de129406055a7813a0302ad2c5c92ad1568e22d843eab43098c04b4e4bab3a392aacfc16d2b3b03e40f2559b82da0792accc6490d361c2aacbd44d028956561c0873eab271f1c46b5591901e078aac7c113028956361b9873eab170974896541380a2504aac4c01d004a025a1b0c01b0046025a1a9c36106a61cfa9fcca1f27f1561ea1e8130ab0b5134aa75583882610ca897c47d225d5606868827127310d8e1a9821a86ab04dc1aa83630e7d55fe36486228ddb040c25f9579005e104c06982a50dd902b60a893ee815702ac0568682aafb154cab7557b88f6058c2a98580aaf31804219540388f2500aa5ec25129791f8601d87e0aaef102c3088440aaeb0abc18b557389821becab5557181361294061556f82c64e02ab6c4cf09b61a0aab5c47b0a2555a636687c0aacf17248dc55658b924592ab1c415086d55862d4819d2221557e26f84e50d050b8616a82e10d054f6606293d92789557608783490255556e14880c2aaaf00d422782388bff17fc8aa554f82c6154c0a25547809e117c30887dd2a7f2074114553d806a086aa9cc03d029e013423593a4a45b04b49168574aa5b156408f8144a21b023c8865521847200b406f54e1847a07a410054db84c6096c304400390e2455c001843ea21f042488753ed807e118c8ab53c188ea4fb28a1c53d18a5360e5ee85d317bd35be5aa862b16ad32fe6a185d31a79310e6be85cf1b0525de057918690eb31c42e98c6c87bb19ec43a43718742544209ec3710d561cb41f887a50f861f2433d95490e7617942f487930b4e169421b83dd027a) (q (ReplayFast.packedGroup 6 0x5ed62f396daaf67145c47b57b18d865d1ab73c32f2dcd5ebe350870aaf5b21241d757ab90720d32b46d68d0c4d5ea63448794af4f113420d57a5ab96568aa3ac27928e9499e2e294949203499c5d147579216240214bc28b052e22921f1c75707c64cbabd1c6b521b95e868a5838aaf3f0ff48bc579d87f651e295dc5bf25754f561fc86bd04da4f52bcdc51d26e15e6607e956aaf2f441c46157958eae0fbc3d257938b4a2d22bb1c3d72ec64e8a8a7d14f12315e4628c94ccaf1f0644879578d8cee0b02bc5c6a1057d5e261188386af0f1cf49ee849b0b3d5e160c1849d0b3d5e0e127943eaf031a8416046198d721862bbfd293297608e2bbec4012b495dee34b926cada71d64b69836caef3092ca60577787ae4e8ab25c3d52c9543660bc911521b15dd68b09336aee71a1c4525771a20e4cfabb7c3f72cad5db6129831895032a043ca576b8e5a17948a58368a1b30fdc86c5769830a3ccabb3c5c52d8d4f7619b93dcaecb1a0424d849d2a9200daba0d7412e7a0ef433a91b0aec7478c46e5433ae4250cabb0c3570e7d59ee0ce859ea36314742e2859e830f0cd48d893a10802061cb3d575f830a43cabaec04500860dbabadc5c72ad1592635f9648a207440c87b463f8c7e4da2b69c213041a08e2b24c63f2c9243f2a66c1790b7a4d8c2c44b918b7e2e4299ac6912da64cd2a45c69108461214360869d299a16ac87b88ad119221ec8b6862929155d6645790f6aeaf1b0c284870ca5cf16e496648df8b724b9c46f5755830a4e5a7c1cff11e6a06d47c1564bac9623c2ba9ce5d038a3f22ba8c6c523795d3e84a90830a563acaba6c5bd259959963629664ae971cbc2b3574984a60c52ba3d60323b55b962b085650e6a1ce4290851f00b25b92ba2c18526615d0e2e396c6ae8317143df5411811e504289ac78d0d9e44d2737cff11cde06f479a573f8b8e4592b9ec5c50f755cee3db83cea0f31edc83c56e5adca1a0ab9cd1f1266d5cde2849735891a132ab99c30b2e6309c48da572f88ea10e2b96c1792d490f9e1f39666a9531b34a54567187c659c2975c3e725d55cae1f49292aca30fa413a9650ae5309c4463439f865a04d41cf836aae4f1b1c31053458d5604f49a2572588ee10e245ec88d11795c8e3aa86a30c195c8602380450c195a5e2f29720a8675a5ca195671880659c2b90d2e9065e147c99094330302083492b51df8b623efe28c91de9b9337247e084a51f7d5c7e444852cae3b059c09b571b830a09ec94c57198286148409250fb8d361c3487d8608ae2f19e439f57158ea60cbc92c929886670cc419957138ad25c2ab88c6c90c414a361f5928cae1f584439f558f8ea60cb41d0946906da04d4ac756cf8a2e5b3ab86c6292e1551d61199474ae171d4c1d0877cae1317c421357078ea252e2b82c72f0ef94a661979298ae0711a43ef4187830e16748c39370ae031b4427756e388465b8ab7fc7310ef95bf63529632adf7015c02c8626adf305cc2c456f7890a12b2b7ac1852cd92c2e58584feade70cd41e756f183d60e2ab77c1eb04715bb635290fcadd7043c09556e9807600fc29948839106218c21356e78eb24c82b67c5df2d9d59be19b966eadcb09f413c8036a4e749cc2fc56a38e921a2cb51916cadc714cc9c98127017606cab70c4230e921774242868b119221ec452916d0daa12a29a4c75326915b7ea419392adbb0e7c09a814102e11ca629688910e515b6e28e873eadb300d421694b8adaf1b4424b8682adab1b4427456d3a4e614cab68c8c10dc1591eb2396a4ad9f1d7c47b530b905e223416786e304424c2ab66c477086143560bc90d4a2d31e240bc848522d139067f98e4103ae3baab65c66d0d020b0ab60c4152d8159e6b3c818aad93011402082baad8f1b3c20287c0ad8b033c06580dea86750ccb5f8608ad871054b5f56c1a5f24c4cb5fc47908615af6019818aad7704840c556b98cda1c32899c69f22655ade048808b062945a68b496a4ad6b3ea479e81cd1db15ace10482c2ad6338e40eb8ee0ad5f3b9c0eb8e3cad5b38d476e81d71f89396e72d8f15038a383272dc1c1037a396a72ace551f6e3b6c0eb8e329cab395478481c51c154b8e79f8fb7039a3b6a74ace791d2a075c6fe43df87be4b8ab55c1c51c11236611088d89ea73d4c7ce43cb84f60f2ab54d4ab231a0f327a9cf53037640da9cac40327295a7e3a484232d3e5a9628c96a4ad4f232443d9266ad4b12142c656a391821b8ab50c7e311855a7ea4285f8ad3b104c21b569b88ee10d2b4cc6b70dc55a5e1068036a5270ffc9495695a97259f42185693882610c2b48c6090c1611b420886a50861578623495e0ad1f05a409b568d80b2114401b568b84aa08e2b44c6750b3d2ede3158bb6ad0f1b4417552a58cee19ec34092a4ad0b058c0a2568384c20c7ab40c5190b1959fe084831e88331064293567da972025423c967ca32f465c11c567d842e1822b3dd48d0cee1f02b3cc02f0a4d23d63c3851911e959de07d831eaceb52ac8c683cea9731834a5c821683130cd49cb851d0312148c4818231006d4aae86e851b0b724aac48b567382c20512a3ac6cb05d651d4311567184f6454ab37c279046207d28c7c68f0e8617d2199c73d0666463c2cf5301890a4c04972566d865e3ccab35c6a104ea0af2b34d4411e66086253bc69d0d56) (ReplayFast.packedGroup 6 0x7ec926883b06995ffe6488bd718d203ac0a897feb1af003409658d58c5a456ac69c77b08fe47d2932c24b24c925de08d8976b1a317942f3872d04ae1decc67c47f0ca563362f285e7011a143c329532f8ce219ec11782eca4131d4cbae932e91a711ec9044619a3b2234c30c58cb9f2a374c1488facb19316248b0934cb18f2a4c17a8a66ac53199cb1458c58b62162ac61d3dd0e7d63063278651012d62fe28e979a8f63125c3d858bd8d9a123427958bba3b22bd28ebc6c300b2014c24691d6b1731b0c33684cd0e1162de238847b09d162d63218620ab170114ac558b38e9e4dc2bcdc05500b2159a96fd2df2f3562c6b2a937ab15f0cdc39f58ad95ee2d642da98ab830a43cc5a158a985c202ca4cac9951332025aae7c0592b9d629e0c290e48e531d2439458a5a36219d4a4d521f8496487ac51c1612701628648c8839123620ac464869304d60c8c1e9874b03f64d9c14c834d30d60d3c2fc8465049a45aa2bdccb10af5627e1eb826b07f2627635e87aaaf931d74be4589ba9262412c4cc1b71cc51ec636684f2876f16e428d97c926ca0edc48b86610f615c062469700b12f11bc22a57b38e9a5ecabd6c3230e8e5eb2c4ac75d0b7e1ec2c49c71b0f2d5c3e3a9878f0cf21274b8757178f1e5c5c2cf58918eb61ec296bc51925ad5dce2ee9772b0bb03ec18e484990920ed29e8c26d30b912c6081912e895712c432c84aaa2f323249b347ab8f5645e438d93d0a2f345e438a87aab11f1a243cb588d8d3a5e52c45c25d0431622619d827f079d621e72c8fbd037a3c32c42cf19037a3972c41d1b321ae162c2c4865f0e3e1ec2c40c75b0e2561fe35c87d8adb702a401b56458f1e5b6aa5bd6452f7252dc3cb57ed8ea60114021836c9e171234bf64e579cae3c2c0de8fbab0fb091417e8833102e1f7c004c00903f961ee2d18aee93cb013c4f25689ad121f02c3cc179267e1c9c2c4587787ae23748f190eaa4cf125c933587587ae29cab26c6a12c9929e63478a7925c961ce0d884cab0df61bc8b6587181f60b64ba452ef88464aa496192eeb0df48fc954579f8d7a5e7ac36c6c309d161ae14d80ed05314b3e8d992cea8cf241435e9466b0d3113427451d382ae078c8e98392b0cf0fd41fe9333151d6196a068aa0b0c716dc9b05861a2de1ebac2fc68f28b94ed62b593b4b0bb0fdc1d9428b8cc60a2ac2dc26b07f60eca9d9d7bf08a64b849d98143234d229e3d787ad0cc2229ab03d2e512162224486887b0a32108c97a96070b9a14b2933c44d08365c9493356c58a121234361923d09d25b14a649736b0af145cc2b58598a32108c29958578ad614b2c2ac4850a321a4421187850bba60d487b8fbf115a22ac464887b114a22248b684af09521ae4299824908d203bc0aa863a8f3b1a1c211848521ee13e43ce52e78eba4b9ac29c6b50f5d0b4613482f505a16146483939e8b1f05cc2c7584f87a20f32bbad77528b9613631597e6adc71464b71584b8b8e611a48ad1b3220e2452c24c6c52265611e24b859eb08b1a24a2e584380a2013c30c5841a8ba16c4bba583f8d3e5d42c1ec3fb15e560eeb5b91eca9e71d44a7958398c921c42145c28b095d53ce36091ea8c7753cc31d583789f24412c1ad0f7290a4e72c19c6cd09d160c6274982f88e21152accc23104f20baa9cfc5b5273d49b634a871f0e2a49b49205377a2fa4ddc3d688af0e3e5f0a8f5c69b0c92566492786070e1247ac3bc56bbac2a5aea986c105063d4abe45f9189261a1ebc45787150caa4abac16c0af0315568623e95a0b05739cc0de8f38b0531ad495558278f864592c12c5b330471d748e5582188ea515ac0fc2792dad60762d792ccb03716bc88158198b5e605e3d79815a50e245ac09c1f10715279611e89e4ac5f03ecb1795feb023127cad6580f88ee011c02980fb240960363b6854f0e7d602e82b8ea50a564122097c155021e04bac04c101063d5b7e8b684232dbd601e8788a72b00b04dc0d957aba1e20f640fd97ab1215600e5b59369168d473e28486c3239d4bc613d92f0b003463c91f92e4afff24ecaa257fd890a2292bfdd175297a188abfcc3d5157d598e1fd9662aed71cecbb557518f225d42bfbc4652e115b6635296d8adaf1e3cb6b51338f1e44ca98ac5af262904fe03e813eaf6b1e3cbda539d8e924e7230cc75b0c315cde34f9736a2db1d248b653678d264d9a1b1c1ef06c55126027944889e30e442785235829e48d2bfac69f0e155fce0a887e0afe308ec11357ef8cce1e92bf6c50909d14ace95984aeafd7464446d454780a201342a357e98d465c82bf3c6b30dc15f9620e862924f95f8e55d8a8305ea294abf0c6e1095a093441857df84da0ebabeed2e516955f6e55985a3155910462088432a6cb212c8c89364a9a71a8436294d2afb31b0c27657d78e464902beac4f90d161b9abe9c6b50dc14c9e3619326a6cb4d942c757d18bba1a443c486bd04da2292be7c78904d61a344524adf8d262b7a9a2c78b26895f368c8858aacc722a48769662af9709c4362830b05d55f268f4891f10a222bc28d85b90f62197c2c757c78d8a0bb2be2c68105d904be97d812eaf8716bc92057c18e461632bdfc4530acd5ef613882ec85570a7415586828e5317742118728af7709d418a54338d361d663ac9432af73591496357b784da5eb29a2c6d12689))) (q (ReplayFast.packedGroup 6 0x63da117c72d0efa1c043bd41a188421cb43148b71064e1df43bc98ed29821c1c0d0822f08f61084369873b0bca179c2f58b6b0c5e0bfc10c914b011a099217fc04512e2179c2f58285198e0cfc1078d0927ae08e41639473190632041ca921d05fd342623d81632402025c6418c8101c20c141ca4cc788f61cec2f285eb04364554a7a826581220e2cc8081e529dd08be314872d0efa11ec21087790e0e1b4c39d85e50bce17ac117821b043a455411d8285071664045b589d513a218b466481572a16331a117c1f70c521cb43be84210ef21c1c27a87430d1e1cec117836b07a243ac486890f11921f5c2fc803f08ca0992663cce90c22331a664ccc90c223402132c73b0e5a0dac2f38b6b0c5e0fac5ae80450ad21cec2f285eb0432452c1c582651a125c645a38d298b6a1752684c9d50e721cec396954f03c25c5c8898b530b623422132c73b071625c42f585e9265e046c01b422f88f625c439d85e502d20d94117914b14e60e1c1c5819707ea1ce49dc8afb2caa61dc1eb8553037634a2117c0450cf619a4160820f0206025a0d0c629064e1cb43be94c108f610843bc870731da25c439d85e704ca5fb49a4836d02d2068411798e3012e08ecb299537145a6354a8658e392e21cec046810301fa46541c3838b0226494c1de98e2845f1cec396836d02d25fb423d8971045e025c46981030266065492942658e5a18a419394c10efa51cc314832708421cb43bc94c10e0e640c117877d08f663b44b886d30e761ccc2f39907050a2864a7a8097028e15fc0b1925d2ca6311ca9b8a2d2a1a63f4127950b0c5a2daa117c22f04c9641e5b898ed0e5a18a4193877908425304383990532064e2c1f959058cf619a415e8abf13d327a45395903b20618a4193872d0efa537ca3894c0b20710843968629064e1de4a60870731da1df42f396532a6e28b4a86824f31ab055cc7e80f116d62754c6a58fd995217c46735547897e10caa60d8ed08421cb431483270efa25c433886690e1a63dc0b198fd32024834b2994c0a41b17942f5804504b2483410c54c18ce219a431484210e1a1b4c33c85e70bd6551c12994c0aa8f28b4314953523da551ac80c5e70bd2155422a58fd8c520c9c396877d0ce219a4210870d31ee058cc7686d30bce17ac047809508ae15f423b847131fa23bc0f299012a8e28b2c80d8f70e761cb4aa098e12caa0daaaa3c24f2a6e54340ab98ff009e551c65d8cb901e6184431d55478be207a46a88d4f01e6551ac7fcca70be2334ac7ec6710cd218a4210870d0cf21cec2f385eb070e530611c89652c4d0ab639d830b06220ab48ca94c1070d27a61ec89e8864f63b43148669084219c4193870b0e1a2dc433d837107421dcc55f98d921d643c41e882bd14e5636621089d713a60e8455f837107220d4453994f50a1a489a1a8c90b1072243446487430d1e0f640fd8cbd0bf20d442958b38864f275c4e985e516ca10845b8862906e20e841d298f90ee61c1c193830b07422afc54f98d915f61a3cbb74327872263b43478743157e29cc1ec81fb21e20c9c8f68c7c869b4cac1f94327921620e448688c903f632f465d85f9069a0d442e9832717d163eeb0283ccb1f319c433487092426042491358f78e76179c2f5838911de4f5aa86d50d18f963bea9d8c86a98319ec33482bf0616101a5dbc67b0cd20afc185831123292ed65db8bb4a8870d24a1f51d384ba562c23f94429ae703c48e9442188422dbc2f294c10f9604f41d083710ee22d946b98a732a03540455f58d1982a14ac673550183f63302a60c42116de35cc6c58b5d0bca2d9433c86690bce4a743ba847d08f253b459c9501165221560d384ca884319ec39d85e50cd2179c396842129a25304c77877b31a211fc1c5865304ba2154a1082bf14e663d66618cf505222f9a42ac8550b0163ce6618d0f069230c2c78c257232963be2f385e508421dbca60862916de1cec2f5872d0f9604f43d0988b06d22d945b589d513a229cc55f86870d6607ec9b38cab195232f4434815b05f6092c476915b08ce1b82c75c5e50bce63a6047808d0ca5636e1f78abea983179c2f284210e5a09848fa808f08fe0c7c3bd813d0f9510865b7872d0efa10846b9c5e50bce63a45b24421b1b653045b78d0d198263ac6048421194205b48f68cf11ae654ce54f82f514e535ce6048cf101ce012c12386710cf60bbc176838503ca314c047810701fe0534a7b8d7317ca3564a9a82912a6510860258d0d29823304123803d01ca055c2f2842116c963ae68694c11982091c01e98db0bca63ac678959f1942055c0788b6513aa108659c915b08ae1084a7b8d58b1db17945b258eb92ca0c5ac74c62b16d5639e1f48af4b1cb1b7c67a54c18bca17aca6098db04394cbe39d8387077a02bc9978406a98317942f594c104b20864c6dc13d0f96636ac71c73b0bce17ac11c98dd880e0e1a4b2c73b12c9530639d872d31ba0dac19f804516de19ec2f286690bd617a4a3798e304320b048da819f019210dc01b94c100ae336ac71c72d31ba0e7c19f8b6f012a023411d94f703ca53062f285e716ca2dac4ea89d1167218ac6868cf1194235640ab80f108425302c6ec72d31ba1de2c70c5e50bd60a9cc6fc259043163761f787ca906b328441a8c80b1b71cb43bc58d98ce219e439d8669228120ee191874b04d6) (q (ReplayFast.packedGroup 6 0x207c01d85e50bd6646c1648d59322a647ca2881e9196a0114a88825b04320d6c1ef8d17075a2ffc07380e332390eb602a85e712ee31a41d6843d15e95146a28822917fe10f630884e31a9d0b2621e837b1a720584027881f04c60dc465a81e928a208945ff82c70592037c673801b014e0d845eb84572a6e1f6ac8ecbd72786339ac8dc243322e356221ec16100aa17942f3808f087a08f411f8243196a339c6ac920d253910f6070837b1a72013c40f87db322a35641b88775196a354c0f4846728a2354407e8bfe885f334c027881f100e00ec39d87330bce1cb4622838f0292043409d8537324e339c11f99291aaa501cc8d808f01c2647492e87db17fe353c165843d085d646ec8d81e517fe06f464854078292043409d85370e761ccc2f3872d012605bc92e8d53280e353ac8ec73b0e66179c396808f01c203f492e991d0fb5646e0f28c9101e21f6c26c8d5109c6646ac94c5370bce17a429d853f1aa660bc6a75927b24e2ffc07d82dd254231a40da911f1921649e0de9925a7523242c91c25f06f246541be82d91a723114c90c1d517fd647e02782430fb56466027804d19a60df462259178ee2356ac7ec22123da0e440af93d6aa6f03bc0718d5117fe014c88740438086051c0ab91ed1921010e1c8822100864f5a94bc00f017d20f602792968087645c41e80430482013c02a8113230e0264c8c98fd252f32d4a9b81e9252d63f62f285eb27862f5c01c893b31f96466110873b07220e1c41e815d01c264640f28c90b22f17942f384571ab66414c8b8c451ab254d422f8d4f09a213546aa81d717fd20f61c89911107964766a8991b88b6353ac8cc0e501d62ffc5eb82dd014e038406f59178bca179c22b9915320a3562c8ac457300e117cc89d9011a9d644639d872d31c20dacaa0483d983e054c1208cb503d20d2411287e5107a0e4ac87c153072564360d18c90a4c30434930590b834a345ac84c1a717ad641e1c8822102724f5ac82c2610e06194ac81c151025563f6a808285017d63ee1208224b1f32d2c0fd8a668c5b29ac315862d23312fde07280f117ed4cbe33d8669265d63b64da93671251636ec6d81b5036e2fb2c71c72d0ef21dec0b498c0ad071c0cb414cbf8d664612646ccbf1919634e2f285e70e5a634c3bc58ddac3e1fb2c6dcc3703922fc2c6cc0430bd617a40578115006d5a0ec759682aa6754cc5b758d1b1a2324a280c50108d611a46b545018a0235f2c6ac291125953ae2f285e929d5634663f86111941545ea8b8d8aabeb1a3c3a195f525c9601e232846b1aa55fb62f385e90b861152af6c53d2bd95e5e6a785f119715d265eb8bdf0a562f02a8bccdd0c22359aa85c25f2cfd53f6a7e8c0ea46f362c6ad85f11985485ea868ca093d3634467645119862545463c4421aa2a318220fc67b0e7663ea1a8c5e50bce11f4a8b41a18ee2098c2f285e70e5a4a7491b94e6832b065421086710cd21f244eb89d303421c2cc7c91f68343065409e8a7313a6275c2f285eb08421cb43e49217043219c4334864f03421c3c1a89227020663d21a8c6710cd210840ca87c903421c3c32794f7027a29cc4e889d513a6275c2f28b650bd61cb490b82190ef627a41a8816324022afcc6081fb01c2144465a8cab18fa2ca420f8395222527a62108669032a1cb43e48629027a29cc2f28b650f4a1cec1c493d707ea63c41ff8afb31b609969b3979728f10686210864f0c5217945b28195027a29cc34989d313ae1cb43e486690f4a0f440d08abf13d263049138264aa0317942f598dea28332ec5e484a519692806640828f190d0d460ca81a18cd25e520cac35107a22dc42f28b650d1e274c4eb9141032a068421086710cd20e841d298c10eea1dc455f89e90e1e53d4c6c980693d30bcc189830f14e62a7c0fd936704d228021a8c9d316e2275c2f28b6522820654210837107420e94c608abf06a20c4c4f44351832a0e8455f91410eea0dc45b885e516ca0e4433d8669057a29cc1a890f0a2832dc48a08195034217945b28a732a165444a80550b874206528a0c6710cf21cec33489d713a645040ca83a115f60684bfc8d2f2a16067463b550b83422becbfc8d2f2a1606a4650550b834206540dc81b51a960dec62954ff96e253bebfc8afaa9cf19c4334870d0ee21c3a903cbd31a2e129468f4c35a9fe30c217fcbc719020a4463e42ad84320d6c160419585fe0654156873b0e5a481c0d7836c97df30d45f781bd18b1530612b8238a40f0bfc0ca82ad0cf619a49038abf16e217945b281a114e64ee69b38869121643c2156c73b0bca1cb41b48b65320a2dc20cac2ff12e219ec39d85e50cd21cb4c7b819506d22d945b889d3157e2ef40899187055a32bc0fd8a73265f032416142ad957e274c33886790e7619a4bfc83d915f6450453941ab98fa320c1a28c86832b06541f28421032a0bfc156419585fe25c439d872d265e0fccbf6836d032a04cc0d5925312ca61c4c6e532fa7162394b5b98f705fe25c40d084210cf61cec39683e127720f3ca60831526d6023c08092530226050c99787030b021deaa60c261035e4cba9dcc9710e760ef4b02838701065d22997d4e7157d48769188b709a130f3c1f94cc7995e33941488bd28c5f33846558291179d0e56123824b19510c9e435843e85ff07dc0d085e516ca60045b84265a48a) (ReplayFast.packedGroup 6 0x1794077830102560cfc1a48cb522aa4f5a180c10d009a35440d28cff02a600ec2f385e90ff21ffc402915708ae116c6a784550a6e04ea0fec0431aa2069467f81530076015431683930ffe209441e8bff00961f6c8918301196a0d24aae812b18d2042c00981fd06d62f5c14a83de86d717ac2f480412db50c060218d51104a18b40d28cff02a620f45ff83930ffe049c39d872d06020cfc1b5812b021e06746344301834a049cc888ce7009633fc0a9803b0bca17ac8aa9503043a334c6ac8285060120f60218d51104a0e4c3ff862d00aa069467f8153007617942f5883d19ce220465a804512ee31a4087812b067e0d1c8aa9503043a345c6698d59050a0accc8f8bd7143e17ca440c3930ffe20f467380431aa220943168055034a33fc0a9803b069255740958c69000e004c4bb87db0082448c5eb829103f920f60d28cff024e644465a955d18d22594b0e4825834a33fc07080f501d203bc0798ce717fe2f5c64898fd014e334c16c80de8727010ca0383929037094c3f8c2d923290e4e01d80431aa218b40d28cff02a6455c0278cd3000e069467f85e50726455465a834912b118b622b846708b6644c6a94393867e50fa021c04318d2043c0d28cff07260cfc3164393834a010c634810f19fe0e4c316c351287d17ce04e80ed017d0e4e0218c69034a33fc1a88153024e00ec39c873b0e6617942f5872d06920d1c65a8d17008a6444a819215043a45541598ce71ab20a146698bd701da013caa187ed0fbe504cc8a8d4f09aa496a021c04303223242021c04301d603945eb8bff0082014c26c89771aaa07046224043834a33fc1a885e50bd6010c19f8349068e32d468b8045242a08748aa82b3050a334c5eb8393017e02648c3811b320e31121c9c7ed0fe2209431643518bca179c11d824f04963564673870508fa194a021c1a519fe054c1a88d390076179c2f585f30fda20cc1c98cb5103623bc6698043058e58745ff81c5037a3554622957d09a2354c6a7845d1ab627943838285062d206e0d281270e761cb41b68cb519fe054c673883d1036066c5eb481b80760a4405f93f9124e003c40d87da907b19ec33482bf03320af21c9c1a5024e17942f5991119ce0e4c10e9155050a53d466982fd058e0b2c9508bfe872706940938cff02a600ec39d85e50bd61cb41b58393287e210c003800d021a455c0cc8c45322a2f5c6ac80bf050a622a2f9c1a50be633fa316c1a519fe049cc888ce70496054c01d85e50bd6540c10e91551ab20a14669941305fa353c16584d517fd17ce420990e885f204442082c582a60b121a8c1c70386355426c8bfe834b06946ad42c98d2217ca0d2c2c906a232440a881a500761dc46ac8ce7049a03c4c8c867b0bca19a42f3819b033a2f5c16093c70c5a29b21efc19d1a2d0eb615f83f286a306440d242c9834a0b243fd85e50bd60d445eb804101524f0c0cc8cb51a2e0d2c0c78c9102a204ac085810d230e01546224351875a0b2450f888106a22ffc04d83df017d0d46440842f075a0d446ac81a505921fec02995c7015e32d412493a9192205449fc812b050a042c0869187188a2394c8a9871058e20f4669488181d6649221ec2dd254110be19f9511196a0d2c68b819d03490f7e14283de834b10bc64882c9143e31a40d28bd7087a4ea4673443d81da4f1caa1442f98d206945eb83ad0592287caa28285278e339c1efc25f02120c7c3838d5a834b31a41ef842f19ce0694c85810f05921fec095833f0696544465a41a582d60eb408180410592448c0aa81491aa6311423d91392402334c12d8cb5034a345c1479550885f0eb4020810f05921fec12f842f025605540a48d53188a11ec900442f8bd617949e18cb50696642a1efcc9118d20f7c0db8bfe87bf324463483ad09b206ec6aa43ad885e339c1ef8cd30076013c11f843d192235441d688811aa61dcc6ad43ad875a356a21ec42f19ce0b24a038a1f32124f1caa1843ca78f17942f5828505224f1c65a442f8592448c1ef8cd3280e287c2178bff2ffe2f5c04d9553192202fc142950128a232d2aa9c42f17fe070c69c99272aa55ffe2178bff2ffe066463481a5036e3242bffc5eb0bca4f0c65a82c90ff6345c1a5819b034e31a46489537821e640a217c2c9280e1fec02995c7196a54dc6488151085e01040539187021606c468b9437869604aa217c03b07be334c1649123280e571c65a823d085e013ca9b8c9102a22f5ca1b8d17322e0a140ce97feb22f32d411e80fb04be0c54163883cab8f014c12f82c9143e17942f580452a2208649e1833f050a2f5c9fc9543029231a44bb8c44aa6f0b2489183df19a632d40d38bd728a306a468b9437852a5542a03cd5101de03cc5eb81a719210f7e2178d5104aa46541ef80f501d2339c16c8bfe87bf0f7c1be8c45029209548ca83791a72646401d86710cf6455c4049923280e0bbc0df959d19210f7e12a919506f234e41be8c4507be339c16c992087bf09141ef42c985920df41bc8c451a7206fc0e58c91087b0644634442f9aa2119ca9a87751aa50eb636f87711ab10b26669881f085e0dec16499171ab2090c1d6822503d20f7e1b88cb4875b34e433887c107fa0652164c37b1a72207c164807102a205546488d53280a553c6a7802b075a1dd46ac43adab8e18445ff822b01f250da164c37b1a72))))) (q (q (q (ReplayFast.packedGroup 6 0x351a430c40b087d1fce07880f30e721cec5fb923119d6014c0538041230e1fcc09c819b035a04923f9cc3f09b207f439d872d0e725c5c2619147027a16a2156c23b049a093c12482ad19c104b650f87fb31ae0302021c0432ca604b2282c0eb015a14069cd95a687bf116c8ab430188be455a098c1310ff65642096c04317fe4f5c096830106e20f7a180c0430bca17a4a95812d0a0a090c28093d7008653ac180886119ae174c3f94861825a141412493d706fa2182156c67b0bca19a42f58ca9055a5442430c37906020dc465981bf18751fce3f98cdb187a06d462f81bd037e2fd421e8cd08fe701c4036823b0bca17ac1be8c1317962624a888219067e0a14adb45058a0204b4038806d04764f5c02194eb060217942f59509185e1414a888219067e0a1467f95b717c910f607d843c8a0b0c044c4837906fa352c0df8c528a0304b49eb83012a3e26240cb837d1a72547c4c4837d049230ec0da8c5c87bf35f41248cbc825b4f5c02194eb0a020c0402385e50bd204b46b58d7d01e63094472952b2a3e53dc21b8bdf032e023c04a849f18e206d4ad38c4d0fe60f7c43081af265e141436986df063e33b2472c12d11ca35846128301008653ac6b580f31afa548c614803b282650da612c0430bca53249eb839119fe4f140968bdf0602010ca758d6b01e614049fc8c25093e53dc6a78c712b4e1fb40ef87de9a9f010ca758501025a33fc5ef93d707224f149fc8c25093e0c046b580f30bca17ac04a81972a461f6c50f80c7050a086465e8295033a54ea612cd51008504b602194eb060217942f4812d2a5654c2096c3011a9e4f5c02194eb0a0223949fc81590bca17a4612803b0fb601dc50f87fb10ba10dc02194eb11ca0c042e98d5f093e131c5ee80c1001a0044096856b087d30961808d4f0ba64f5c02194eb0a0223949fc8159072217942f4952b086e30949e28bdd093e501eaf487da9a9f010c2f285e91a9e010ca75850127ae2394a0354379022078c1805407a7f20c040ac8391008653ac02385e50bd253dc21b8081098e54c49e287db00ee287c43084ff1abe2f74ad38c6d0182577488e8c030a7a25dc62453c5807600f401c93c517814fe666a837d188d33fe67f8042a7b3043c3f04c25984a065c63653d78e5a1df2472c8e500854b062f285e725814f1e13191d4a58308bc32942558ce219ec2f385eb04aa08e489c837902124b029e2cbc92a3e2f3a1efc05507bd4c66028845d244548c607880eb1799450e0ac814b18993356028804f19a9356e9188b5a9ab3055c6834b8b81e62e2a6aacb032cc62e0269ccc77036a314a673c73b0bce17ac11c82e7071132d66be91431ac91fc63158b6886030c0402187f129ee205e049959c8fe3010c338867929d62394276435d8bca179cc824301808632d45f885e50bd256d4a758ca10fe231f4124803d00a6011c64a84691a72594c64c835d1902339c07a8301102e58dc61b8113230e029c17f837d18fe4f146a9c33f22b90c061808c590fda17942f4952b086e2f1c24f809d2ab50d7664a85e50bd20d74077952b178d0d763f88c7d103631fc0f480fb1a72594c64c8301194232542348249007a014c02385eb0bd20d745e380a7006e044c61b814f28910d7663f804f18b2328464a846918fa092401e85e50bd202741ae87db143e572421b435d98b2027463f96531932056c0a78c83186e354424f915d067e0d749ec8295190d35462f285e9086d34e66508c9508d2303c67f8bc701de34e46a8815302aa320cc078c989aa31fc463e881b18fe07a40278ca1049200f42f285e90fb6287c6a88c591a9e569a6a8c81b18fe03ec05794489a73325467f8bc701de303c65084690fe231f4124803d00a6011c338867b0cd220d438682ff057e24e469c8977186e05242f285e9125a353e24f84369a7324e45e38c0f18b2550c3f687df02aa594c64c4d1798fa206c63f81e90216029c07b8c0f0e721cec09281992872321c3fc943699ff17a42f2952a99cf1cb42b4877c8fe31fc439696530ef91fc665094eb192a17942f585e904b65444a8f8219067e0d6c607965319320554a95803b050a11a433d8669178e0b0407793f9323e1fc463f4cd387d6086265ac04329d6010c47286790ce203542764c91820e07245e18c6982be079260fc5e50bce307a622c45d2c45307e38291f497ff17942f495b497af0f5c3cb4a798da6194a4b2cd8b31ca35d2472c5e5299118b62f285e908ea551a1b5c74314f10d460af938083fb015408d836a834b11c4c8040438086307c0d288e50a6e25946a9862d0aba353c028845d032e06bc0d181ad18d2345c6488bd702b200e407581fd2a8a1fb465887df0af2174c6a88d5b06a233fca8f837d0ee226224f2c73900aa01642b1496591ca06942a9862c91cb010c60f96550c5b31140218c1f034618b4648488180a64c6241ec47b0b01209638394228c5b010c60f81b5037a31a41808bfe87bf044c8c343938226553a180c05331b10ace2f385e9312d06960218c1f321a35540d281bb18d107f61428295052632d4a808ce6834b010c0cb8c1e8087010c0d28cff024e092c1238ce7322232d2021c043034a33fc0a981fd188a04341c98bd7056604aca0383008567069467f85e50bd60cfc1a48347196a345c159821c872707f4622810d008635440d28cff02a6) (q (ReplayFast.packedGroup 6 0xae40308daf1e5a12e479b897713d6017430c44b9897203dc0308daf00b613940258e19009e3be412b85fb0bfa3c9c77784a5125e0a4478080fb063118660308daf1e5a27ac25293df1e4d12e607b80611b5e013c77c8f2d2296018c7778f3712ee28fc4f585f100ba104479340f780c236bc272804f1df23cb435686a10d4e018c79b80f708de0174797897713d503de27286a70d5a012c70c8f2d08223c9c07b82b989aa3cba07bcf2d009e3be427286a10d4e018c79b86ad00c236bc4bb84a513d50186272804b1c32013c77c8f2d09aa3cbc03086ad056e1a843538eef00c63cdc4bb8a75147d018e12b84730c3e194a030c04b1c321394337866718a2313c25c914680b7016c07b8dae80b7018c142805b009638640278ef905b23c04003806105223bbca5e833f06b60d94784943f1d0103de0d8805a80c7016c272804b1c322e2c6d780f7014e0ae430c80d280bb11bc2368f2f094a3c9a02dc04f1df2012c70c82d91e020b1c00280611e2a2e7402d88311b5d016e5cb8ee9009e3be40258e1905b23c045ce82c709ca016c02e805f00c618648a382b7033e3bbc740834b30f918660278ef9046e5b1c27280510d5a24f430c8936972f013c77c804b1c320b647808b97173b13940258e19009e3be4142828f05263bbc6d7914b0d4a451a5cbc04b1c32013c77c82e71e3e0b6478082c7000a01844188daf0372066c7684b8b809638640278ef905b23c04163800500c220c253ac5f114733c9c505c46d082113960258e1909ca036c0258e191e5a3144627955f0096386427280fb01fa3cbc046804f1df23cb433b81f10472187c51c8f3689cb012c70c8f2d18a2313c50584e5016525de4bb86df1e0128e6780870d0dbe2712505c04b1c32013c77c8f2d18a2313c171955e92ef1b4c0278ef90096386416c825330b92206a2793e52ab90c0e36f84690605202e54f87f387f62a220ccc24b1ae501ae34894a6802707f4009806b034e30da05ec043083a30d2035c013035a004c0cd8199002601040fe806b01c2010c20e87390e7617942f5812500de02f46078bf1021a03a40738c95190211ec9e18bf7183e31f490b8c7f0362321c1a5812b27ca53820ccc0130fe6202c0cc81a703fa636c62c41998bd617949e18043083a1cb40fe873b031e066464c8c0f18fa2fc4643836f0a560d2c0748ac7192a2fdc90b480b8bd6004c2f293c303fa01ac03687390e7601bc092818f1a2d1fce39c801303fa1cec05e8c8101ce2fc4ade806e817b069c009406f808217ac2f48880802707f40358043083a19ec33487f301da202c4bb95070566004c6748c81187e33b429e81a3035230544f482c1021a506405e8a74802763dc3f980e303fa0384009881b223e2fc2009d8f712ee2fdc4059507056607f4035806f00da03840218a0b223e326463f98d11926102c29e8443286221cc009953e941763dc0fe80e1223e30da405c80b12ef1fcc07781fd192a038488f87f301de03b4c7b8cea90170384acd880a91cb05b4472480b8fe603b407181fd17e2320426c84d503fa2fdc40d98d11942324c0298c3708f60384021841d0e7217942f38c9d0ace14fc5ce8a0b2a1a481412c991102d2234a3f9c1fd178e068c3f98bdb10162f845e181fd178e25dc0c88bc492ef07242718bbe90171fcc5ed8bc303fa2f1c03780e10e7216ac40588c5ab361582405cbc1021a010c20e873b0e66179c396925d08e25d245ef853b2b711fce5e187f317820434462853f0086102c035806f087e2174405813a918b07f45e388c517ba03d45e6897702d663da4bbc1fd178e239607081e4918b2f8446284d9177d23160fe8bc701d22f740c88c9117891fce0fe81a3178d07f607580e503fa54c45df87f3178613640e08be08fe703ac0fe87f32a622fdc5f280e5177e206c5e584d517b61844462805312ee2392462c0430bca179c02288c5147123960fe80eb01ca2efca988bc509b206ec5f048c58be22f22278c85d2aed07f63f980f301c207f45c580a7033631b45ff81b91a7907f607288e518161fcc2f585e527862fcc02086710cf213cc5cb957b008223942f587f30bca4f0c0728bf318162e5c02a8c0100862fdc60485f100de038439d872d180a07f44628bf504a60df404b8bf902ba13c45f548c58086102c2f8957710da448c3f394e108520cfc295915d17d507f602088e50bd61fcc2f293c301ca2fcc6058b9703fa30040218bf7181217c433d873b0bce14345f6837d118a2fd45fe83cd2aee18444368af5224653841e9963497db03944728c0500861fcc5fb8c090bd617949e18bf30be21cec3968bf909e2304a5cbc0e51802010c3f98bf7181217c439c85e517da309423d8c050ac614f40f08b96984b03945f6804308161fcc5fb8c090be201bc07085e50bce309460295070a7a10fc5ce8a0910da18443f38bf50852094c29598f7012e059c5f54c2581ca010c3f9806d01c2307c5fa95770c2221cc40e93d2983f015c90298f698171fcc07288e508de50843838c0a982706b45f548e58336029c3f98bf709b2239460981bb18ed304e2f587f30bca4f0c05384d909aa239407081bb1036010c338867b0e76179c62f8c5d18d655dc0f48bff0c2221cc3e083cf18ce2bd440e819507f250ea5ffc2dd01bd23963f980e111ca31ca5fbc47d183d23960dc80df05ba) (ReplayFast.packedGroup 6 0x1f0c248401b87de006a00fc1790a360ec200dc3e90822006c00f804107e20a0c24887c323de4b6436385e70e9e1e2c00e80210f46169434184dd2aca189c293837f224d01061f8804107ea255c1e88947072225f419188f0928f12443e1874f010a02243bd95650b0123c649a897d11e2251a020c01f010e104411c808309221f0c3a783d1126a1e2c02080450112564c3df87bd063a194c33386770ce21ddc8fb82bf2b0a0e441c7832112ae25f4208894d07ee24fa4a6c8f1126a251e1d7884d107224a44da89238e964cea478c41104da09ac491449193a60fb62088083008a021c6128491129a0c744e183ed07f225f44f6918b12520bd447843ed984a12444a689c307da24a417a89ed11e326b449a89b5138610440418087063a0114044895703f6169c4c685130b0b13e47fe43ed984a12444a689ad0822020c043831d008a0fb4b64918b12ae0f444be88f123d2247cc3144918922272c2c283d1127916163e48c21126a26d44a3804503f640442c283e912f9161634e8c25128e09a435e83f928f22574427875b105e16144de495d86464f524a9c3e91279251e4a38491139624f634e874f1279251e24889471395253624889ca928f0fc4494493d8f921e921f6c4110106021c1f6831d2d91124661289471492124449e8977129a302c9b098630b7a2842248c95312ee2574b2d86890d6a0bd449e894d2f52243444686e709ea302c04280830082011c04380890922132c3529863144125764bb893d129a302cc31896892a725dc369893d128e250c494494792ee1a246128947128a25f24a3c93d184a251c4bb86b512a625841fc85a312ce60644b4494587aa25124a6c7410e8a1d0c4f589fc928710440418041008a021c3568275063a0afa49ecc2507fa26340428083010e022449e89170faa4aa44ca493d92ee614c8bd91a30eba26744a185ab0b7a24f44ff894d13e924f649e8a1726d218a4320986f142924f649e8a27128625362f392de9287104449f89770d12251c4a183f918a5250e4a18985255224148838c29128f25dc34486f707a225f44a2c3f91869250e4bb868913060fe461a965707a21bdc4ae493d92ee1ad44a18689008a011c48d8917111a1f54c2289d909f249c45f986e10e8224f24a1c9770d121ad4208982530c6250c4a2894709f24aa4486888d0dc218a420885b723b24da44a64c3b8eba30ea629d65712ad30fe35f98b4986b09b4c4e47ab87ae1eaa4bbcc3512ed30ee2d987a8986b270c2088c3513da30ec4829107127e30a64be8c2912ad30d62088c3b120a435c61a893e9877011c33292e5136930d64f68957008e199461a8041008e26d44ce973725ce26344d2842317f2010c8d68928986b30d43ad979e986b4d842db91e7144d30a61fc935e984b104449f4a498ea6292260fc7450d2a4a2c87b4c13a396302e8b797a897f3108c5fc4c09a69a2f6e4828bbfa20e435c2db83fb114d286648d888d2fa510464f6841093ef1f24c4649eb808a011c352860c93cf1ad437146198f421f2a208c97713ee02140418045008e021c04489570e9a186449489e7136a24d433287510c16183432089cb13861a144de83d90d6a1d6c208871293cf24a40fd89e71396169c4bb8083008a011c044898d084640643e489ad0a2627ac4e149e7925217b44fb80850106021c04483d921d6243448288c921ae63b4314841117b518664fb8041003e01141388a191386279c4da8bbf131a1ab49e782bf07a20bcc30c86870d6a010402390eb121a223437384f52e69279e022804713cd2efe50c89c3177e186630c89ca977f25dcc3786290c562efa5fcd0f1247e43a25fac74930a92fce3a1927097db1ad4344871297d70b5c1c54bdd809a49fa5edd1d9177f50344de4b9da72e0cd48d7823712052e5e38f91ca971713e4a4b4b0b85263ffa51ec6850d1e1a24b908a3c94eb1a243cd4a3fa3ba198cc3c4a3983a207247744a2f9c7e07347024a1d894a5772509cf8d06963eba503cf43275a3b7a4fbc9d312ee5d0c4fb4a05833a43ca4fbc9f711e50ec61d8858893ef26b43e389c30f8626944e585b10d125dd40bc938b12f927ae27c901693cf1d4497b49df82ae3aa24c3c3f3036525de0448085010e020c4ca493d8c52182c4fe49378e9249da2fdc3230e9a1a5495e44e58ea60cb4b22441189ca104404b85fb126d24e621190e88bf717ec2df85b7140e27b487989690e9a169449c85a313bd24e651781730d2a06144c383fb257d24de20880970b565b1c5028411012e16dc4fb49358eaa5fa230cc3f10c3124be1fd832307aa5ee237bc753065a5d7230cc2710d5655222fdc5ab2d8e274a272c411012e16acb6389a50b7a274a208c5ab2d8e014c02c84112212125c50e85b1146d12e602b80530d0219d4178441180b2014c2d59109092e0ae62de85b7142503de58595dc80c3102c03b885d27ee10fa02ec5f12baa5fda02dc04f00963cb477c8e1909ca016c0308daf01ee017434f86a52296018c7778f3705723c041488939126a25dc2f88f2f097a3c9a15cc0fb2ed901762728f2d00ba1a6c51c82b91e5e013c77c80f709ca017434d914b1dde01846d784a5125e279c14885f11e021be479b42b9809e3be407b84e500ba1a6c8a58eef00c236bc796846f0dfe1bdc2088f011e6e3c9c14885f1126901760258e191e5a))) (q (ReplayFast.packedGroup 6 0x4d544c9488f934616844cd89ab0eae27443ad981d13251d5e3e395648b4326ac3ab89b3007a16844c5938d1392223c9ce8992911f262c46191b324f616944d145f78bee520c9bb45a1807a00fc2d095f51391168601e803f007616844d189930b5a146c2b587490a5e223c44588c9236617e432c85868eaf24844d5875713924ecc4e887c3258227049e293d58b4e262a9e2d37710f246cc93d973f13454dde01c803f26ed4ece4c985b30ad64ecc01f803b0a5d1d5e4d5803b0eae268c9ea89d10b6647649e28918a7ab4f5448585c7238a264cc2289c0a7ab00ec9e2c88913261d149da4757935616b401d93c513264ed4445888923661d5a9e2c74513254d563a2935525865ea29dec64926254ecea49888aa56700e401f84850d164acc9aa45f78d0e17da9d6d7c52c4d4e9608b968ea73706bc6d0538d807a00fcafa45f7807a00fc31585f6a6ef13e425553558a325ba299dcae907aa2ab22f9c0ed047e24ec2f94255aaa20d2c40c87ff1841006e00d8254a64f006cc7148d38036234a990c01b2c09107e00d841e8343006c0d052f780366302978c01b2e1d4ba600d95cea5bf006cc6152d7803659d296ac01b27654b0600d94f2a3d7006c8f552bf80364c9a95ec01b2d194aee00d96e6a54b006cb54529b80364f72945c01b2f0d0f8e00d83e2830f006c0c3527f80365b9293bc01b2d2d499e00d97148313006c0c4433380360cca900c01b2401496e00d964e842b006c10a525980365842902c01b2409495e00d94aaa4a7006ca65510f8036443a91fc01b28d9463600d918ca477006c990523980364ef2918c01b2719489e00d9256a413006c92c49138036244a8f9c01b24b547be00d9252a37b006c91348e78036239a8d3c01b234d124e00d8492a30f006c8c348ff803623fa89cc01b227144fe00d913ea25b006c8964037803600da04bc01b012d3646149828f1b213766149828f1bb1018622c8060a37737a41489010a3176184c4751798d9e1b1c11c50e183d60aa49e1931d0d36590a857d23903aa070c77650198a3a499a80bc7492c0d33463a48cd087bf01441ef4fff8f0e4b5a096c0eb02590176124805c988b01446224ffd865e48227d7c3d52f590ede3ae83b68517196c1454f8d8b5e4dda7c5c7472f55324633f8c90936b02d44da4f2d8f224bc23f9c3fd0fe53be623e92c090770f4c41d4bd78d2e2f5a75cc5eb315d3aa63a498589b371a44b6f4d7d8d225a7a6b9c5b325a930860a48c209abf043caaa486188b2218229ac4990a692ffe07d8bfe973b0ffc5ce4d5d847a574a6a8c08f3199353e28f97a68f63171c3d8433986725c621cfc753073d351e3a9929a9a7b1d4c9744d1b8ea651ba68bc75328f90da63a9836886df1d4c1b7405b809a016a67fc5c5317d33a63a993fa99af1cac396872f06a933463e2948a993b1d7495d4c918cde4a9263fc6c32c05317e3a990e098bb1d1cb254c538cda5d9261ac69b2c911bb63c396e0816f19e405b462d8c5a1bb2409c057102530a62d790e6984b006c23f82611a353086086812a810b1294b0f87ed01820014008808494931054ada4a3d8c3e4972513d52d27e117fe3a985fe87bf03cc1ef4a21894a24d250bca171fae3fd40ed8e42942f285c85581c31ce5285e0e381c51cc928563ea884b0646519432d83ae94230e3c1c3811f2ce527fe00d81850b2259d24fed179123527d6354913c93db01ec01183f101a527ae333866d09d927660e181d51dc9274e0e181bf1c31272e03e807b03c9270e87b948522d926f6c22916f304926d600d827f2c1126b68e791db0a121a7c24686c30bd2179c02195b3083a13a427697372962552c16e88d72799269600d91cf23b6098428486c3091a48f4274974701f644b439687390afe49142b0488183d222024cec4e709c21a0a4cac2b50546557a1b6c75306d926363a9915c930b03e488f498382c254b49f9497d89ce57fa30ec01b0c3a46ea4bbc01b2b4125a601c940692cf17c42958ac692c3096c1af94a328692576230803f01e6055c3ed49578072038c3e9494da686172a4a3c0510ae615acbd24943871a4d541c4493f8ece0482412c47b104924d607595a69253118423490ae91f300ec01c8d9a91e31a3413482f5053120de00d873723e646f23c0c46308491bde01e93a48b1b055407994c48a6b09f406e80b88a5f14d438c852e8b0b21448f488af1222163432c879a8923006c04b920504c21de2208c01b0212443c902877887db1a6c32496328763006c02a923a86331d149459680810b00fc2528461254d006e4f6801a80f30d2c75c40458d02132a00dc3ed0036274a00ec6892edd006e03c89c3003600744ab8411127e1a241fa9657080225f200ed5a500361b343e087bd2eb616ac022801c808f070c0ea8ed8808b255c3a380790822011402389c3127e26744d286892ede1dc43b3926f12fa182c4c68943136a596c494401d803a02140a2895700f210441c48731066a28f449f976f12f902261a48f8a810f10043c0401b8036272a041d47903f6441c41b40798036021404184910f8e471403c88f90d420fcc0f28d5c8043290432187c72b260de43bc401b80361bdc4ab89ad0106022400d893d00421d3c3d286a90a26104404386ab063224d4022893f136a270c494898d03f60bd42c24041a07e378c14a90028043) (q (ReplayFast.packedGroup 6 0x4eca53bc23f04963bca37cc6f90d560c7a12ad29f1bba05ac0c887c30e9e1e2c0f293a90b4e068c0d385a50352023c046810701f21e94888893d0cce19a435587bb0f7a260ca0c8777253a0dccac6935106f2087c31380412262105c53585270216298453b901b1d763cc48488255206529de6f98e691b422fa421184f914ed39a67348f7703923ca26f9cdf3094a42f2a0cd10d06e6454294fc7c3253d37760c887c31bba4a7e3a785a70352444487c51bb848e092c801408588c202126eec7c30e9e1dec0b6929f0f1607940d481a700f603e43d28a850cce19a4336866f0f7602e48a8854b0aa2106c94d4041808237748dd506fa0a6406c8379419212156de36685c930d15686bf787bcab2311d42895583919e523aabcc3d704d61a5cc4983aea3d71d448f555778d16223443d84a92fca1b82960c7c72581556e0b5810712ed554e138937d8bca1a9c34148378e7620da872c5bd21ca1464943934d122e24143d791b326f943962de83f507f60ff4ba692e7269a1d6c4868905119246cc8c481732aa61fcc5488a99266243949b48a8314a218a43209367152d554e9cb8af5235e2bb28b0d33722c24e8a3d5c26b0f5555463a99760aa971a5cc4f48e38f0e13e424286e711d64644beb88e2a52f1d742d987ac91a7014c46942058816216c43194150881080e61087ff0fde2064102820300da4a5a152c2a52a9307b410b5547849e00ec0a99412aa8b05540ac815b1d1954fe33c867109d954ee2d48527083206b420a84caaa630a7c157955eaa5f00ac06f40b5815e02d4177552b807654baa86c6012c1e55e2441c461110613faa83c1eb05b6015c23c860122960aac24995829a435134a4e4a8582da160251cc1b7147107be2f2860d2e0e00c40f78d2094af295c17a8a84a20b15acc1285b3220953d62b598250b6660da6decf691ed612946de4b9b81f6025a585cb9516162e6c2dd8ba890a71d6c42954f380aa015c1c654eb916e17625bbc62b16ed53863648978a99716c40bc9739267d531602b8257012d52ce2a7838a9bb715a4b8f4b91a20a614a041c32307a6020a570c7490e9a2b82585c5bd17210a3ea598b0b051e0a546f04b0b9616376aa55d42b21953ac683f8eb10a56424a7c4c2951c8b17c45354d959eba3e0436f8f889b23364472282911b292e562db85b50b622e52a53c1d91da943262e885cf2191259e1a589669baf00fc01e80391bad4a3e349928e92f31904bfd497392e6610c4bc54a39da206f47165497812a02442c054938be211949e5548b85ca133c34149ad8cb21c642c349a5934a26b4bd854858d86531aa41c655115e5f0aa3ec5b730a551bea07914b288551b61fd85b702f24aba198c3310431449628e9124a8cb1d4c1d08778a8a3092c91152f189364bc2483c5db120e1e6aa24c4012b2549ae3a787c324d5510e19683a106d950fe3159366a87705cca1b46e98d1613e437454398a321214211939d306a49d446585cd10fa12a293ac42324ea4e72a1bc68d0f0e09a435b82f50dce23ac8c897c111c5005e00b8228a5ff024c97f4da19b42129475d543184ba098c1b654278d1613e4bf34c0b98166092a0cc28f068a294aa03c35b042d4fee1489544a7ef105421a53e5821e510a9efc10d2aa94f760719542a7ab03bcad34a1587aa28529e2c51d0b8626aa9dbc7c32ac94ecead484a5284d4b5e0c292d6a75f16f42c4539b8bca1d4439f52c98caa16bc964538d8caa16bcbac537f8b5e19543d687af115e4dfa965c9c325963efa9c4c6a72c654dde1968368a6eb00ec0a880f10fa50c0e1268302a5ab05a4ad54b9f87f24eba550c25906d1214632087510ef119569c6865515421e8c3d083d10b5e24742fc88510f5e229c35898e7154f1d3c321911929425bec8fb877708f605bc2084aa18caa16bc48e98530bf224f45b387ad0f5e1d749bb46558b5e2474c29890f154e4b543d687af0e2a195435e879515424e6c8d78b9ea5ab16bc48e9388954f16bc48e87af123a243c2d78655154e4dd43d64aa78b5e24743d685af123a2a9433088510e4223ec96a8aa6a7371af432191e730c94e362d7891d0f5a24743ae85af30a617e45b387af26ef1af45a191af15354d5609c91aa962b0fa42d44aa78bf22bd4c2988cf16292a8655091e7154d4b569c58aa48bf31ae4c4843438bba0d2c1a196a10bf148be50595632e4a157a74ec2512ddd270605580d2937711f428949b38d925bec8d0845326d208d412b89ab244e126497084f308fa03f4917809693574da48d08257046a114c36496fb25aa157cbdf814302c6469c46984f2917b175445e86e093371234a5880fb229a13b24c5c2f52d3125563c397fc92431a943c8868322fe0a04b6c8036911f00e401e803f007636742638e9c8bef1a249db98248b43192438444af937612bc4e485a113821f2449e8039007606c49cd45a18b42268c25789c9135617dc3d187a10b4e262c4c9979525661d344aa45f78e9e223c88887a513661aa42fb898a911f1f0c4e885af23b2246c43d937727a9168625785a5139112be2d0899b1356223c49089c1095e168c4c544afa71a1a544d986490d3612bc43d890d26a912be3c7803f008600e425584af09ea120c36185c321e61c3427782e12c394d5634a945d132524862d1898b26ee21ec48698451325223e4d1888f1382) (ReplayFast.packedGroup 6 0x4948c34fdbad8e55327c8c1cb1e813cbe05694011d9d3bde77b81b503763cba76cced90dbe3baa7bec14d2ba250247c84e07809a381a714ce29037a3b3270ac1c51c05276670a89d91e393de636684ef09d6125422a4ef79efa07047674e97809a3bda6d0cf2b036a3de2503ca071b42387c0ea8ec09d233a5c7484d7785c20c5a410cd7710413ec676281bb1e013c260da81bf03823dba723cf0903763b1a437c15110dd38e63c683b90e7d35de07a8d769bf7033404b4d5788ca17c46fd8d569b630934122824b1c8e40226d6cdad0dbe36c26e6c6d31b9a3b847ef8fb1009a053436f8fdb2ad603f471c90471fb21344b588fdca08f026c01c87df0fea1fb417a80be9b77411c6dd50019c8e40029edd615006d4f662f5873ea64b2ad427c8aac9c8f08ec723901ea08f11842349046a003091c12790009d2f3a2c36f8e969d573a8436f8eaa9f733e7436f8fb88737091c1cd4f938dbe3e4a912cab90c562ada4abc181006d0e6e1a4839a8feb255c3fa93da9def01440278ef69c0f013c0258e0696ef2ddc5ba4fa3a24608027c7c04d1f45371e02b8253012d370e6e38dc29427284c1a383491f1d43269129222a17b394c7ae81c91e0537ee6fd87eca15f3eb472981bd1e0538267d681b51e05011e0238e091ca206fc3db8e4ca0a317442e99054a08b42bc7328fd7037a3c8a81bd0c9295537ee431842a9b6f36dc6fd4fa3809638126e2c6cd2d7530b61278c2c93bf55144ef4a1d9b8a3e8c50e8e309cfb3ad40df8e7c9f3719c43de4f8182a605440a48eda9e0b06f40e190bd1e0936e66dc90269737014c5cd4dfd81c2363c02980969b77414423290449b7311a4c8f4db79b6e06dc0da8df89b6f39e40e48dfc83d336e46dd8db703d263ea6eecda11bba070c0df8e029e631d4c1d3877c9bbf3cc407580f31bbd3cc66e280ef1f4939ee8d391089b2f38c476c81d51f41364e6c98e3101c637126c7cd971b1e3cc271dce7b1c75363e07780e91b1d3cc66e780e31c75365e07580f301ca365a773cf4f1c8607247764e87a4ba13b273dc9d91f9d39460de81c11ca121be0ab814b1cf5208643788211c9d31be23a8c6e9d0738c476c81d71f51011e02381bd1df9364e07580e51b2531be0818c6e9d0322047cd4e7f92820bd44954d7b849635ec73f814d1cf939fe12581531af539de7c08fed036a3cc264bc151192d384e196836c8737054cac3839a9bf737ec74181bd1ced36167488e8703723ad26bdd32505f935de0738e3a9ae30164236809689ef13dc27d8b1e9adb1e34acb4d578522031a695c04b1c25342e07380ed1b1d04ee086813a9a0b29ac17a8a9699df07140de8f36993f07140de8e80993706f46d74c9782aa05247734c898296056473f4c6f86c2579a62dc5eb0cd21cec98e836c98a317c41488a6a860301441804c4b94d20bd454a413182a204c261cc0fd2b2130b62359158984f57140a24c0781fa037a5f1c1030a2525763fd895c94f7057cace4a218d4e23163a890fc90ab054405693d90ffe002c4328424900329ec40088550ba2309c0cb81bb18dd21564008a7b2b8e21546bb878f0f1635c461680f30ba635ec2388169032e23140d68c750b5216045f1876f0ee6127c2aa8d851a1624d402d8157206e1fb2400ca7b10aa35dc4008a211ae2174c3b98d7a9443173c2e887731ad9200653d88011a16174468248018f1e1e3461c8b0b187229ec0a8803b2b8e21546bb8d7101e6174c6bd8471100206c40ce8be318ea28843f685810ede058c6c2805b206d288651093d53022355a400cd2b068e200462894470ede042cbc18d84900334ac1a3815127be06fc0de81b5100235246038c75108a10f489b8cee987329ec0a895c70a6e30e46b885d31af61554628810d189634ac9f19554989706740da8c749873173c2e88d6d0aaa07046254a7b90aa327c64b8c9b2b8e1e3c3c6867f0cfa19cc335878b0b6e16c45ca95bd175a13bc2aa8c3903b207346478c5b033a10f40cd8c8905820f5c53d55c982c61602ae3c67d0ce613a2953c6d30f95231601d8039185a06b45f14887807e4a9a42ad5c70f1e1e3458595c92b8e23143c686730cd61e2c42a95d32b9e35ec24f81910346069c0d48c75185a2f8c443810f01de027406087ed0ffa555468587710f964ea438648558f1e19f4335878b10aa16a2ae4d5c72b923622ae9c16d2b55573e3c7878b0b51571e33e86732b8d56f63c7878d0f2256f2ae3d5c702be567427755c98f1e1e3458555c78e6a19f433985612b3e13baadec5b1161923166b8878f0f1a19f433984ef01f22e546348735118935de6bb8ca50ba2362260bc461182d50663c6878f0b954a7e230840b276544c633486790995326e64f85cd193543568ae875317d140a63a983590e7d409630284389f3301440278f98a03f409480f824d047e40a280fd025203e090c81c50258482093c1259024a05740ac11f903aa17b012c6d58f1b1e423c7404d824f2b52287c4ae507582c64ba281bc24f2e0540ce26092fea0370cd49044ef3a06e41b436f90749d7714649644e69806a52e271ac48521a937ce71a8f4103923b726eececb1e8606f47134da19b42073c0dc81cb1c09368650381b7036a383a5f4c54f2b2928e65178a39036a06ec70c4a2f97d228e45174be99c3e3b040eb8f4a802b2fa4295800d002a)))) (q (q (ReplayFast.packedGroup 6 0x3e7c0e08efa853f0a7c94043319d5e3f1a14fc33106cd001600280d1053d373e39d87391fbd36ee13988fe9b5349649404d7b9dd63fcc0e68f4c97873a8c1a583471ff120ce95084ee853f40e400286d3221a55ac3e185a92ad21ed47ed94c683d32ef4a89405d810201f42c04005a21a07a43699497000a5b1c18e400580ba07a48869497000a05a4974876f2e4e1d943b9878d1d6e0aec6b693a506b2082473840058ee6525c886805d0f1a1b4c002847b2ad6160414f831d2b02512cc8894b4853f001423d910d0da655ac24686ad150a0174a4b8bc30eca1e3475b82c122fe09dc0d981210b46062a002c1e90da6017488694970eca1dcc0028ee3036620cc18e91b92e52644414f483380ba1b4c88694971786001477181b30b461ab43b2878d1d6e46dcb5d400583d21b4c02e910d292e2f0c3e087c30eca1dcc3b782850f1a3b8c0d985a90b3255bc7be8a21298e549495082bb058e0b9c8ca833f00090bf67f28ffa800b407c6ef8d9f029a00146d48dcf05fa36ec6bd8ef303823c1a17ec7df10660bf477f4dcf9bbe3f94748952b1b9d36a66ef84f720623fea002c04f009a001477888311b5140c63ef92230fda20cc2e884f9018e0bf46f04ffb9d223b6402692609f63401c15d4f7d80ba07a4369910d292e2f0c7adc4772bd53b8e886959a97ab0b5c18e4bc38d9e0c7443741e980ba1dcc0f4873b1d6e0f74940839331ed07a63b2910d0f6601743c686d303d211ecab58a850b021ab42e3919f1b8a05a40d941e983d21d943c693a50f6e1dccac2905e83d31f0c3b287730ede525c88687b30f6e017448985a90d5a07a40d9957d1786288426590072d952f0e2d486ad0f1a12dc8bf8dc483d31ab4ae98a2109963aac0f496ca92271654acd81b283d34dec7fd405d8ede06c402e867103d21f042f385e9305e19e4369910d292e0fac489831d10270b7488441e9835e017409e96530cf219a40f4957b099640020f4c773292e44343db805d2ca619c433c87390cf61794334872d050a1e34369950507d6244c8ca8813063a0bc40f484d9099507a64c485e70bd260bc6238773221a594c369956b2a6a06741638013008600fc39c873b024a461c04c81a9029a1f7c3ee87ed103a02fc0f48bd503962f0a695c04d1a5539c6b6394dc9b4f11dcb494943838239c2363c051009a3b8a247c051009e40c2209d01f1d2e1f7a14fc6cf0f1a1ab489a96ba80bb06740d8805c8113123424b85a880bb525c3b287730ede44343c686d300ba199c33b86cf0f6a0c7415f80891442123c39e838703d645e2044d4970d9e1b1c3da877308ee16040b1894280bb525c3b287730ede4434142878d0da6104ca788d6d011211ecab58a85093e1ab4a25848d063a0a8c1f58db1053e01740788dc280bb443423d8a850b02051c0b4829f0f1a367c0598e5514723cdc714839908ca20fc8898a1f22461f9c02680c700ba369a14fc78d016628ba044c41327ca1d94a788d6d0ede104ca4b87c3221a1e3436983eb274a4e9c2d48089055e0a7cb6b831c811306a43b983eb0ede1d941428db10112373677b8f370dbe370e7ad8fb08113377c7488fe51ef205346cf8fb91db201340868f7d0fbe1ffc3f6812b0112370caac8dcc9eb707040da8f5aa74f0fac51094970f1a0a8c2478597274d53c63b78413292e1dcc3c687b720724f9426684d12af6506cb938942a7cb1ab4b9a53a7891e56bc0188418a0731f0c800c5c70b5120a615788289b6340046d88ff9049240e2247d5512329104e3b2876f0f1a11dc20993a727125764a64848f27ca12ec27453e58ede1dcc3b284770f1a104c2c08163274e4e24a6497272bb2525c247941b0f6e250a9d3c78d096e0a8a209c4772e4a10c49c4841305450f061e0873b0ce25c5c1de87c087831e3439f8e3907825a22981c26117353b4e0dc81bf1da54bf6a78953ea487055c8ac50358cd219ec1615007a6f64ff49214ffb84b24ff48aa83869f3b0a8415886829d6f19a433d82c09d5f3e7c36f8fc09d5719b4981486f8cce5e320a6c86f02990a8e15192fc9adb058c6b64361ab120d840c54ea787b22982751cffb206a0d247514e9f88024e9a15bc2b72bad3a3e344868716c53a3657a862b15e5208675b8e911fca20848b58fb2998305447464c77998230bc63b93e51a193a360ab8eaa9d1305440ab8ea69427284c7448e8d068a3a3a745ce9f200e3abc1a4900c81133a2c0448f9c9d3f401c1a383451d3d561e3f695dca0bb2c9c27c8b5aa00f401c753834b20b952e6aa08259054e4b1439f5009805a4022a55c04d1dc94f6635194b89b3f00ec01f80391b3d4656ad793fd27b137761ba873f0cf637726efcddf2329397e0df81bd1cbd34ae0288d2a9f0313646c94f69836a3da20a6cf811cf205347464efd837e06d47b54ec59d8a06e40da8efc9d8b3d540df8ec4a7c701440268f2aa00336c48004ed7809e013476b4ddf81e2377a8cacddf01ea03b46e74d9d807600f401c8d9c9f0b00bcb5e4f379f0a06d40dd8f369f0b3b4c0e08f849ef33d1c7f48cf1839a3b92654c4eb08e23de217fd21705fe29aa5e6c04305762f346728cf11f1232a27eacfd50dbe3f3a77fd04f03823bfa101c3490405411e24684ec9bbb0bbc8ca492988b624a2503cddd140d4026018818a9d6f00ec01f8eb69f2f092c11f8f969fbf) (q (ReplayFast.packedGroup 6 0x66c771875f2afa05cc2d580050f1a244c24f848d26861ee402e9497221a067493585951a563e1472b872d0ea61d443b6814d17aa02bc21e84e301be0b9c6548ddf1be2512c262821f20de407c74b8929008224b25eac7510ea64434a4b86d309da11c486d95df09962f548aa86850d5a31da695d26b02e61e34369919b26420f148cf8f2925421a0c27686850d4a4ba40b7829f043e31de0208a6314e25dd45334913a21a34ac4898d2b221a525c63b87b90ebe00143c685a90e9e1e948fb8e570cda05bc8cd92e9254213b272bc779016e05bc97484ed087a60b44b281209a5706743af4c77800a4d0a3d1c74f033a1e923afc7a30ebe130c00286d3221a1d7c9a1847b0b0205a454281b30f1a017426c957b1e761e8c24686cd09821a0c1dd84bb0b4e05bc0a384d1292e31dc79788f31b3e06cc366878d19de34ac1f58ef128ca0cb432096d3071534ae1f982a3143b34ac7738e57143a46ec8ad81b708b239aa3afc00511e61d7a73ec48d2c4d316e3c698d328960c7a3afd10d2b36525c00286d3063a1d7c3ba876d1cfa38223afd10d292e1e8c002875f2a9a566c366848d1e411d7e00287a30b4e525c369910d063a316cacd878d0d9a3dc406f80b300561ab435296850ebe05a4b4785810ea611fc3bc475f83663bc43af4f71891a4434a4b959b1e4313b483a8a2c9d433c8482d4e9b9fc2374c7d68f4f1f2e305a5e1cbc31d420d1474d4f3b8e5a1cec39c91f297df636c5f74f2f9f02342e0788d0a9e531b348cd919f062d3c868138611209535b63a793728f4700143699497221a31dc3d14a578ef2045c1aa47a38da64434ab5959b292e1e8c00290010e9e4dcc52b8f2108fe16040b481b3228e35b2790c0050da64434ab5959b1c1135b600292fd1ada28b2782ca6907b22ad277fd58d0ef13bf603f84909cfb35b41bd8f9a9c5304042484e09899a36540da8e7710421b7c79d4df784b64b126f8cde31bee1b7c6f84dc59b8a3dcc0df8ed49b8b06e49584db389c262a26d8c1b71cc936865568b2115d209945304d9785464b126c8cb55156a29a41328af099df480c71481b7036a38424f6c74f020227b424847a3800a1b4ca4b910d2e7e1e8c18f83f10b511e8e369910d2ad60014b9f949718b616a40d4874f0f46295c5168ca98d9a1e3447980b298ef23cc18e4a779b3e06d453b8db3182e3ca262dc6d30bce1794c67896494af0014aa781631ada562423f8964945b3b9c509ca13143b38bc0de8ed4942706dc0da8e1c930f03ec24848219c123d723afd36d07e51b6e3238096899b44ac7d642ef837e070c706404786ae4b12002c00502d220f43e1800502d21b3477f87c3000a59543c685c70f6e4b543b285a91d5e51a49d240058d9a00143c686d3008e0bbc0b984cd08f61f0c88694970ede1dcc28995730eca1f0425d96ed07ea1d7c0ce829f043e20845de8aa914a61b6cbb18abc9043168cb5d475f891a1b343c691b907860f14950913d24ba13ca36dcaeb166e298cc3b8b30899b0bbc02386cd221a1d94a5482fd2d8e4a8217ed4c7016e13ba177c0470d9a1e34369910d05de11ec289805d0b021f040b184c105fa133406e8dcf29151336a6f80b285fb1b4c177847b221a144c3e1876f0eca12ecb7684c128421b3402387c10b02058c0029497091a566c3b9878d317a0acc34182fd2d8e0a0c01682192886261a17ec3bb03650bbe88680470d9a0bbc0b1814500665b1c3e083852a5e13ac654847120ea191caef42ef808e5b1c02386cd000a1f0c369876f0ee64434acd87650f82525c18f8eff012652a4177848d09d248cc06f802f005660bcaef837f19de449a177c14d0d9a16a4af594c7228e377c0d98d9f07e60cfc6e68fab05fa3de205ac73d0715011e36680050f1a15a436985ab0b8e1edc36d81732ade1f0c886805d292e1dbc3b9959b063e1d9405a84f5099a134426c847b0a26066c0ce84bb09825bb414f821f008e371433d8bcd177a0bbc92f98c71d1e5dd452b404782e606040be9173297600dc20d85150ebe011c62598c724d217523afc6d31426365c92f8c4b318e479452b40b58eca1f0c3b986db2ade171c3c68eeb033602d40578e9f03160484b299130816b1f0c36d8eeb033a066c3b28005221a1b4ca4b831f2b361dcc3b7956f02e61edc2e385ab0d9a1e3497e81211d3e062c6e2802d016a1a1435284c504320a7c6d8875f1f1e3f9450e88208ebf3c140238d9124be631cbba8a628db71edc886959b0db61364abd8a068db71d94002910d0da6525c18f959b0f861dcc3b785c70f1a16a424686db2b0a058ca9686690bca594ca9a883518b654a40fe919530e62ef46d88ab712b231dc8898a2c8db7001488686d3292e0c7cacd87c30ee61dbc3db85c70b5615a40a68a0709c65c9c76c8ec51da603c412686df0db64f8c6d08e7d08be12bc91187db0baa1fec45d88b91e5e225c3ea945d16a22da45a285190ebe3bf42a24ed39da63dc40da8f209db33b64783cfcf1dca072c7a34ed99db23c1c36f8fd503963d32783cfa103963cf277fc581011262da70dc48d0b5133be2d18526928700ec91140d399de250c70d40a98152034a141c283066e604a022c66f00893bc6a21832d2f4128766cf8ddf029a3a447c78fab1f721f7c17e87ed067e0d2450e821f1f253bae2ca85a89d5f06b48984e71a07a) (ReplayFast.packedGroup 6 0x12d425d860d11a6142c04b8055181a36442a584d722a255446cb44cd8aa61332101c1b10d4a031c32685ed0ed215fc23f848d09961804216820300aa154c2aa809709d213ac06c86731f71080e0ce81b1035e031c3ba876f145a1efc74c8fbb1ba63e54c6582031dd91efe063876f033a1da42bf847f00a6025c06c8e410a96486402992de899b42c43df448f8aa6329470440c78352123c2bf857d0da62f0c2a785530aaa2f542668d8d035e1b4c2669421093e12ec0638fd91ba63fdc7f38fe11c860814ac340c7899a234c11d8fd911f2374c74c8ff71f5a3f9c7f080ed040a01843f681531f76031c12d98ca9b1b55ac07e8f9f1ad21d3c9f991f69b0b01443ed80770fce21746ca406180a201825eac6d31b0a2f0c2aa8553091e2f54ab580fd1f3e3f548fb8d69940a16a25eac6d30afa3614a108bc30aaa154c24781af0a6e127c26084bb1ad22f546c68dbf19f241640e281c71ca636b48214d8d9b1a433c0e281c71cea36b48564dbf98b636fa5eac15117aa30cc7ea4dbf849a03c40288d9f28261f4c3ed87ed10d61f9c6ca8def223a03026b4cd69218607140e38e6b214236b607e84db1af53656205941508853616247819d1b292f0e0ce848f1786133463ace4109b23b9a5e1c48f0afa1b4c6ca8bc3036a07040de8e2f01fa136426d85131e1231d42608d7a97873b540db8bc309b23872247c1a91bce1e3477881b11bbe06740d787650ee61e846d6854f0aa615545f493711f624fc4b9398a507e6407c2d48285093e36142478f2f1d223cdc79e8f9902a6074c7c9448f895e123a6c2d01f1bbe361401d8ead1d1237ac9fa8dbe9b5b053485285510f6e171476c85a91d8a3b4c889849f0dbe09347958dad1d9e4f8c87e4cc1891a60ca420c54d00b23ad2247d01f19823d4c24788411022078c2e884fb22b63bca7a9c6df08d23d4c8ad8051009e4082420c8410fbe0e6422d90689d6b5e149454deb9d6a43040dc8f7e9b7f36fc0dc8deaa1833ad4a0981c721813ab67cc8eaca2273b1476981b5037e1b7c7b550fd88be25a2778c6d30afa50843b287730f4206bc0ce8de70f1a172487986cd2b4a16a485884c1096a12ec285868321fa353c6bd83bb2c3601642a691131de20fca889cf0125bd3df62a7855508363ee26f3c7a1254d36466c88de7305538265f48a169b2b13346ca8e090376154c7be50b18f1a2fa2852cdcd125234ac678cf371e7a1b7c678408581de021284fc6b52315284639e8a1081ef116c07b4e5b9cb65ab24efc15113bd28e60b98a38a1031744a15506f833643ca553c69d154d262e346898aa0cb08f49e94f7181623dc281cd2fd1f2d04ee0a4813aa0671254adb4c8982a23222818c25d2a193fee23a95e283ff08f40ff4f0b8d863c2a7fcc25b280d084632682109a9f12546a7461da9e618727f9c6912dc53fae35b930a9fd30f8493b441188f61042097c03b025d06261ff818892d303ac4b44a3f8b6228fa07bc0ef01ed0c0e07a8302925f1d1c4974fe58d02496a7f1d0431eba074c82c4ca5994a31ec0dd8d889fbf1d6c9664fd586ee60327c0cdc51f013f3629a8dce9f8f1d6c881480b90161fcc1fb8afa9f7301542a792de9f63153c68b4fab8cf219c479d855509e53e7e339867d09e53e6e3a8864d0ef1315e7cd87790c9a29247cf4c0d994a315c0de8c0c9f3f53242b34f9b8e5e436c2b34bd989d62f647cbc6790ce213ba75ad09f1d6a4194aa390a49f27372c7e6892c9f1f1b4c62595330b5e631a7c0c14d1d323eec7f686c71fce00ec12580f508b6456a280c0ef0a013df6865941720b13de6b6885f49d1333047444f7185c645127a6d17b2302279a79ecff31f521b7c7f44f379e7a3d3436f8f469e5f3ee47d9430786120c1c04b4f29a07a425c36f908c9e432c843158b229e031264af8421184224e22756cfe31f663a447f58ea388be3a3e01d916a9d0751843734e578d0e1a345354283853e087a002c00505064592728cdb51b4a07346e84e4197863d3c77681cd1fe937c607e92a097872f0c0da81bb1e71379e0e281c11c39370e3a787a49b4303ac0604d93a8960fca069c0d31c8136467768ff503ae390a6bdd48b016534ae79b8d7a9a1742042528de698ef31dc7414ca99a16364a63bce512d563c0262dc46508be42c25eac15102ae3ab25e1ced503823e1a494cdc32d691d7ec428fc887871cfc1e196ba85071d7c0cb828286b30d6412e93fc92272f0c75147b9aa92180c34146f99e0606fc82142838da61be423d94210da6001437c847b0b0205bc489910d0d9a171cab5848d292e1d7c3c682832336316ca0d9033033a49ac3dc49138e5a53443bc47b9800a525c3af81730b561e34b5d86830ea61d44aa48e8f18ed0a0e00286d30df2443436685c72ad6123423d858102de525c02e875f2afa1e3418e87b929be40cc0ce96bb2c2a1a0c3a88fb105051ee63de878d0da60f1499090330d051be63af819b0df116762ce96788df31d7c2ca87b90ed21d7c3c686d308fe1604a688121292e05cc2d5800526861b3437c819d24d6100448996bb03161a14356802d21a2086463b46f9800a4d0c1fa87b90ed21d7c88694970eea18a40ce85a92ac21e949b986f9053e087c200804112523a2c52949138ed217943208121305a244a494cda109f23642489cf852d7660bc4f547b98ebe))) (q (ReplayFast.packedGroup 6 0x1ce417e85c92f3648145fb85e70bd6569447789892846127c021841d0e6606a40ce81af0362194c7d581a517fe0b740308099062e1194142834d11f203140fe87ed040a324a1a6cbcf178a2f045e4888117950bf605c82af31c20bf4369847b2846169c3e5406180c2328217ecbf70086107491b8bf70bca179c39687bf14720164a8b8a3a855f0abc3d086d301720abc1f8878b0e9e15f418b90d107de0fa440985a713da124439586d105fa152c2a985510b8652e44f584ed2d76369c306834d140d0bf6368857d0e5613ac5ec82fd00b2113429a929a8e57014c4c34491a1a2041477e930c869b1d3c1f883170f1630348fa8efe855f067405c834d143a1b4cad287cb055e139c27080fb0e560b6416a80530aa612444148737071d124605c86d321a215f461184908e5703ec02986d32732504418b872b10510d360ce82af0da62874ad287cb0aa602e46178a2c855f067440986d3143a56943e58c5b18d60abc05c80fb00a60d32157d0f3017203ec02986d328220c5c18e80df240a0abc24c8c57127531ae8798c5b0da602e4409855518d61b4470d84e898d703ec18b831d01be0abc108802f09325a6c49d4c5b943a569405c8c2f0da61f2c50b4a1d8172204c3698c5b0aa217242e18a1d05ba39f42d44c5b902602e43698c5b0f961ed463593c905ba55d2635c6d31026316c3e587b52466531c2d44c5b81721b4cab28a1d0da20b74a6397010b5130ce2469872985f05b48f64c238e621d4c684434d8afe15f424883070e621d4c1a64c0d85be0b5c3134be98a3a59ea5eac5d1178706e485549dd8d124732409c6d3017211eca1185a710250b4e16982df0d05204ea3986d313ba56943e58813178613648224bc3a8e62774ad288130da61f2c0ce8e40947315fc20849dd90261b4c05c847b284628e44ee809121a205b49cc9527181a512a51cc6d3017211eca11848d0f961e343da8a39062e0b4c260868293bb204ca3986d30172277426b847b28461234260819d18ea486441494290d0527764ee8d9094ef1a24afe8a7493bb042423d805313b9204e36980b908f6508c24685530aaa204c3c586a907e20c5c6bb910890271b4c05c847b102656943e5816300aa04246e39205092228be39883868e571cac24848138aaa154c36980b908f6508c2468813062e28bc51cc78d2aca1ed44144a2f9026287618b8a1387ca101a4eec4d52e961242266c1d11c6d02e636980b90cd21ce433c9653099a1e843e589dd12761714b3d49dd833a133436987a10f9602e4b29873913ba1724bcd865293bb133436987a1017219e43e591b1035e16a424f81a90afa50842bf87732ca61dbc021803f0a6e154c0d289dd11a608ec5098c81178e32846078fd91926320c07681531b09284e030804308ca07f401f85e50bce35bc0ef8d8518d606ec6b1406183fa010c01f8c2f1aca054403049dd81721b4c2be942100aa06bc19c91ee927761cc2d448f98086119406087ed0ffa08146808c6b1972557461147bf88f61cb42bf801b0ef1133605c81a9099a067463c8ca3036a3152266c0b9099a25940d486d308f65084021803f2ca619c433c85370aa606940d79457093e33d46c58ca31862359c07882ad18b605446c24673b1e6544a329c7390e761cb4b8b86530b5113360ce84cc8ca719e439c87330cd2159c0d781b130e6135479d44cd8da602e4a68847f31d653142f2867123a61dd40d781b11a1e33746618c79186263d444040b9835202e2247c48f099a072c0e78e1c899b38bc0ea8ed4891f399479181c91ee5080e335867d0995031e2058459088502e60ce80c70ede1da410184cd0aaa154c2a7805501721b4c32985a9162a1e2c1f8945517d23ae4339956b01fa123a339cfe30ce6469cb6a467390163e3c855465380aa3ad4b22464d963a2c7c5948b1915d20dfe0bc8eba8407080c05c86d32ad603f41bf80c68407080c0d780c70eea1dbc2bf847f1c82208451685511f02014c04b864d07d25594845464d817212d687985a8840702e406381af036209746ce864d2902095c11d8ddf0eea05343b7857f08fe39dc72085511d2e19cc74d40b98406031c23f857f017212d402a850b012d12d610180b9018e06742bf88d306ff1dbc5098c748173080c25d86d3018e11fca1081af033a12d426087690eea1dbc12e825706fe1efc2aa85531efa194cb0d80b88f7f337c63d8c331a2233144ee88808ca755b40588f7c86ff031c3b786d30406097425d847f284206bc6cf85a7033a13043ba814d06fe194a363ca39145e528c0e08e148ca732a47208cef0aa228721bfc08d00fe1da426c84db09aa159c39a873d2ada02cca1892091b25080e10180c708fe1b4c3df865306fe154c98f437f835e031c3ba814d0f7e06c46ef819d0406127c3b786d31cee3904410855106fe23e47dd8dd31e9e3f9c363824b2b4e116c49d437f88fe1dbc72086530ed2371490c915106fe4682447d14b07d645523dfc0c7040606c404687bf0aa61554275848d09d2511436892852b691efe063819d0ede28b4063825704ba06c46ef819d035e080c3ba876f0afe39dc72085510f7e3a647dd8f4f1f2a632c74047bf9c82097444782570476023423f8dc50ce61314ada802f01be0b9490c899c8ce73a5c410814d14ee3dec0308f7684071a94063864d0ed21dbc2bf847f0406) (q (ReplayFast.packedGroup 6 0x10c23284591ac90a9e1fb8c5c808f011c153805300aa06a40ce8bee861f27ec512842313c50a9e15385a5061d0c4e59a8b6108462c92187c2a707d2011c2f383d1276e06542a582a70f42169c18780470bca1cb41f4857f0afa15a40ca837f06261cac51c9038862706542f383d1185e1934420430f808e0a9c1f48061061e4edc0ca430f91f22cd2153c19d21e606c4153857d008e53dc17ed7370b510a9e15383ab008e018417e98ad0ace1f2c2e18d8685fb0a9c023856907a201841f283e1102619ec39d819d08020f3a153c047054e19e42e18be8854f01841878b58808f18342d2860d06261d5c15383e505fa2cbc17e860d06261d5c28e82a71a7a15f41e185a30f1e011c5ad885394d22ad458f8bf916a9011e1f68259008d1d5e2e291c4854f15f42bf83c305fa0c4c3ab83d106160a9c188894b07da28cc4c08a37232628923abc60d09ca0fca306c60d07d20bf459782fd13620f0c2be857f06260c443ab82fd169215a417e83131796214a440d60109d9214e1e88ba9176229fc28c87452746242c444852d083a19945d7842316f21a7c284848d1275183630685c905fa18341898551187e0f442a58b5c8ed347a4afb460d87a20bf418991c516ba479c2a5cc5716910efe029805909d508d611a8036862701845ac82fd86260fa417e4313930e0bf42a5876506262c543c8960b23ae0efc904454b85fa0c4c58a87912f62152c3c8960b239e0efca29431385fa0fa4189454d8f86466a189c98705fa0f9417e83c30626559c18b431385fa01841e8856916da0f8430642fd85fa1d5c17e93b705fa1e34187851d0b8a33fc5f497850cea126cb9e876525bd0c3e03083d110a62cd217ec30f07e20c3c2d283130a9a0c3c1e1857d0f921a741e883ef0b4e06c4ac182fd2e4a47e46eb8769108331ac59647698ad20dfc3268a67134e2d345a58ab30b6e08161fd82048c9b0fec9c6864c86ff2bac57785af18110c4e2a6830f0afa15a43e483d107de2ce42d382fd062629cc55f8b53165209ac19181792c8d0c4e5868afd23be2c4a187c54d078615fc2be83d1061e0c4c18587688627153418783f309ca30341bf83d1269a24145df831286ff0f441bf8b832cc62c121bfcaf916a22e041bf430f8a9a0f0c2bf857d130e2ce41e889d716a62dc457d85b1062205e48b08a72861b0c3418780968f7f45bc9bf4769854e0c441f689cf130225048c989b886272be4577981d0eb6479c57a431186220c4c04b454d8a9a16940308b6f07a222045a7454d80c22cd41e8806116da15349a68bdb15ed1b068558fd70ba2429a2a6c06116dd0f0e3df8757078601845ac43c387860fa41e187bf0f1a153436087c711ae4714b9e83b90a96514cbfa85a88a9b0f0c3df80610ace153459a45678a3a1714ba08765078115361e187bf00c21da42b3876500c20f442b48b6d169e4a1c60f95a50b921b3445c8b251c721754246854d29311da6ab287be8acf16c45a743c38f7e4edc3df878d0afe01842b38a3b166a1b043e388d7238a29f42a585530e161c3c3b4865128e6234c1e18a2c8acf1efc28e85c517d219d4b9e949b0eca5914858819d1082159a51dc7bf0eae28ea53ed1c50a961a8468b83f2947701841e88852943b1014a34485395ee2db45a781790b621464c6447bf8f7e16944c387bf8f7e214c50e8a7d07d22cb459785af166e479c4f68b3314762c6253ec85307d21efc4298a1d14fa2d241e885b716a24d3448290d730c647645498b9d169929f63df8853143a0f445d290e523ce27b45b48a7d164d287659c83d107d22c0a429c7bf07a228745c38c5b0d3a1f2488c8c7516022dfc4298b8498eb30bc34e87c922320f44635caeb10a62cca62dcc0d1602598c5bf4c0d965a2baca368b36970f28743df83d1170e1a743e48c0d1692446462bcaf116ae214e35c8852981b1efc50e8b87181a30be34e87c922322bbc5a685b707f617e448b884b07de0fc45598c23a8f2299a606c7bf143a2e1c2be85af0f9215a42d383f105fa30240bc83fb1d7530265748fbf15e52e1e5c38b4917970f445d2d0e516b52e1e1e88b8715de30245a84b8787a227b48728b81271a2c9a5c0c3fb15f1287659c87bf0afe2e0434e87c913ae28725c0c7bf07a22c0e5ae8b7116a616c460f89ed165126b63cd89ad0f312a8e36196b909d129f62d786b91f8d28763618a1d0e1528ee8be91d8943b1dbc89092f693db476c3b789eb8d3e5d5a1d3c3a7012d261e2d18d689213190451047bf8f7e24241f48d6892131efc6b485a500c20f445b78d5511f32bdc5a78b59164a23be1fd938c9103598c57b47bf80c20f442b485a70f7e0f941f085a310272db4306cb3516de18345d28a7d15b216f4b309161154605cc9cb460da69a24148d98b4f0b5e183499b81b923c91efe2d185a700c22db43df8b8f170e2c0ca368b808f7f2d3c28c8b6f299a2bda306c5af0c19194e57b83f915351836943891726fd124635c875b12110d36347894485fb079c3a8869b008e536c7cd42af8d1e29aa041c6930105011e1f687510cca011c96e4205b14217e2062c5af0ba9018610287a100c102e669c8ca080c302e415780610189081605c82af00c219e43348043083a61cc102819d236216a2102c6d30f960316396857d0afe1cac81c406185fa4edc05c82af31c21b4c2bf810908f6) (ReplayFast.packedGroup 6 0xe541228caa829f450c0a74d599eee356464c4c0180a2012c6004f7d8bca17aca8183eb311535ae021846108c635aa1edc73300ae206c1be8f3a844b548c1ed400f809e010c01f87db0fba287c40e82251aba003c65d95a9179100560d880431afe118c0218d7f1aea30c400a8be69a871ccc1bd95271e75319e021841d29f930760218d43183a545463340e781ce2fc27bdc7a112753de663e8c87178e3e2465044b1898612c27bbc15b02b2320a61bc39519c1053e64c814f186d30f6027804d1879329e122823f194d3dbe36893ac8a27020403d85129edb0aa4a484f6ba46e63d45354f539706156482f4f4990825f6276dc4e10d861364b00870e9c67429c2e990a89c1750647054e2f8d36452a70dce1b205534e669c81c3037238ba705d1c10b9518363068e0b1c66072476d4e0b836e06d470544b989720e2279ec79117961bf43414f379e6e3cf47c88edc9e7f00b4011802b04ee4afa700c6951f5d0d8e3988e0106c5389676481bd1c493cf60df81b91d913cde7de8f0d036a3d8a6b0c45908c63582797d17524fa085c01a84309cb3396478681c91ec53cae2f3878f092e4ec278fc06100093c76a6497349e2755248bb821e9e2321bc75584ec9dcf1574a9f89829d8f090c18049f18cde27c2722c6c32c521c3a66cc24f04924012147d097201e41fc1478e44992f33647738ec69913322464b4f07867a049273cc56500b248e2711c5cd1f4d325e64b8e23029e39e277fce931dfe431c23290b297bb04345ee4e9388ce3c1a4efc9df2a8a3a4a77ac04d1de93a4e7da815302ae3a4a783c46108d242ea77fc46308d642d277ec46709fe483c7744ef38afe15f404b4ef18c82231236dc42d2889191632286da9db304f476c4eed84e6489a774c4670af13b9e2e785cd1f813b6613a86ab10de3aac3414ed5a12614f478a4ed382de160214dc1fb0d260a6a767d1d916cd2a9e96794ea8d7f1f2435f8aa69d8f42342e98fc49d8b0fe43b497de9d830bd453b4c5d98ba2a4a75cd8c7169d168634d85a09d5b14e429f8f129d371a1c7bc4e9980a601642a54e918a3614645954e8985ea2a3a18dc31b0e111aee2ef86bb12a908d6b88957f089e08d20f7c75103dd3a0634a8a609cef0bd45484e758d92112c32286209cd7555c22a4e698442503a732d087210a14ec7884e63846e503a730c7450e8e2aba45ac8b50c7112e6b45838e893b127424d84b9006d392684a8f190a7642621dbc323076d152609c85489c871d44a3f4bcb84f65eea5cfcc4b16b129d65cf90ed179524468f4891114e937566ea84a520151fd602587f48ceb19b433a87089a17342c8474e3d9c92472271cd8b92fb130266b291fa937730244dd8fd29c5735547a181d91d81313e63981b5189d37ae04d82cb1bd5388e6448c971d25387601d92fb1abd386e120824b204d2e1601c824b05262e1270cc043083a44c22ced2ff28e1048e091859c86a70a0c1a9821e95032b1c5404e15812a02446dd4e0d84b6085a704d67f2a1609843be4d019a023c1a6ffcc59039e2fc26f7cb4515da0f545584a3b94762cda6f3cd471f0a36a26b1cd631bcd36fe6df8d93039638620f7ce6903dd3666aa9827129c52e1607a8d9909f246624cec6d12a9217f44ce8b849bd7092c4184d63a06e358a6f3d0371fe137864f58f0b27c25cda6e2c1ed31bd267e4cb856b133d31ee63d8dc51fa12f0e5e18ff49ba711d496d4dc788ea5a4a6e2cc7b1e92073c71e4dbf839e364a6ddd1392bbd36b633686750e193676053954d046200da6ccc0f5049624b26cac107223d2e16a5e8b84981326ec6044d939cc63dbc0e48f1e97d72fac1c44d8d8c8653026c3c4e92c7213aa6c2c479298935de1fd8ae89adf0b4c2034cdf99be06e4c4c4cdf9ede070c71649bb99be3c2476881c71d951c160848705137535a63b5873e9acf21bcb104d658cde19dc386435985761a9c1ac4d639fea17347f64d55839a074c76f4d399e9e390c0e78fd69a231d9c0b095969a1303f48974d019a0206e40da8f1c9a033dac0df8ece99ff1c1c3e54cdf837206d478f4cc5836e06d47064cb989ce03ec37e8db2994b1e3c24b8dbb1091326e0808f9d138131ee63d8f6d036e398263dc1b9038638aa63acc9f1bfd31ae6e88c9b1b31316e7318f1f037a3f4a199c3332501315e29c845d0af130be3bf877b0ea25202616c47d17c5303621c8437012a54f2604cf4b03963ba25edc73707112f2e1fc9166975f288410d4ba98da2554a5d2c7630e7d286650c9852970f0cdc9cd4b85aa920bb2050c0a1013e22925c1c75327fd2dfe19b838a96f3056c6164ac78e8a1d0c3a38ac6840f081c1b442af8d2e0aba545c3fb07fa2a2a589c66f05d92c365aa8b2f08462c7a505ca0b30412c165318a6b08462982581cab324f62ab2580d8e913752bf6c588a7d865a0e84bd093489477298c1eb8aea9473212c3ea9578874f0ea41d349878e5e1dda377c6ef130d28de0258a258492524a4fdc273006d278e3c791c2930f1bec08189c092972acc1ec8a6691f349ec457865491af2d6c57883d51569220671f81d51dd11cae377872a90931a848d448418cda19d438748138d86142444091da8eaf0d241488a548e571bec341464da0123e1408d93da8c1b3b1c71181bd1e7d159e34b826b1091152e36184f2878703c40758de086ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39fc4e340bd8bd617a42d4851324a502b60218d2518362f4c6578d2f0a56355a037c0490cd21e8c2f2872d0eee179c0099213253a2fdc024819b0cf619a42f5819d0582622c69a8ddd030a107c025d1d70b510126021873b0bca19a43968049027a012c3d287711f260dbc0378c99181e3284643896718f901be024813d0cd21cb402587a50ee23e4c3998013127a382439c86710b4e06cc8a39421012a1cec61b89890cf60bb423793f90f860654021841d260a0f34112803f03fa1f6c3fd8bef06f601bc60a89e9015a3182037c0430bca0c4c3f98d05196617c46a5404b8092169c2f385e500261cb43d087771602484c33c804b1aa23a648de404b8092004c3d0813d0bd63fe40d884d900261cb43bb8bf719ea0a541318c31242608943998d5109a20ec46b08f3b00ae010c01f8ca72a3a1f6c3fd80bd28023152024c0130e721cec39680490366130c2d4971700962fdc92885c719fd012e39d872d0e725c5c009810300961dc42e387cb0da601bc0fe84d901ce3202037c67b0e760f341b88225008600fc33d8669057a37748a38caf17fa28dc697404b8e761cb439c971700261ddc909826309b20ec45f7404980260894021841d0bca179c39681b100922fdcc7083db24a226243838cff1c120a14025849f055a01bc633921731a22e22156c25f00b20acc6a195a480df07f4021803f083a4fe46b087db125a1fecba48bc1015a2f12025c7390e761cb42d485c72e2d01260d8806f0026089402182f10ee20a54024849f0096326462c8c6719422f1c23195a7055a6372025c49f0ee2010c20e87f71886601c15680d70b9e31c45ef896900964fe426a8c0481af010c6158d7918e6035c5f0404983621ce439d872d0b525c5c2e38048852b07f464080ed178d01263e586d30ee23e44021803f083a0f8414a951100aa012402b805913ca276c4c48d61196a01dc9e598ff09e25e5a178c0130bca179c396877724264a748ed872d0eee004c9098f7d19ea30c40d882250e721cec2d497172fda13649fc8d6119520bc4021803f00aa0df460191ef194e0eb408587db067e530a178c73b0e5a1ce4b8b84d917dd035e295850480df01bc0d980d70f42144206bc06f0366004c33880d705e227cc187810904be33fc38387c1080a0c72187c771061e47142108f9107ca46e45cf44218842010a4f9c01300de06cc06b82f1093e1dc461e81fd044a27cc084825f31c233fc1ed870709a21edc4c48a29063e358460e8285125a06e45e24c3d9eee010a4f9c01300de06cc06b82f10fef1dc433d873b1f2a1edc187c9eb0f950bc602187390e761794396830f0b525c5c2e38cff1f220a56601873309b23cea06bc06f0366004c2f285e70e5a1ddc9098bf7253a476c396877717ee010c39c873b0e66179418785a92e2e136479d8c031f2101be00984c31f0900562f28b0c8027004c021841d0cf219a400a951b29da16543b8806f31de0bc412f819b099633b4775813d0f92540418b9677058e363c5f8809b01ae1fdc50f80bf2bba0a548a042f1a9da546c2ca806f31de010c20e86790cf61794334819b09960b046768f93179a0a4c582406f8086107433c86691ef500560098043083a19e42f286690336132c586401380de097c2f285eb002a53b400981b3278604044f9873b06de63bc33d83cd29da1dc4a8d8043083a4ce499782f107620dec2408c8d09c637fc0e18bf085e31cec1b7867b079a35fc6e74013802a53b43b8806f04be010c20e86790cd263843d0893b03620f6c4c48ced00260bc49058c038cf61cec1bd83ce85e30584676951b044a19c433d873b050a3ccc1bd8c8d18065d6c27182f11015300e6b58043007e107424093f91bfa1f6c50f8c6c802763843b883db131235ac1128043007e004c61e87db143e300c6368285241531b602195432ab231b2676cd83178d300e12f867b0e760f941e7936b17dd0056037825f0cf61cec2f285eb002a370c1e68ced03664f0c1b788d713e704f43e4980880df27cc3b894e70cf61cec7c7951b1f320f340d9806f18063e4c09e91b520021f2a601d8ef2a3619ec33482bd1bba16942d387c3228e0496399872d1dce172a037cf8f0e721cec09289f31f3206cc0378bee97e32fc460185d318093e66a8d94e70cf61cec0d887a10f961edc7cac3cf1f230e841d64f8f93e61dc450494e71ad63e3c1be8a2919b632aa7c7c9f30ee219ec39d8dc3079a33b40d98f911f1e3e4e021841d0cd217ac12d931c9f23010c33d85e5236a03241878dce9f1f37742d38f858bca2c340214dc38086107433c85e50cd261cc5864a0983fa325407a8c8093e753b400ac67b0e7619a400a83cd19da370c1d088d6802b53b400a43ad8cf619a4a8883ac93b7010c2f289db13e6108c5044d619ac2010a7c0c19b029f132ca89400f87421cb43bb951f02ce35ac8ae8137029e00ac0074cdd808600fc3ed9223143e325462c95c3178d003e131867b0e760f3481a800f06f24ce479b400f8e760e3c7c08013206a19c43348bef26d61c3cc7580df058e003c66e4f81998608f466e4f7f990e05646924f779932303ca8a8c589bbb1cec1b7867b0cd20af499c4d7f9302256c1ea89ce8a23010c2888d7e99db010c6928c1b2a2a3192655c225008600fc8ab922311423264633922a884333b42108c14986f0de46ee4395986e) (q (ReplayFast.packedGroup 6 0xdb402185e50356169c33941ab8e5a003c3bc8009010a011c0d5822f8362067423d8043083a19e439c812f09b259ec17e41ab8bca179ca4b98ce810b010c20e86790cd20214004872d001e1de40d58047000a1f1cc3982258086179418941fd979228945f241ab801e06ac39680850ef2002402387a10f9606740d881fd0e7664441b6867b079e0fcc5db838683fb525c81c936b05ba284a0d5c72d001e02143bc87a10086107433c87390bca19a40ce81ab03fa223c112859f1275089639d87b7070d07f6396800f010a1de40d58043083a19e433481b1033a19c438687a10e7219ec39d836d057e0fcc15983c1127506ae3348671010a1c34396800f0c321de20cacd0319c21b7c6864085801e00243b78167033a02120b3c6710bca19a42f3991104ba1c3cc674085801e00243b780850bce17a4023982f029f035c095412f8e66160402e81631e7504ae0218ca31aea330c6188c791a1e091c056c95d2ab90216004876f08fe19c4334870f29a2011c2c0400f833a003a037c67b0cd20afc021841d0bca3daa007c009001e11ec024c0471da5003e004877500921dcc2f385e9008e60bc9fc81b1001e0f6c4c48043007e328c6ba8c3118f22f9c0a88c16801f00243ba87730ce219a438480430bca25946618d8b0be22d82004c00f032e0022007c00f00de4f5c39d92812a062ef4396877b0bca179c0428ef9045e2fdc258807f1602107c2d3867b0cd20af46ee8cc714a50216007806f27ae1cec9409503177a0024021841d0cf217943348f8080df0674004c00f27ae1cb43bd867b0e76179433485e7015a0f340048ef9045e2fdc258825704ba2c04160806f06d200562d39338801302b4004800f27ae1cb43bd808504c21c0c1ae94e508e60054095968319da010c6b58285025e326464a8c591926556404e840b0fda4ecc42d856b2b4504be1ee8875026647bc0dc95271919035e600881b19a9005600481ad002902166b5867b0e7602b4004800f1ab24f5c2f286690bd6035cc77812b058233b4c458369010a325464181ab18fa280464089271709021643a81b522ba0212095c1ad0011035e00780ad141235ac0048d5927ae010c20e867b0e76179433485eb1d5e06b4160988b06d20e5466e893313c225ac3179141068a481a056c1af0011021662485d31899002600793d70e5a1dec0428009096206ca004c00f27ae1cec9409503177a010c20e86790bca19a400480d7029d002600793d70e5a1decb41872d001e1dec9eb870305e61cec9409503177a18a46ac8285027a04bc0048c0f18ce320c1cd8c7c801335ac021803f03fa546443a80ad021e04ac3ff87fb103200241238c10801300243ed412f8bca179c56a8ad7158a2b6456d8749197d035e6b5800f27ae1cec9409503177a19ec3348a09057a0e5409780d712d632aa097cc99181e3164633812e81af2824007816710ea127c8a381b717e1021600793d70e5a1dec021867b0e7619a43d080851df208bc5fb84b104760974a1882bf052a065406b8c99181e316463394d508c604be4b1812e81af4f5c2f385e5045e2c0424f867b0cd23be412e8bf7057e1ceca18872d0ef6089406b82b38cf61cec1f9973b0f9508962e781bb18e10656007872d0ef64f5c39d943108420fcc3e59395173d0216396800f0ef61e849eb8043083a19e439c873b0cd224ecb8b81b11efa02142e38194810b003c39d836d1ab2010c33d866914120afc1ca822519da0acc64a8c6701090ace021841d02ce546443a80ad2a1e1294aae8ceb0ffe1fbc9fd42259412010c20e86790cd2132c6b585e5195627e44998a31144627845fc896a832b1c0c3e54167872a35ac021951910ea02b442a852b1a0e004eaae943d0589003e0098197001e004ca8f81ad044a06bc0b3877105e20e8417f87c3032a45745f785b705650bfe1d08013001e06b4a8f81af206a059c3b885e5061e2f34156867b0e760f3499c42b389b2313a0b3c013001e06b4a8f81af206a19ec39d83cd02ce19a4396877724261e945fb801b00de0bfc159813326710bfe02a805317dd0896009800f035a547c021867b0e76179411283cd206a0bfc3b8830f179a0ab41ad85a716190d6e5788a6907ae2d6a187c25f0e0e59fa17fc0132a3e40d433d873b079a003c0b386690e5a1ddc90987a517ee006c0378d5b026626c4159c97701fa47ba037c043007e34946328f7f17a632bc6728ccd08c60a4402785f2801f004c0cb806f0026547c02185e5001e1dc41598ced035e63bc81a82f12a123e2405642f1a06a010c2f28f78856701bc00ac043083a19e433484cb0029003e03782250cd21cb43d2800f002508960d78012815b32f42e98cba80df06b400940498086107439c87330bca1cb412d835b2329004e056806f0092004c0cd872d0e0e38240ce8224815b01bc3b880ad0092066c021841d0cf61794334819d05823e4c17f40ad8092004c0cd80430e7617942f3806f0ee202b409e87a10f923e4ca85836f179a169c2899321055a0c4ca8993bf1d1a0f4c58242ad808617945e98caf18a234ba056c06f0092004c0cd872d033a02b43838e09044b0dc481a40ad80260124037819d0ee2066c33d866905823e4c05689eb01cf19e42f585e90b523bac74c9252815b066c2f28bcd0cf619a416081fd0e761f2c05e849f015a377420f83c70806) (ReplayFast.packedGroup 6 0x54ea05ec74b068502e601d8c16815b00f451240858a16266a037c7492871017612990e0808714940c4401b8d2e1eaa007c74924e9002600789cb0011003e004800f28e6006c004800f27ae3be40489470803700246ca800f801e107c004801b02da47b400481a71c32068c33d873b0bca19a42f582c100864a0410e805d03fa4ce2021c67b0cd20b043b987751f2602f200dc00f0e76006c00481a32502069c70c804327ae540c037405d8e764a041ee8e19008610746728c1b195e2f4c903875719f9006e004816b23da002400d81a7001e107c0d181910ee219ec39d85e50cd20b047c98bcd06de0ab499c82550b4a1ccc4c28f3b024a3e5a00dc72d0eee00240d0808f223d003e0d48009803625c4004808500360174007873b032e06b405683691a3609648f780fb1de6595402e801b31ed02b6042805d00364574c7b4085810a01740568009104a169c00d805d001202143b7800f015a20942618707083e644481a8bbd0e760db409540ad8196169c065801b00ba003c00480850ede010c20e86790cd2132cc88873b06da19ec20f88c70172066c99c81a518ca321c60d8cfd195e34bc68f8cd901ae02b2065c05d0e76003c021801b322204ba042c05d0e5a006c3bc8bf7001202140299038810b0174396801b0ef2002423f98d3001e021439d928106d205a4906408580ba1cb400d877917ee634c00786690f4a0024021841d0cf20214a5884cb264e51640b180b98196066c6e7408580ba5504396801b0ef22fdc00786690f4a00242f385eb0bd202142bf81690b5260bc929814e810b0174396801b0ef2002423f98d3001e19a43d2873b061a38a4c7881ab22ba0e2a00dc01b0012003c3b987752a3e06b481a80bc80370e8402e825f001205bc3b98043083a19e42f286690e5a0214a5880e7027a11ec00d841111a6097c05c831e827b002402e825f0086107433c866929621dd43b986710e120c7a073c05d010a550400780d1206902f602185e51a6a362c5f38f89198502e612f839105e60c544dc895b1256249441d8980810b01740049541001e1dcc02185e52a2634d4618834b1985017602e800f0012010c20e867b0e7619a42f580bd09860a54160808501721dbc073833f25025dac1b4819719b64c7403f813323de13541bf8cd5027a33541bf8cdb052a010c01f85e7032a490c6708d0d179e33240b341958bce32045e398d102cf0a4c536413d808600fc643924319f9039e00480b90ede003c33d866900ba02f426182c10e7617942f5821d179a0ab40738197079a0052073c05d0b4e017405e84c3001e021400480b90ede17ac33d86690582179410e8bbd179a0ab499c895b083d02e600780850cf619a402e80bd09860b0439d85e50bd61cb43d2877931160da407381970171039e39d83690cd219ec1608bbd0082294a042c00f0cf619a402e80bd09860b0400487730eea021205ec05d001e010c20e873b017a039c757928081cf02f402e8e1900121dd407380d11f25039e0078043083a1cec757836e817b017470c85e50bd602f4068821c817b02f4334800f00ba19ec15e813d177a169c073413d8086107475740e78012039c3b786690ce21c34007805d1c3219ec39d819b079a04ae2f285e715764ce49128d2e81cf003c05e805d1c32010c20e872d0ef2540c7578bbd12b2066c09540bd8cf619a40079511057a00243b9872d0f4a017470c873b033602e61e693391a69017600480b908f6017400780bd032e059c49e895f2f322f8c8f7811317dd02f60048773001e010c39d85e50bd64a0405e813d03d102f6007873b00121dcc94080430e7217942f5872d0b5202f4073951303665c5c5de957b043a48540648dce817b16a4ab580bd21e6443205cc00900ba003c3b9876f008600fc20e86710bca19a42f58a090e1a54d40b3813d03fa065c18981ad106a089405c821d22960cfc66d81952486265c4db8423131d02e639d85e506d22f348ae82ad1bb21b7c05c42258086179458241fd827a010c39d85e50bd64a040f4c21d03d1059e004805d0ede010c20e800f0ee619ec33485eb02ce065c0d685a9058207f498e90f3292d07f639d867b0cd20b041e685e506d22f3499c82ac82cf003c39d800900ba1dcc94087390bca17ac2f4872d0b52059c10e821b242a3adc064949724a6373c2a9971682cf002402e800f0ee6010c39d812fa50201be2f281e880bb0174396812f0ef2547c0d6806e825f017400786690e5a1e940048775008619ec39d85e50cd217ac0cb83cd035a0b04c458369267232bc6728bd305222c1202ec16700121cb43bc805d08f619a4338870b001e19ec5f1812e835717ac2f485a924a606ca0b3c00f0012010c39d85e50eea4a04a8181e8825f0b04042cf9300dd017602e89650ce219a4387822480bb003c00480430e7617943ba928102ce07a2007c1af00121cb4007808508f6011c0978bf702121de4412870709860674a4b805d0b020c740b18fcc825f179c2f48009010a011cc17847b001e010c01f86710cf206ac3b7837f033a06c414a8261045e00143e39457093e525c02e8581025e0acc0a3816319ce311c6e7841301321fb406081fc8567010c20e87390e6617942f5872d19a64652117c1ab0f42002404287cb008e08ba130c009010a011c0d8819d08f6136409741ab8e5a003c3bc8f7d0e76))) (q (ReplayFast.packedGroup 6 0x872621c0f3187b13648294381986e410c61c816319f241640dd8f5d02364e04a238381070a153c499819b1bc603ac7528e1b20b240ec6f1803b209601444ab8c3d03c6488c407842f08be1164801905b2c2e412261ec1bb1eba07147298cf90ba216dc8298df111e646bc5b5846f1d4130e661b837b208530de0dc81c71eba55f482c495799f205640ab814b02a2415c81d8f031d4a231e089965506ee335c2a784128de7231c82c81bb0de5231e0ee84d909c6414c825805108b6066c0d681b11eba2084752903f0372410c1bd83852076386c70e46f383363d7221ac26322590b7e16f870a885b174c838431d8ba2173c83542df87ca10b48db94bb04ea231c105803501a20b7ca22963108690b7e8db82df07ca09d4463825902121bcc18e46db867a05f4799442d980603441f28275279e3f948b888c7236e096435687910cee05f40c0842d006e1bcc36d442d9fca4e6418e8137020a52c40d9842d12ad30c63a983e324760fd45e947c58d3a1f14bca4c2ba1ee22ac444983506963aa25c2cb39170a2d4a613cdd52019307e34a8ac70f2d30764dc89a91332270c4c84c1b82023db260bc0470ef930564b3832d29653046922895e85331a5c944965905311bb624286ed04ce5a9a607c49f083a56b42548483180b13cc61c84e898070cd47994c018d5656c25fed46526f64d44327945e97ef05a474e94428427084c1f64bf187e224f21b6c1af06d92fbe888937314d52f9e0bc85190b7a4d925f0c9910e9e2c6c3ae878517c22ba45f38b25127a1f2435f83d107de0fc45918aad14c22c642ef83230e9a145c3f1928f0d8647ac5904be7963235dc58f875d0b66614c48e8bdf17cb169458e4be196361d743d385a52e562c745468b0b163e0ff432a8b1917bf15ac44c4235ae22016411a4bd382e63aea5e7c5b707f60f545df8a15120a245c8774aa78b5e2a9a5e6c20914492f26135832307a6532a44cc8af0fae2264a7d85d9036a47425e3c6f1083d16e618886a104ea0f94b3582c104ba37ea28dc75d21ba16e428d914e93f709dc4fd4bc595de0f5c5334bc38d2e3a025c7d87515f52c5e5c78b1706322b925e0cbc31f0d2ef636184ee976f4d845484ba5a81e3a749a44b898ea6257c53e49bb8ea6257ca344261a5b64e6a0a7c9bb04c2053a5c1cb8316a52e165948d7d16c92e0e60f8b28961b469cc348036960b19a426791fc95b7065c94c4ad987f22a4a56bc3e11a8d2b561fe8a92958b5ea43a28b2c94af00dc73c8113067128a651490f6863305e43a2832307aa1e5c18c89050cc65dc251bc6b71d8128c61fe8a8c945322bc48e9852944f206c3bd4a25a44e17aa0f7c78b0d4607ba511c68b0d3229ba509c26d26a61c963928954941339947568ed4860b092c1828398940337c46c8412d825a22724fcc179223500260048eda93e700247a949e980123cfa4f2c0091e25278e0048e0a93c3002479e49db8012326a4cec0091339272e0048ca486a700241a949c1801235a24dbc0091add266e0048cb8932b00246884989801240a24c1c009303d25f6004984892e300245d248138012204a395c0090e5525ae00489e290930024424496780122e0a4b2c009295d258e00498b28ddf0024377464d80121932169c00905a5257e004959692bb00246bd4829801220a24acc0091b65251e0048d968f7300243dc493f8012295a15bc009056d0a8e00482a29267002486a49278012309a492c009291524860048d2091c70024892488f801254c243ac0092a0d215600489c0907700249d2483580122482412c009144d206e00489828fef00244be47ab801226523d2c009127d1e8e0048f2c8c3b002430e4757801260fa155c00905551cfe00493f289cb0024272473b8012580239cc00925bd1cce00496448e5b0024b17470f80125aea385c009233d1a0e00497508cf70024b0a4679801257fa33bc009289519ce00496d68ce30024899466980125992317c00923591856004960a8be7002463f45eb801234f2055c00901550b8600482e08243002409045e98012557a2f3c0092ad91796004958c86ab00241aa451180125132278c00927e11336004941a8967002468b44b18012516a237c00928a502ce00480b2822f002408b44218012454220fc0090d05104e004873e88231a24be9440384da49e21eec1431cf10f6e48290d7121a2354b8691a30c2a0fd473443c1a2de614a1d6c69f29410e6e2168d4e872b00249b843878e2a5ea21bfc66f0cee1c221b8c02f006a126c47f436f9d6a5c5a1aec4972da90d1634d870c86870cb41c54315922e1214be643139e8a3d1c2528db4861f16f44ee42ff96ce2a6cafc8b6085fb369477284a51dc10bc676684a51b450ba6594930116c90afe63a8e94857b0af4b5781c50382385a15ece6d1fdd0ace1269294855b34ac363952712523734678429d870a5ef420342959cee29920a7c9bb029e38ac7848eca84c3071c715425384a609840e981c703b6387a130c25319be3d2c0e78e3e84a7094c13084cd1e8509860dd81c51c4d094e66f8fd2845f0024aca422585d2101a0fec7310ef507a61fd8aea83570fd469c41a58d7a3b120d0ce3909d506561318e148313014c6ce416782e636fa0a7c1bb1aa904f62598dc6825f0a746e2412b8e923fca092c45b128d039e3a98fe881af1a2c47140cb8232) (q (ReplayFast.packedGroup 6 0x232424b86cd278a4df455c8ab72a2651aa2ebd33904e6235c55d80a515662af4344878f1cc22abca2e890b1112125c3669857083e4df43569512814b2af446b8aa9014a51b4bfc40a5957a398446b80a515765ea448291b31552175c994933a8baf029455e8e6111ae2aecbd489050f1a2aa499c86771506151e2d88914814b1f1c2c18aa9156a2abc05281791565029636687bd07ea45942d583ab14aa16a40528547266e22c48f49339149d151e569976314b5029624683f50b565594366878d050a1ab4068841f04ce2ac4559856b0a2e127c99b88ab116246cc444889723d222dc47d871b0e420cac19496e930ae4ed488591ab0a8e10742058c212e6a1fe43ff84f50f9a1fbc2eb8489268206f40524a558d9a1ef41fa91650b5655943a785a715664cdc45588b1111247a4621911114aa09ac47d951315621c6cc2b4a55a6e6296452a928317dd310e1e883f1149f0ecc9e8826b11e6293a61ec519090a4ad25cbc5af115a246c5cb858698733f7473381bd1e4d005e22f8611002e110a61bc15701e251425fbc1d3039a3c325d7cd771651276671d8e5f13b12e263a99299203659b41f0839f0f222e241d083e126f61e444b3811926920e7c3a9833525324aec337828112be1d641c584151de23a725c6cfbb1ec206ec83b4b798496093c371498d9c663f5a4abc7c923d5250e7eb8db11ee502ae0558534926747c4994482181fe0792408cfa11c9a06dc7aa480584d60fec1e98e348ffb2d24578979116b901263e4893d0d3a19249278607009247da23cd2f9262611e43b794868df3101473146cb8ea61e34ac991c507420cb4a3293510c9e12c4210838b17ee1602228d1e1046e434c365947504fa114495e929b02864e1a379cbaf1c191b663008a49131104c63618b8c801b0d7ca5e40078db2001c7d68131001a42f407c816503c904c60038fad03523a940038fad001a1b6485e8f03130a40ec81f93df0ff220140038fad001a3c0c36c8f5d039a416485e959f20ae58ec09846d9800e06447d646d581fe566a2c6c9332add15eeb2a915d09e3153c4b3442fa7d621b2050c77b21b657ea006c00d03223d72006c15f14f610bc634808f28e2414c0d18ea519f20dec81d81531ca603fc6f1809b01c200ec08781d120b254b400687ed27aa56a49ee849f20920a140d4903f0082555481890250ff6416c2788db8801b068c752842f0ffa0284006442f94f6394c0c8842e89c30aec4378eab1b3110be82181cf1eb90e0623e94c4845715ec40840a19abe0dec81d400d835240fa003c1dd000e208400680071e06077441090af038241640cb8ea5021a1be40ce903f0b2a10bc1c084d920a608ac62181b5009a255c67b8cf30b1a416c38884e124461f7c8ab97f30fda1ffc610833f0696400c12d80a12012085ca6b82852ac2127c49640a1867e2b2427c86d50db224b406080a1050a0f64456821f266e44445a8458d800e3c0c0ee8821215e070482c81971d4a04340ce903f085e136482986f30eea415cc05858d067e0d2c801880fa80600d4b1246f3885e077400390af1e06070482c84d920a6310c4ab94010ff6203c0f185d30eea415a270c24306f2409a217d03b03ba001c41090af07023c0c0e0905909b2414c11580af1886014c02689570de6378c0cb8595033a3a946f3903f27be1ffc3f7940922ae400c70d824f03d652f482d9625050a55648244381807600e475281931bc508ae22d813189c6412a003c381045641640dd81c71eba410c0cb837b2076415c82c85cf12ae13840ce903f000e00360cd8de2800f3a9401d905701d6078c098880f085e602c50f87fb20065554003800d16f2030482d849f270913867528943207508ae61c838120ae08ac2ae904b08ba01442708f5d032e3a944c685d320a6136472981c320860dec0ce903b207e0d1c61b803b248526361c090570456157482584e11eba065c752803b187211740288957131a488a61cc0f301ca414c26c8e52931b08ac2ac8cf9131a40ec70d824f2376416c4e0c5ff09e12636115855919f20df41bb90270486270482d44e1870208ac2ae904b0ab233e40dc904306f630dc2708ea5131a08ba270c1b71ca6415c27085d31879138682b895709c230f261bc3851c351386079803b263108ae115905309b20e0482b822b20a61384b2a8c37028a058481d8ea50076255c4b78e5301ca06dc0e18f5d20860e1470d915912870d1c0ce903e89c31174268904a8457595461b814502c20e0482b89570ba6119c61c802f006a08ac4b78e530386410c1c28e1b128508ae82b84670ba603cc0b0903b2caa3a9401d808b12ae33e427080df0da2138c82580510456250c12791bb20b617fc608422ba096014486982c720ae119c67c90271c361f74871881d0da608ac6ae8ea12006533c30085fd2aa64d44b834c39986e051404580551872410c0dc81c31eba394c05796392542566401b4c398702415c23385d3186e05140b0965512ae0e148138e1b009e250e07989431d4930de1c0905702363d740db81b91ca6410c26c90530ba60dec089803319f21444597980b0ea256d43bf438192ae33e40b18c3718720e04821903b2afa553ca968f5d00620474089838512ce06dc75290271c36394c0278c43007633e427384d909c61384829904b08b60f7c70e87ff207e557480182a32736) (ReplayFast.packedGroup 6 0x1ec35c875b125d015e02c80570d92189a03dcbcf145500a60ce893c804b00942ca817300fa01ec03f808106c200a401189b113523aec4cc402980464e2c3c9402582e6008c03e807b00fe02040ce802906c200949498792804b01540118059031615944d080251351062e01182b90ad2008c01384f51362175445b9883135100a601385a30b363a6428940258eba237a011c9d70052280c3e3807d00f60164012802300a601542cf87b10f6e062c0f28a0680971a4461e402993de275a013ca1b13ae012c0d089c700520c7c4e786a3004d0c7e4d88a1b13ae06844e383bf137e0c7c4d443bf8e8a266218fc9b11436275c0d089c7181626842e183be805326c4014808113720c7c4e78743137e26a42d18991086613e485b8423133126fe02b85af262a304c4d0875b234226fa18fc31f07e235b218fc07b00b2015c029807f063e001c7b78e7e9437012c4f7ca0300fa01ec029805503ca36444f78a2c9407100450d494985ea001a3c9c3fd12811aee02b80550685164e13486ba8343016402981a10b5613aa013d795004e00a4888875507e2169cb4a41a1a3ae012c02980592fb2125c0d086490c523072025c3bf12921e4c50187cb0096016402985932fb1286e19a9210941b16545034a03877e1ecc3db894900fa01ec0f2879300a601545038eeb00b2014c82349ef804a008c65b49d98b4a172a4a4ca0313b225244e3494f864606924a4c9b10f8627bc4eb85a7077e16ac03d805900ae014c03f86b5141a0c7c7b78e7f1c9e408c4c897d511d2435cc1291d930a60b344a791a1129128361f885a513221ad44d48485172e1a2c02c805310f6223425697d501760bcc78849ef89f2169c4c849d994060efc5238a330f961edc3d989ef00fa01ec029805503ca27624f7c05900a613e482389ee94070efc3e487c71406293402c8c3f148628cc6268a0d23ae016461f8a430d721d6c4f7981b0b86286a626c6b900b2014cbec8483092e4aac50d434387420d0a624d1a10b95311e1d0838a98870644c234c05a4c61e6a5f7c7c3271d2c0628e878f27352b4e2f989ec954b5d4c84c4a75ad6207140e08e1094b33f5c7b981bb2155282e9718e47038206d47af49e9862e54cc0034911a29a3012484c5d11c451fc6b6092f88a9712342a546858ea6496420945d78d5a09cc20f4207805a49641d382068b3f014c02c83bf317a144a2a5c6ad083d1506356841f04ee3bb2294c26b07ae24441d7436d86da0da20c1c74d2d9d01e646b85a312122af452c818316da417403c94ff0f961ad42a090f30b864f140cb8b69166e177c3ad8b810b6e1d349518b910a523afa2a0c90903062db403c94ff20ba37bc8828b3680f3060c2a592ff092e242452c8b6d20ba2c9c55e8323139e1e2499c878f0b8e1b3459b8079000a37bc28b856b0bae0dc42cf85251ba605144fd937d16c6108c39490b90a823c922ebc909166e4ce40c18b6d157a41742a580791bde15ac00285c725fe4e042ce82bd2d8e37c203ccb370d9a171c24b89cf0f1e147487993c52f0a065c03c8ba90ea2296c39c407996d21acc3a68b2716c6282c580862b084601e474d454b892e24240c18b6d20ba273c55e933907a21e3c2eb85c70d9a2cdca63874d0a9643ccad292e1206641bc0bf843d16d227ec15d86b326fa07dc5b1862b1d35152e48485d70b8e2cdc0c18b6d20ba37bc2da8005218a37ba0c1c90914b24ce43c78abd06461a143f881730306125c2d1850f0cd2037c54e83f722ce21344448b370e9a29d420e95ad30ae152c2e18dee93971af4c4a47f19212273c55e93390d4229643c7849713d2272c33485c7153a53fc203921b0fe129d64848a5926722af419189cf0f1e05cc0bf849712d619a44fd8a9d0a46106c1fb916714aa353c22791e929fe37bc552891f31291a1652a85d7a672242452c85a30f1e53fc24b868520ba2db42eb86690646486c54e84070b6e1fc40b98a750eba1d6c6f793c516d11fc62db86bd12122964191878921e637bc3ae9895166e29d448c874d0a2e15ac44b88f7193a322c7718d408d0b2424a7f8a590f124ce43c78497170216dc34285d70cd20c8c2038a9d214634ec35e85c31bde1d74c4a89192f662cda342c90929fe2e0424b93390f1e1f2c853840704e219cc3428b6d0f9653fc99c8b810b6e429c50c84070c522ea4a0687f116c5296657c89098bae0f5452c94ef1212295457b4a5ba06611346f887b09213296c2eb83d514b253bc34486d32672171c3668aeb25522434485887b111a222446b84f9181e2b4c9e289091bde4a0c5794ad395ea509c3148a211d19296652c8a5b8b464cea52cc4970bae0f5499c878f14b22bdc3348a5b151129662eb83d50e8e235c60592711bde24149e290d715ea16dc8ec45d7a6722af455480a515661e3c2eb84970cd22a0c52c97f914b7235c73085a3267649c48b7986294b3029455985d714ab171c8e247f98f8e23ca2ebc0a51566168c5578abd26764aa448290d715522af42eb97f915760feca3e88d68baf2af455d868911ae2abca2e890f0fae243443d85d7014a2acc3c7895b2672171c24b86cd0b464cec27c8c0f0ff24df413b88ff24a6353c5588a4f8b6a43fa3fcc68928ba242c4448ab730de4a0c314922526d22ac22ebcabb014a2acc3c78abd267209cc2eb8ab10b464cec7309271121a)))) (q (q (ReplayFast.packedGroup 6 0x259c09983f91696202c9c643f98a2a2e8ca668b0e8267082c35583f1092a06b424c813307f1149e1058495024e0fc43c584eb88461d249a4896703ee145499a449984e65aca24ac20b07e24dea064c02f0056032431343078e9249cc29642f784160fc410742c384ee126420f421186f24dda105c2f72ca2082c5e682f684170c1c17b82750db616941f386d307e21aac3c58ed9058650449cc8259026e2e6c04b8105021206cc0c08211041600dc24a896289434cdc2c584851631125621984170b9613aa108c3f11ada1d3c17b86db07ce1b4c183878b1db24e6409b941104ea1aac1618259012e04140d98173021203845cd81f705e6084416f85a522aa30349fe821b25d600d41fa89630a2a149c31884950bea12843b994b2892b1a2c343849516323aec5ba45f58d6a279c7a688ed11d21c543ad886921ae17d43d785bd23422eaa250c3f5050a18a43be8eff06f61bb434584a08ddb322470386ed30a631ac48b892d232218dc2c48b728ddb18a4abf85b716ed128613a84a10b6e2cbc2de8a7508462e8a250c6b530a631ac48d8917119221ec44691910dce5f542c484a112022cba318c51503ee1ad42d58c4930a6246c48b88c9111a46442c48b2d092a279c790939d2faa2e8a24ac68b0d0e2dca1fcc31f26890c1eb9582f684230bdc1f886ab066a08440fb893084230bdc601817304220b7c2d28b8484230bdc16f86db0b4a0f9c36983f10d561e2c10889632e560cd46018931033606041058ed9006e10cca08872d082e172ca1184ea85ef0bdc3748a570dd20bdc59c86e905ee0f9c2d38afb157e2ca45ae874d090a13e41838b6500d64adc1fc862930050c1e5ae83e7165213e434583230a32231454f8271268a1bb424a84990c62082c01b8307017616c466748c596ba0f9c59486b71456213c9a946e987e2291a183c3f11ada0f9c27c868b090a1aac5239347060e49f420e84a910f246cc2d890f6860f0bcc2c186290c961dbc374830711d6464487b85ab027e2c2a376c3e70da60fc4355813d24fa1c1461693468c630fc43558d6d22ea0b0c3b881ad1d150fe6315806a85ef18c42d286ed05ee169c1f383f9090a23121fccad916322a3458f851907f22c1a56cd7910d6a2cbc5478b9714565f4459846318b4a1bb417b83f10d56169c1f386b50f4e2b6431888c516122e5c3fe8b2e9613223443d868b095a1b9c05d82f3268d2c1e2d791290ca92b662d286ed05ee0f9c56c84f92f222cba56cc5a7118b5e4458c42f78b4e2c7417b83f10d560f9c35a868b169213e4255891b10f62234bea82f3268e02ec256863189064d12255c3fb28f90bde2d383e7163a0bdc27c8b4885ef2cb41f38b49220a2cec1f3868b15b22cb435586b5050a2acc4d189a715260c8c5838b4d2346246c48b891d10f6223442587d728f65f54c2691670c5218c431982f71696231420e84ab2a8616dc3f685d50ae61f7a583d3690c5216dc50c46ed8b4a2bbc5758c250dda169c1f386b5160e2bd43ad910315d12c1e9b486290c822ba451489c330791bb61f886ab0b4e0f9c35a8be1090a43dc95588ad160e1bb45158b08984b16bc5784bf18b4e2ba21f3c3e717e22d6260ec43312cd2f360cd8c02971316ac73c8b0a961b143404b439d8ea6257a0c5c18b1f6a3ecc2e68fb6841f0e74107937694af16945a943e797e20f9a526c5a71631194e5f08b2887cf4eac1f38b3507e21aac52385a7164a14642428b6f0b5e4e34be18653115a22bc1638271123a5a9c8ec82fe87cf2cd4b2885a7164a2dbc9c683f507cd291e3e18d6c9487057ca38495d81fa25723dfc7bf25c928cea66872707f64c22515c48509f255da512c3d704d60a62493c317000d0f0e1e18fa901da3742342c163124d045e08b971c8047008c34242078046081a2a0c0230a81286e0118b8892af008c4ab4a03804630c2228c02308a10b7e01182de93f7008c4fd49ff8046295a4f7c0231619275e0118a248b73008c2dc49cf80462f321b7c02306dd0dc601183708667008c19949c78046556a322c0230c8926fe0118ef2874f008c1d3464d80461932186c02306190c460118310860f008c18349b9804636a24dac02323d526c601192d69353008c9e34835804620d24d0c023136920de01188369333008c4ff4991804630924bbc02312ed260601192f692b7008c978473980461ce24a0c023258124be01194329257008c95d490980464a9247fc02325351d66011875891cf008c62943e380460f8a46fc0232035061e011818681cf008c07348158046499a021c0230085085601182148f63008c92b47938046494a35dc023221d189e011923e8b3f008c8c6459b80464752289c0232475124e01192308867008c913442d804648221dfc02323790d8601188e6863f008c8d3431d8046124a15cc02311fd00de0118036812f008c04b423380460f847fe41d5a0a241320d0d051209d062e18e842d20d9020693d84f9102901fe01191a126d2114c17382330ede157c2908e7a80fb3ea44848fa480f707547684057838238da02ac6b51d05014e2d998251d9d009e343984c804b5ed4624402380ae0094013807d00a60154a3889b1140e0fd44cc80230b4e16944c8938d135101660d4893c80af273c35d895b00ae008c01289b113020cd49cb8f33128224ac2db966080af015c35d802312b6) (q (ReplayFast.packedGroup 6 0x3844228097058a094465646878aaa3464028805f00e6117cae5468382c60e14689868303724e0463146838aa6071c6934635977609041278247199634b44e08cac82974fbc63140738bc2177c29b85551a32117c2214071847e090c67189911a59019e5dd857a80bf178c2ef807100be32140a881570296306467d8c4106fa457466593e70bc61774039405f80be348c0aa806680e70cfc1af807280bf017c620814900cd089e0cf8bd0814706346314073840232b2033c1a31831017e033805f00e2178c2f085df044e2fec039810b0236044c6318c190146054c3e78cfb103e0df41148cca80e701cc0388bbb0bc617842ef949d288e14dc2a78d1912ce110c439881d04521a0a113c07300e22eec2f085df01f2089ca4e94470a6e153c68c8967088621cc40e86350d07332c1be8cfb22ba054c60c422780e601c40a385e30bc2177c01981432a5e044c1638c1902a633ec1be8ccb044e209c42e84411a3211c421a8dba8c6b178c2ef82288c632cf42df8b5c8be3052401d804d08ba57b22f7cd930a6714cc0e881cd1c1d14ce71381d71d95103e3a787a1144d0e1e5ae83fd07f62a549cb8af086970e844f94325921a246c1c391ca86371474a4a881b0ac50b26352858a84ff0cbc501400381e6000a035c525006d006e1fd801a8097012c2d385830bda012c035827f16720b242d88add17622c443478318859353fc57d8179266e22bc48790eb16e109fe28486c3091a1a7c3c886830c2a5b14140827f0b9610cc14688132fb2266c386876307290a363c88615050209fc21994c9089a1574b9b8037035a066c78341f98a121b0c34f831b23b504ae0648a72813f0c2c138978a80d7027c035804b05be2bea04fc09f025602f204fc06b27162bea035cabf16de027c1d58b390bda2b84095921d03f22ec453f8a3500d507e65e48a728257169c02540bd8f9627a204fc0c907562ce404f8687157e0c645b8409f97721a3c58b406b8d0e1e5c4858839121a20ac19181fb04d64ee47c5986b069e18d431b8e8e80972ce405e809f0db60f9413a80c91652121428c806b0c52012c2f683351e6605cc0c096a5115a04acb5386a1046a2ed45dc409f813e2bea095c4230e9617b445688ab115e2324444890f273a14cc1a58c1e817f121c24487cc813f02f4035804b0e960a342f7812b120a027c064946316f5027e0958905111621e4035828d0be2012c0fc85ef007a0c8c05e82850e9617b42428325167214649c98ea9059214b425480ef069611ac20787db143e550c05f809f2c8d103e0648a4a851b04ac05e804b11860a349ce8b38864b0f5460f428d851a03245bd428d87aa445a095cb2923665cb459c40bd817a2ca2094c1fb127235f4465817310fa224409540bd96721a440258a7303f601bc5ae406b96522ce44e185bb1672012c31887870a32366c49b874b090a01ac07784f908ce45b446191b32d4a232c4488ea90592108c094809d119a20b495985dd0af2228c44d889d10d6287c05f81fb017a23c435487e3064a0a34222840f0f9a283c52291af12a10a368b688c30d0e0a32354d16d0af2228c46186870ec20a3635988e105125a8a05ec687051a02f447087608c632ce4594851900961d2c2428d9b138645b449b806b1196119c2e68891059218c445085bb0af118c607788850a050b2628c84231d520554296404b95962b0c56e804b0ad20b242d589c30f3a18a457292f515ce1d3c3e4877680972b0c56e85190bda2b84025893709ea18c4314901715ca2b9c34e86c30f921c22164cac315962b742f68ae1084612142b4856b15a21aa42e6901705922b9c314874f26d21ddc57187c90c562b92354c5ed15ba2b2c2b58ad1245e2b0c21185830f3a16a457287c9217d18c656e84f9158508861ca85152df2144a06bc0d712a62cd206bc0c9165a18c41109671165e0b3c5318a8f04d259c454786b70b4e2c642d880d684430fa431882210d522cc42d394a90d461d543db94bb2cfa4f6496d83948d53466c1f1463184422cc45968b39165e2934313c6b5090a28ac5cb45f587ea4b221f1c6d3062e001c167ce8914c508861108b3914c61b4c3e1854d062e25245474221965e2cb41f18a630c562ccc59685af0d6a1a1c2ee82cf123621ec417888d04422c64293c4f9090a2554bea828909590b3e9b08b9d151d0886314878b04420bd4547827b13e9088635486b50f1612344fa957f0f46099c1108a8f07fa0b3a1f1c5af0d0e17d447688e910d2435cc29982507ea149c1f18b2a8beb1ad4a3d86e316321aa453182f5091a1e8c547458b891a1e8a293ca6326ce2aba275d79d07f61da21a2c64906890fe647987c315f22bc41fc8aed2ece2bbc2d892f515d512662e496c6892b1474bc2802287f32bc447987c715ee13e457592a90ad6243c3eb8d2887e315ac57543e78a1e0e9a1cdd85130890bde3148bee84a716ac4d98b0a841710cc1cd87388267281c129952d0e7d03262d386e902662ca4105878b07ce1b4c3558967074204cc1f882f7065a12540d68499032e169c5f08433019225b4780413384161ba41f8934b02661254093878b167213ac5b2413387ce1ad43c2868b0d560fc41058495035a12642d2878b02662cb4597848509f24aac5cb888d0dce0bcc60080c904ce5dcc60e8b7c8267082c24a81972cda1ba42d2878b0a4e) (ReplayFast.packedGroup 6 0x62460c81a3018e321202ec00d0bc2177402e8d1d08f60584642816d01ea109c24f96130b0224f40c884b481eb017468e847b02c232140b68107012e08ec0a58c1908ca116407a8d2d1a32207c4e3958b224633ec0a18cac82c3017468e80c780ce031c620405d801a00fc0338c41009a017c2f085df0bba118421384a517a2017467d81a7190a03cc699876f1a5a093caf0405d8bc217740068461084e12945e8805d034e321202ec39901e617842ee800d08c2109c2528bd1007e10740338c41009a017c2ef86292bc2090c12682491996338c02e8cac8297068c642807180ce31040da807081d33474252806c818f06f40e08bfb09b2349a006c00d190a031c23084591a3a03a468c4101837a2fea074c067188206f426a8bfa818f00346428859007e01ca03bc5e10bbe1102039c0671882013402f81b5037a06fc6318bfb1a2610f467180f100ee092c11f8cfb06f2332a038c19718c501b60d68bd0801b217c01f8073001a348c295806d18310036433881d01ea218c3f6885910be00fc0338c41009a017c2f185e1018e3474acd80e1020a03e407f807719c62fec5e8807104960914ab8809b199633ec65682850f9a00340868c18818f05b4433881d01ea217c43588570bbe1774083847b012e2a1411d85370c72031c6968d19298a03a207ac5df08c6118423284591a4634746968d1902da041c1c080e9ab16332c8328cac80e721644018067188201cca008c1880e7217c01f806d80ce310402685e30bc2067c0c68bd118c6027408887cc80cf01b466580e902c20dec68980731a2a019c11d8243047e34b4671859b020a03ec0a58c8480cf03d460c803b00e63454074816100da332c02780671a46017c2f185e10bbe08a4413881d10ba040412d820119c608b468e84670fba03846b884411a3108b623a810907610806074810104b6178c2ef806d199608a43f280f5183200ec0398d1506f6344c02780671a46017cb1f8d1d08ea48041d88c8501fa052e0e18bfa8203178c2ef806d199608a440f912300e63454074816100ce348c2ee8cad03fe0a14080846708d6347469686bb04c6338c637829117a104062f185df00da332c11485dd01d203d44138877103a306401d80731a2a0584027805f0fba03844d486391a5903d6074806d1996178c2ef85dd02264574a1a833f195a08f49f4407381d201b466580731832044c07a823d286a32b2039c0671a46118c074837b1a2601b4665805f0bc6177c295807310ce216440e8803045208b411f82c7059a338c5fd80fb2542052a074c06d1996019c69185e30bbe33ec1208229103e1f9c0808c1901d234540c4c46300e503a667d806d199609042f185df0452207c89181011832050c656935b00ce348c413887701d2203c69641438bc617741a482008203019c6918cfb0bc6177c0368ccb048208a4413887701d234b45dd80f51a2a457436c937681eb178c2ef806d199608a43f2804f00ce348c02f803f08c61f4c0d181ad190a03ac5e840e98bbe1774127846b0c7101b61be8cfb00ce348c02f85df0bba01b4696824f08d6211a039c5e10bba14ac214406d86fa33ec1c18bbb0bc6177403682c507062eec3978101061203a4671806d04ae0df467d80671a46017c028845d0286347407a80731a2a1054a019377195a457401e8c1906925de20a1c0671a461174028805f08fa480464280f100e63454b6184152806127c25f8cad31aa2f42080c0e919c601b412b837d19f6019c691805f0bc2177c29b855b1a32014422e844310e621ac4229137067e457460c803b26ea58fc6428d1d08fa4802074c2db0286050435d8d1d063e156c28f8d19020203a40778bfb03122f4218fc06d06fa33ec1c18bbb0bc6177416242db80da0df467d83831776178c2ee82db058b104c4b385ff22ba32b460c83490402448c41f82c485b70e0c5dd872f023e0b6c08083099a3211cc51e42db97760b6c68e80f31242321216dc25708fa480464280eb01ca2f445fd82d92a9904060338d2308ba0144036837d19f6017c5dd85e30bba01cc68a887526ee32b48ae803d18321f6c1a48fa280e7019c691845d00a2017c2f085dd007e4fb403b884310b210a429583971aa63062036c37d19f6091c6568635023e2eec1258ce310ea34540f582db00da0e0c0338d2300e60c7c155407383d6095c47e821902ba192c2f085dd0d76025c68e8105020232145e885d3094a220a033cbbb02c6019c039846f19960df467d935b0c6a093c123824b0e5e047c6968cad19c611fca629155297a07ac43a83090bfa3bc48cb446f80e609041218cfb07331dd4696407388de0e642f185df00e6332c11487e5103e013c0338c1900761784ab78c63021e1f3c04e8bd1190a306401d816300be5a14019932d1a2a20f468e80f308c21f4a237c5e30bbe01cc6658229104e21742f0846e8733178c2ef8073199608a4413885d0bc20e64237c5370aaa111c68c43998bc6177c0398ccb0452207c0278067183200ec2f0835118c6043c3e7809d034e2f42039c37d070633ec3418c8500e62eec1cc872f12410e6602f8bbb0bbe1774542846f08ae0e6469688b5108501ce3418c8506fa33ec1c18067183200ec02f85e10bbe14dc2aa8d1900a201cc68a8459088621ac47287d280e7153c5dd847700e611bc69640738076058c039868710e6))) (q (ReplayFast.packedGroup 6 0x33a470d8ea32135031e69b876d103502beabe80f51ecd01ce02e8fc9015e422403998a3018e3d9a039c0af2112138c057908901ee425404d8fc900ba03944b7965500e503de05790892afa3d9c7e480c7836e138c72e40af9f9234dc02880c702c655f47b383931d6600ec0579063036e06e4aa7952d1cba41f4018802b023a104c5ff8007186e066422f901519d2426a057c0c72afa3d9c0578fc881eb39740db8fc8818f0174b2a909508ba3f24028805d01ca01ccc518f67015f06e408040739d6600ec7e4909502b201ccba7922300db418c123806c80e73f240ac822b03c501767e480e50a6e154c2ae909521120564028845d018e3acc01d80af20c601cc6f4805d186e40fc07a90c9185e5d3a036c06d202103d6759909508ba34dc24f80f52e9e12ec26284b7212203dc72e82e10fed03d60ac812d0ae9017684a845d00a23f240ac92550206136407a8e5d093e12ecaee90832e9e1fb4431805c8207495426c807681eb418c759803b212a1c14084909b049e1f749c888572e9e5cbcac885ed0da618f2039c0af018e154c2ae90891f9201cc92a84d91cba066c0db8f6680e73acc84a845d0a6e01ccba784c7185d01ce916810f00e502be057807301ea34dc40d80af018e3acc2a990950aba422422e80511f92056429b80e5021e48b4ba784c70ea615e4450876b0ea2426c60686f7202103d62a980f482030dec83e40af8aa602bc07ad2551f920dec26c80f4815f3f240638d3710361cc40d9837b023602bc07ad07d03863972057c595305a02bcb3383c72526037c33787f722422e7c00340e9a02226248ae40e581e6039405d9090818f156469b80c392ce457205dc4d91cb9028e0ae8d370482093c123902f213640442ff88248137119c268909080ef39747e49063000e34dc05d81b70ebe2a947b3811b2a9e425403b902f1bd60a14020809b211257bc2ae809102ba0a0c051809309ba4d6c22a95df2a92186c2fe841e814700d420b8967042d026e165824b02ae11743fa40779f92070c1c2907c80eb13640e6909880e7066c7b340719a6e03cc07880e5212240fc72e8071228e0a8415885e680e303cc261909080db418c69b82410496093c817903f213656fc43a406980a225bc2719088800342446f4816b020a2194000909b086a26a44c8908921064254252942f002f068c759400190ca21c441190911bd203bc1b08001202209240368071212a3acca9c8f19031a3d9c04e8069210611b484496550a6e0df400b902e80d31fbcad440018c5237a4848836104be01a4236800106be1bcc018943480d31fbc8488de901de0d840348477210612940394069a11218a469b8361090201a47598987127e18144b04069a12a42446f480ef007205541808ec7205e0de483e800b0fde37a403481cf050a61c472e4073ab4e002e0c88f66800321943f780ef1d66115c238846d212a420cba78155094a00042158781018617b4005828527da452c121902e80e32194077836108ae01b484a81552a721bdc78c804f06fa40ba036c45708e211dc844908308161294b844067821617fc20e8d37020a264484a846300da5d3c033906302d610d484485111e3214f491a406d8bfe096469b8113022a0464add82d905ae123a033c991212a056c1c88463021600ac01981eb083a096475989b92e9e52f410d82a90bda019c848806d093e1c12036d41f0855019e6f481eb043617b4a5e82852849017e28093ee80bb102c22c8424805f11f4285809680331b4c97f400d80ba031c642800d1a4601b40338c4102963064086805f009a178c2f085df034e2f440388d19088e21b43e7809d01d1003602e801917f603f40388d19005e2f440338c4102963064086805f001a345423a804d0bc617842ef84d91a4e14fc223886d10e61f3c40e809d0382318c0ec8c851be2344c0b682c705ce025cbf88cca803301c468c802f17a2019c620814b1832043402f805d001a345402685e30bc2177c04d80190f9e207443680730882031c6968075190a08a40b681071b0a332a038c00d1a2a583402e402f80ba003468a8ffb005e01c425f84750872579c353813d177604c415b963280e7117c03b407180ba003468a95e7050a040c0a58c1900ce31045dd862d195a01c440c87ff18420d2467d816f12ed01c60a58c190bc617740ff944f199644fc67d406d80ba019c620853b0a7a349c2688d1880bb017402fc03b007201b460c405d9a66019c620805d190a0704693805f0b2a06fc68980711a3a17842ef87b70b96138c29b8d1908b6111c42e807280e3017464280670202310202fcc6300ba321403381b5188101760068d1500ba348c23b8d1d00ce3104026805f0bc617840b6819118c604440d38bd1007203bc04e87cf0f9a1fa40388bfb01f2025c11d87db08b6569cc088d1880e3019c0e48c4080bb019c620805d190a01c4086811101463062038c05d190a01c407481a3183203d40338c41009a178c2f081a717a202743e78807027503d601d8039044e3062038c05d190a019c620807117f60724074c19118c501c60338c410a7603d4693405d9a3a119c0338c4100e2306402e81c11a4d017601d8067188206f40398bfb10ba017407440f580ce310429e80e989c6346202ec5e10bbe14f4221400d8bc21774006805d1a46118c0c48427183203a4006805d1a46) (q (ReplayFast.packedGroup 6 0x1e3426d80fd2b2212f44ae40018016000c00580011e3200ec72e80e30392004c6f4403b8322000478c8f67039a42640d3800b1bd203bc02e40119dd606ca005c00b1cba000478c80670ebd002e005803d212a010484c85cd2122004422e8072802300f484a800b008242642e6909101fa173c7e480011c923c640088eb3029200ec02680512e9e12ec9e0806d2b5a10243e983272111014601e90950016010484c85cd2122133c2e78fc90002392478c84d509b642242b28077088a10fc430860f0812420c25d891129d201d434d80511ecd01de0008f1900223acc0868149085d01b623a806c808300f484a804108ce017626c90908083002c01e84e3211213648489255032203e47b381a71bd2205c020800b007a42540088eb300023c64036810d029200ec026809d0fc20174204812480db08ec036816b012d017601d96372b81010601e80011e320044759814921065d3c252805e801700f484a809b211211740088eb300ba000478c81490076002c7e481b51ece1d7c0df907d087a001c0208bdc8017002c04d9089007a42540088eb300ba01dcba780011e3217c40e4806d130a397204dc05d00023c640088eb3007a425404d80772e9e56b425d909108ce131c6f4849f029215e40c8889d2bd23d9a04dc011007a01dcba790952b5a12ec848849f00e23f2203bc0011e320044759810d0292573202ec0011e3200f484a853d2112392402e8fc900023c642718e5d00cf0724005405d83ba00f484a80011e3214f48448e4909c61d7a020c23f049640bc1bc9062807b00f484880011e3201747e4875f036a06fc7b3907d087a001c020910d00ce000478c8fc9038201dc84c4067849a092c033909a80ef1544844845b0a6e3f2407980011e320044759814900762f72020c0011e323f240df907d0ebe06d47b3843d000e070484c80f300223acc0a4803b2542138c1739089205e116c11f83df0ffe308419f819b058e001c0008f1900223acc0a4803b009a34dc181929521360a14020825d133a087a033c77520c501760b6803d2122000478c80111d66052401d804d0322069c7b38de9039a072407790991cba50148f689852112001c831845b0496455c02e88090a6e04ea01ec03d1ece000478c81cd039202ec84c405180023c6469b84d9295a136c84c892503b241f201ec03d28e61364000875e807b42640008f19032207047e4401183460042009c18f1ecd00467e480011e32065c0da8f66800701447e44001800600045974003802201da000c01100023f24009909900ce000c84a801100023f240099099037655bc7b3400380023f240ac85690022004c84c803d2e9e01a4844845d0a72315c44d88a110d62214222843f08124f04001909080d3453486d93e1297e55fa01ed35122b9004669b803d002242242ad806901365d3c8ae81130ea60d543bd409b802642640008fc9007a42542e78b2e80d3004c84c80011f9200f484a85cf0a6e01a424f807109764242038c15901e63bf2034c069002300047e4803d212a056400990990b9e14dc22e8579113622744358a1f10c210fc8418409002201c4848847508623f2424f84bf1b4237a2038c537007a425422e80011f92056400990990b9e15e444d886b088a10fc204886121062284442800381e6000c28184ff0c66127cb5f909a80a303ac0388de8807b00f40008fc91a6e055c0a89063118e3aca01ec54f007a1554844805100023f2400990991a6e5d4c0e381bb20fa3d9c258843d06f6426c003906308be03c48ff403d9a6e00ec01e80e91d6501de0008fc900264264033c5d10b9e424484a847b2b9100060d18000802f4e5c4f4400180ce290c00980170016425475981550a6e424423390990b9a15e444e87fb143e228408796eb245a0cfc0d3974f1bd2028407793d50002550c24f8041290e3034301860680e713548444069ab5a4222033c1911ece004c84c81d12b3e397200bc15f028a0d447b380132132047c00b80f92a5e23cc6218b0a802f074472e4013802601cc83180771ece005c2a983932a9e3acc0a9940521120144abd909100ce017436a8de880cf418c120824b049e091c036902f207e426c80880672105017605c95d32105005e009801700ba37a40778a432121005e00b8de900bb069c009401780e6418c84a815b00ee3d9c009815f002e42242ae809b2bde59540858eb309a2424402e805f094a420c034806d0fc1017601c9063212a056cba7806909c601b4ad68e5d0fb6127cb0c401780ee3d9c04e803900e6418c84a815b0026057ca968d3700a2117402e8c4522ae1f743f687ff10ae550c0608285093e005c0618eb32e9e5574b759011067e4e1460694bd213617b481786110c71005e0399063212a056c22e803900a201748ab87ff00ee3d9c00993ef002d017603b8f67013a01cc831801302be092c12780a300da40fc84d805d0d764242039c37b20fa01cc72e8077039e3d9a03bc191002501ce53d801280bb420cba7929e80270174039801324aa01dcc51837b1ece41f426c81cf1cb901de039801324aa017469b80af2702066c2ca84d91bd225342e58077070a135c04388f327321bfc32640af9f9201cc00992551ece06dc05d40139f92039469b81632afa3d9c057839309c63accaa7952d211200c40158051018e418c0dc801320fa40441c2822f17fe) (ReplayFast.packedGroup 6 0x5601280590b56032400a85a50b4e172c06b802914d2299c535879d14c100a62d385a5001a2d540fd812e801b169c1f485a50d6a1e140648e5700522d2c590848509f22e5c43d888d095a5f541448293001a2292014c5a707d2169435a874f0bba00a448d88c910f622349b3943f0c524da45a68527164500a61699852802b016435a80c9004a395c2d589d9002a297c579874b03f600a448d985323b20fd440582d708a250344768629291100a602c802513b2005457980c914be23249b3862926d23a3200ac5ab0052169400a4029819221348f4891f095626bc5348b550496091200ac3fb01920cfcbce82a914d205e44549363002a4ca4530402580b20cfc2d580c90052028c105802529c20b5c2fc891710962bacbce8a62804b082c01480590b56032419f802529c20b5a012c0250416028c01485ab0e9e03243c585df0eb617e448c8917109627642108321051d00964ec833f01920884a5e820b014600a435180590b561d3c3c5802505ae177c3ad85f91232245c8c8884b05b21c9c19083230e664e6c5788aef0ab2189c2c3838b071e2ba424194db080e1b444f242d981920a3e7ff828e804b52f47218df700490b5e35a80c905b1088602c820b0d6a028c01485ab019245d4b91864104420b5c16ccaf509d629b216bc0c90bbe1d6c2fc8919122e3ffc425828f8b4a0aa2110c64b0f160c842d38160841716940648a7300522bec1058b5c814700a402c80c901460a3c5ae420b96a62f2459c40a38e9e16941fd8af110161a8c3c585cb15de1b440518627175e082c2468279083d00a602c833f005216ac3a780c90b4a0fa42d380d70b960b3411082d387ea0b3e19a8492859b2d745948b5321ee22b451586b10d6625e45b542218b4a035c2d39853122e46441108b1f21ee2d22110c3e930a6245c8c8891b111a1ad42d280d70b4e1a8c3a780c9044243dc27c97d51d720996abb84830f45088658e83350441016619f802915920164064833f005229bc5b785ab15ee4d5cbce91e9123e06562fc8b6712f21ac43d7405981920cfc0148a6f138a2dbc5b08ac915ee4d5cbce824b04c900a63a780c90f161a744a98059127a1f2401485a70b4a06bc0d885cb0d86011c009800912ae103ca5290f9140e353c20383392cde0652125c1fb0d261d2c13583d30646213c42688c9105620e4874924d30d6248c1a7846504963a3a165c5df0d722552163c5b10b6e2d4a162c6310b6a16dc5a340278c5645b44608026857f169457742b98192298a158c78521ae19743f142a998462bba14dc5a516a60cfc025428f94e62bec1e9832304d62ce4a658a568507169453342639d3e457448942618b922cea12dc0c914c909663a792ca8097012c5b2425782f216f445491f1094108b65a98b4b15662bbc5338b4f163a5e74116884e849f0c5c75c800682432e74599403186f630448b1822e805700c40158121057109261fd8179076d091e6a78036848b21a49b342438f321e6c38c871b0cb616141da409788fa041c04b4241815e001a0b3c3f9151101ee0b385ef00f638b20e1c1c30372388211fc2cf16690576362870d2c4238bc0ae423d8ee218820d0c1a11f5108ee0e08da2845b20ac46485dd04d60f4c8749367249a0a6c36b84a32f9d08ae272839c8453260c29a80f48237121408d422783f601ba10bc6d1014507fe37586f5083d04be5aa8b1f306a2d22080c10126a208044f89153065e0f34388864f30721e443ba8d47026a16e42c68a7c820308049bd832f267a1d4c3c88101032e0f241e694410bca19bc340828111be03d40654101a6f604040cb966c82034dec197931104024cf41978369042e07fc13d83c506fe04bc60d96b70c0201142d484e5020228b210bd37b032e4c3a0ffc32f03fe03ec9b58bcb22a508061008207875204d46a34201840e0804328970a840f143c5864201a6f62b6c19781690ea610b441e41ff84be2a820f5c109292106ae0d5894283c721fc27f41d182e60fd495741c98eb630a20ded89b2551010e0218394833f242c48c92d28333222c44490d712164b4a0cac535006d063e44f936b2a4e0b74350872c831b0cdcbc441898a6607640ed81d31c050586130843882bb199c589415b9d0a3d642958f5682af09c4160866b09c1054e74a8c9f1bf2070415f41518d3e132a0a5c25f2c79052623595b882873f2c7b48f1a82770c44bd7413196ca2d4c59c8fbf165104b6015803107b904961739520823b23a4372411ba3ba47c499f411984d60f5c2d88179222a28fc1da88af0e36243c5eb4115a22a24148d98a3e82274dfc48b884b0caa22bc519410d89ea34c2085c56b0eba16bc885851b112a197cbf5410387da0d140f682ab2c810406b2a9381036503de1f99339000103d62c882b881e75204b97871081df1d4c2f2935a81d71bf416940e987ea020a072c6c30165038e8a4827711fe0e2a063c523083501c62e9807081871e3c18d40bb8f1e125205cca5b21e500d601a8206815f0a545a140ab87f62f9a03ac4e700e9028e33d80aa81431cd42a0409d811a065202ec35700b901be348806e81370aec147407788422f6203ac0fb12b101ce3dc821e80db0c7441a4067b0ce07a202ec737128d01463b2883a8083010478a8f65039641ea020cbf71ec60764764403b89b62572009c0470ef5002e447936a8007))))) (q (q (q (ReplayFast.packedGroup 6 0x22b434c80c9001a2aa4037826b156e0b2c0148ab8802704740098128823b012400981a10192047457d938d07de0fd44fb9349281e2bdc313914a823b012400981a1004a1e2c08e8b4707de4e341cf83f5137504760248013034204742d888ef0f16259c28f89f716de1e745b286a3042e075208ec699090a202c9c685b123ba2a7c45688b10b2647a45b58a1326d21adc3148b6f138618fc5b24049802616943fe401383420094064878b0e9e1f0c47982410092003408e896707425e5400991630d4629f208ec0c9023901264fb804919a2003455b42418f8623cc1208049003e33440068acc84831f0c47980c9062e09020eac0230a421d62037c5192f8622ac44488ad11aa21ec2d787a70e921e74211806f2dd20a2c5fa89750d7e25ca073c6a301cd06860d08b29048a1464a668ae8834300949db8b1a80fb01f40d085cf03a909160128b1b001a0fa458f8aad04fe4edc59441ef8a26124c0b985f4810315ac2d680808263390c8cb410b9cae2b7c52e4053912a225c8c8891911b6197c61d40258b4a00945a482050b4e2c7c24283ef127a2d64029982916b9014e012820507de2cbc2d38b1f0e9e16945a487c30b764b2c8888b54804b169c2d2800d00a62acc2d68aaf0ad614dc5568b031f7e22b455b887b001a03245298aad0d3216945598485004a2aec27c84a9083a07ba029c9f7048a169c29b81310f86194c93d88af123a014c59a98251671014e93d91b3116e22bc48e85ad0ad63efc2ea84f916de2d843ae810b3036014c320843b0d621882098c3ef222209143c385a70ea603242d28131166a035c5318b3116322bac93d848504d622b4bb986b50d6e2ce45478405030504c61f79111048a16b42d385370b4a15ac125865302623efca7a8b6084970fbc88882450b5a169c29b825504962d8212ac7530a6e4b2c592824b800a4d42122c5a707de14dc2d28b2d163a15ac28b89f7169e53d45a98005048a44445a582f7126d09162d294f50f862d4a116cbc7058108a6366854a844f11344fd42219236247444687d72fa61754314971284175dcc5984205801a2ad20cac59712b5060e3e195a08253003455f411d862e5f8c003411b82c6257a077c497045103a62e18fc281471644077408381920fbc57e40218f1e1d4c2728c1128d1007e3a980210d9500560bc85b10a8e2414bd487190e364d3c2c4400d801a1f0c3a780c9003e028c00a82210b4a4d0c0748a66802b028c00f80150192020c5358bc91661020e051874f001a1f0c2d380c9304e4d0c2d583f50106298412c8a628147007c3a7800d0f86169c064811b014629ac5308a63259616acc13411b801a16943e1811b000e0324577854d12a63ae208dc0c90b4a2bbc2a68953062d028e00687c30b4e028c08d8ae88147007c00a800d0f86028c08dc3e926dd028e579822715d5007e00a800d0f86169c064833f014600a488885a507d2007c57b8aef14be2ba457a868d09f23c7c3c3848502ce1acc5f7826905ea18a4470811c803f00343e1911107a2169406483230236299c9db9827268629942d583f5003d046e2d285a7002a046c58c8bc91639046e00687c32222005409483d1064609ac08d412986461e2400687c322220fa42d2833f0192169c0148b4d165a4edc9a18b3b07ea060c42682a8802b00343e185a701920cfc5348b1f165e1a642d28b49002a2d54051802922222d645ab83e90bbe1acc578826b22d100562d28b49001a169c58f80c914d209540fd81291afa0fa40bc8af0801b16942d3820b032a0a3c11685bd001a2c7c5aa81fb306a2cba006c28f045a16f410286b5041606542758245051e081411685bd0d6a082c3468195002a0cfc125891b122e21ec4469191001a121427c92412faa12b4391828912a9003614781950416081411685bd001a2f82125c3e90b7a03248e5947d0e3e1c741fa94bb043a092cb958a3084971ad43468785090a13e46678b97052e22344aa900f050e5f52116c2050da6065414780c9067e2d2458e822d0496246ca3e972b15a9092e0ca8b4b019263e4464939d165908161058195051e092c5a489a713462d3c5a585b712a61afc57782051699092e1058195051e16f41258b61164a07ecc1a8b3484970a3c2de820b032a254c49e83d104ae0916575824515e5082e0ca828f019229ac2d28a67041629bc3e485a70495082e0648a6b14c6032453485b70f3a082a0cac28f01920cfc051819514de0a0c0648a690c4e082e2d38a60832b169c105979304160cfc051828f032a4eac34682bf01464eac35a85b70d4603242d28b1d09f200a45a6875b23b2015448d8265318d00a63518028832b0a3c2db833f014603241fd979d23d2247c255819484170a3c2de8583067e028c35180c905362c7c5978519100a082c5ab8029805256b4778429b851e16f42c1833f014617b414d8b35164a2f249c6820b07fa0bfa14dc28f0b7a1d3c35a862709d62f8458c8ae907d25cac19a8a3117a6144a147c0c9067e2d742d28b53058e2ce402580a316de169c166424b819229a45308a630b5e0962122c1fb306a2fc2110c5a51695016659e8b3b1686189c02c420b84162bc43138af684171ae43ad910301ad028e3e48649239e009202cc5a70ca500a63208625297a45d2012c0c9127a1f243248665249e011ca4b84771e5d005600a80250535) (q (ReplayFast.packedGroup 6 0x1d0c55542a98c56509c8c18bf2845b139409741938efa002c3bb40298d420cbc01486db04ea59b41f087910ea64dec1ca93490322064c4e78101083208b214dc7510c921df214bc12f03410a461fa8bda851f0cd41e4428ba67606ea144c225124d015e0eb8056850f5a144af80330cfa60c2141c4d9008909fe53a8c3884d314341f3406b87c22422008c78f00d6008a005c3a1001500360068010817b003405e4265801a53fa03cc00d00f102260068088814b0034052425b801a2e0212cc00d06b5095e0068a8a84ab003499c424b801a235a122c00d127509060068eea8477003482e40cb801a032a118c00d174d0896006925e842f00345d9420d801a2d8a105c00d139107be0068a70837700345934187801a27320c1c00d153904ce0068b92822f00345b44111801a2ec207ec00d173103ee0068af8819b00345b840c3801a2db204ec00d1759026600683f2809b003455e4043801a16a2020c00d0d5d00e60068b36806f2bb41f88af080171d9c01b800b13320e52005c78f008200dc00583b90b222592005c03700821d9c02683b90e66100416287670f1e01341bd805b018600dc02083bd0b460f94363914703f200e41dc89650b2e1dc469581170ee63224399837107760eac2c1861906f2290439586c330da107c04e925d229a002c34d808f08ae24a41e194a50086093406f809903de0a4477781111ea1030e0d48040809b26c401bc041006e01343c78767035206741b7814f0a3a2652026c00d006e0e943b3878f0ee6010408b83f30ee2206c0d4819d0b4606c42c8813309b2576c4b2833706ea033402680fb2eb61f2c3508d6513c65e2c06195ad06c5033600697cb030e1b3c3e5404d801a037c058896b030500de3b3878f0bca16443b3878f0bca16640068379074601041bd876706e61ccc3b8878f0bca148c1f98773022e013404795df1d2e033429289fb074a0a142d192db1b3e06a42cb8c890d8e34ac0fc8b9b01fa24a477f824d03de026401b81f505461ed4112404d8ece1e3c2f2837306f20e8c1df8457035216443b98c890ee2148c29289fb050a06740d886c71a56063c494824d03f2013401c81ef013200dc06f81f5056a03ba026c04f009a016c76b81bb1d8507e672881f9037608ea0fccdaf036a37020f7c0ed2451061e3c78271093a20a4175417b867a00da073cc9709aa2822020c0e70b8e039c3c78767030e0034073876702f601e428e859903de1e3c6ca8985124201043da94c683df166428e80e70ece1e3c08b81b31fb6265436340e7801a039c3e541878bca5d6a0c1c5c70f9505ee073800d0ece061c3e540e7801a05ec37e86f10f8e1e3c3b393a903de07e403c81830de21bf43c780e704160ddc47f820d09361cea106d3a90b2a396a105c78f0b3225920fcc335072a52341e48523134107be3c785e50b2e16642c8841f0f6226da0bdc00d074a07bc3e3878f0ece1dc46b28dad2cbe01e40bd820b06f2179420386c512fa19a41769147130a07e2105c7670f8e597c3c7820b130a060e79b881b0305082e1d2878f026647ec4058e5912420ddc399417b801a07bc3b88d652cbe01e40c887670f8e1dc46b2965f0f1e16642ca873f12ca17941ba91bf10163ef478681c120f5044602687eb022205ec40687df036a44ea104c24d0c7508162ca8c9683df07bc28783be83f314942cc980483df1f1c006850d0f95075652c8bc1038e074c7a741a1801a1f2a0c1c1830342071c0e98f4083433ef40dd8f62830741ec7b281b91f8904be1d0812f07d64d6a097c12f06ca08241d0832d0ea606b4b2681830efa3634b2a838a830706b41d0812f06ca346c1cf8bfd04121a8496a876f107a359c37881830f1e239c1554183801a032c2d4820312cd04be1d083eb26ed04ae0068b5a825300345a8411d866e5bc2086c5530d0903de0dc939e81cf1bc437e867a81af003451d40c98e1e1b1a042c00d171e2dc2041c00d01ed01be0068b4480b308c45bf4049801a01245d885b51741012600685b70b7e2e62014c1811e65007e34f86c3003d009635a810d0dc1007e8ed808503f1004e479801e801b004c3e1800c80270034ab28013004a096a006c013057200a400980c90b4a00345348a6714a616bc2d389f714c229bc06486270f3a29aa014c12b002700340148013004a16945978aaf165a035c5758b2b1672169c58c87c5090a2cd427c85c902f250dcb638a8e8053004c014800d155e27dc59a4029802600a435a868d0f0a16942d38b2d1632121431384f9172e21ec44696f72faa0a241054029965e004e2d3801300521a743e497950b4a00345594029802616945a7801300525e4c01280c90b4a012475c8b3b163a2bbc27c85a5001a2acc3c593b716a6016448d888d28f618a49b48b4d004e2d2c3519175042e083460e40598b4a4edc2558b528093004c0149793004a16945f28b3b15de4edc5a986b52faa23a486b84aa8053254c00980292e5603242d2800d163a288c5a48b4f16a62a4c55984f9058e08849b040298e9e169402440138b4a004c3a780290093100458a81828053004c4a98029034212140068b5d157e2dbcb958a1b09f250ec54f4029802614640128953005200343a787a7066a16941f481ef156201640414029804a169459e820507d24d2407385bd03ee04ba009c1a10092047400985192f86) (ReplayFast.packedGroup 6 0xf5eb1080c287a7523c06143cf8da64e62032c06501850f2646780c2878f479c06142258da608921e1d24901850f0692780c2877b199406143b7ab26030a1dad12101850ec68ce80c287472904061439da47a030a1ccd1db0185079e0f380c2872f47f406143958c92030a0d0c6d303410e4e32180c2871f1f1c06143838e06030a1c0c70101850df637e80c286ef1bec06143758dea030a1b9c6f101850dbe37580c286cb1b1406143638d86030a1b0c6a101850d7e34f80c286b71a6c06143578ca2030a18bc6d3062d0c2e18580c286ab1c1c06143518a1e030a1a7c50d01850d2e28480c280831b4c02043498e1a030a19dc711018505ee19d817a83af40f477d8e7103ae392a014d6f5005104761f0811c82270fec08942b1a72e286a0ecc48d0561029603c80a480af076402b42998d9a0a62015c78f005503d62cc80f4806b023401a406b830a01aa114c78d04510cf61fe89ca818f126c06343398b5a2f7a19bc69513f10c9e5c180cc85b3214c09542b18d3e204a061c0c3166908762de88bf30c5005e19a9769030a005a07fc19f0f060ac447b89050439030e0618b5905b22bdc19b80ff169e4bd40bc831902320c9c59240ff866e0b6457b80ff1686030c19c8b6f26ae04cc2728aba867303fc5a182d915ee030c2e285a3164a1a5427296c715765dbc54d433785b22bdc07f8b4301862d642d585b10b6e2d3c5b790f32b4a05cc1fa976314de56941fa956521e605cc06185a3164a17ec55d80bb08f2406216cc2d9153603fc5a18b5901861d14ab38b6f2ebe2d3c28c81c9173a2d9a16ccb5905b22d3c2d880c3250e245c9b08b6f01fe5df45a142d9b15603fe16c8b590b6a030c5b780ff169e4bd4592806d15ee05e418c8119064f5dd455d8a6f0d1e08545b040ff85b22d645b785b501fe01b457b85a316b215ac06187450f32243c3eb85d509ea242c44b8b250d2a171c24b956930665b1c1fa843b1536442c39097b681ff2d6416c80c316de15ac3a285a3164a49c4977890b16c22224c2b841d00da2bdc03c92f901fd0b665ac856b0b6a145c06187450f4e35cc3ae9315033e2d3c44b8545037e4c8c34a85a305b10c660bc831907aa0c8c32d8659076a47c4b40431f9c820dec5c6431d8ea21904b1996910cce188218dc19d20f50c462f588150a2a163a184c32d12ce0e8428a854907150a3614685ca860b471ca7c8b1a86030c0472d43038b460032180ce55068e054a17fc16925d10bde0cd973500850bd63a9946926a213c460842ed898200ea175cf1520f606fc7e242db80962d4a167c2af0f2907ee02681ef03f6083215bc5190eba15ac5534291856e1bba123cf8703963ce20abc2911a91041e58584971b0d00f601e810708f60efa01ec03d1dc501de06e8246807b0e84acf816d10421dcc8f680770eda011c1678083007a21bc3de403d807a020c132824b02ae21bc75585b70fe642ac2a884ec85b32c940dd89bd16510b4e01c806f29ea04aa03bc77300ee06a401e4105820e0b4a03bc3a100ed03fe1eb8a6e80ef1dcc03b959b020a001a03bc2f30eea2614acd808f020e03fc3b6837306f20b643c880771dc50b661e8825510de3aacbde8623080e1e343dd84211d0d0b5e00587a5305908468a5821085a7041407c8e4484f30f5c2b3401184f209f400842cd8da6068486542c1834259ec00042bf94da2ae41ec8116857337cc6628e2485571cbcb3d42078f5e605c8be8b1884031d440c9877b0c920682009c7c700250476103879107424dec9a4935128ca15ec23f811d0b0220540c089d681971a7c100879112ce4dec0cb881501950a662e484ee85070f04c22422b8f1e0e7c115426392820aaa122c7990f361c549684241898606ca11fc185008502960528ab2847b04941c54239a72e2a420ccc745033214c210ec7170cad070e0008f0d0f6e3c52078c0f10609056e5c592708267285448b83d5114e478c87741318b5e16cc099410d926623ea085c485318903de0c28c02815f16dc87a4087a3221f544d6406da7164c6c03693a1035210040369889066a0f3c3c694a9047a043411f808726624de407b915d274202bc18b81b10f661e34085975b0085042e337810b026212eca648c912992023c04693f726b208e2098c28302b620440e181cf1c61042e3a8813080db03dc05794a90f6616ac11e8401066a4de418b878d02e605f40c2824504820674a5d937b047e042c3a8806c82171004a5d821d04c60134559810b2ee9099e782812a848b45741a5965481ef02bca54823d08020cd49bc831701ee4e8499883cf07a2099c3378ac9007239845318a8f155e0a64b2d86b703ee2cc48c286292c6503de3d98401066a4de43c68197033a03da11fc767103503de9bd948d066a08fc2ae855911be4d644b28a2f1d3a03da11fd37b132a240ca5e80f792262aba057c401066a4de411f8401066a4de4a548ac9015e5d6cc6340af88020cd49bc8225173e52a42d58ac9308a243c3eb890b11121a243c6823d021a5dd40b993312b4a5f8c112874508021e344ca80af010e15ac07b93b5297a419c1a49012847b52a474f931b0f1a0cd44b2877100161ecc200946926f20e3ca5e83a305724e841e798890cde1a0425c96331cea08f49fb84d104890ae619a838f030205f411a819d2efd0ad65008e4082030f8408042ab8e8e))) (q (ReplayFast.packedGroup 6 0x60cc28e8523000a56cc0c941d3965e13e458c409d846202720e7c60d068e36da0e3c1a100010716203836506160a741cb4189ac3a015a06fc4050f1a1be421c89ba803f0d2c1cc83e703b2123400f83ad054245340a8401f86be0f4c00f400380060ab205fd73f0016125c2e386cd000a5c14c2585a32702022c00c883280c701b40318079092e171c06f8005017e0aac0c940df8b8e5b1cb9f878d0a3a158405c97850eca1ce205fd73f0016171cb6384970d9a0014b8296ff3096310cbc2838b02fe137472d80df046a023c0468e6a80c71394002970a80571a9c24b85c72e7e1d8c015800b2d8e5d6c36684e909de11cc0318fdb01ce0aec05f825d136605dc1c58359200d05de3c69655124205140d9808b2541042e35985df02f21a2c24284f9021622b443d888d12aa5f3cb7b97d50dc209b41378633106102961ea80a481c306a4000405780ae03820aac5910825054e0ce829e80f701ec072c14f02ee03e40a9959b03ca0684049815507061d8c1c9836f06ea062439a80e5038a159426f927e838b1cf439a925d08620d740214189b08e158402181a708f9055607c911f2b3605520bbc0f902a6566c88f81a107020556b7f838882a7054c7b98f23039a42aa0a9c24703a6529c7b9405f82aa017a088c6c7029e101c173834280af044402b8e0f038a3b7a03dc18900f500b6016806d034100b61f2802c81c3038462d402d84ea00b40c283730e16010a04fc30b013e106c1a29154826f127c021410987ca4a4a073d30305ba0f3a070c9d31101034ea2e890b111214ba01fc7b70341000e064803f0006390415a935107fe010c0ce8079000103262858507077d00fe23d803f0a160efa01fc003007e110c6c8403f86a20d3c1d3836300060e448b28d95056a0c7c6c883ff01ba0b9421e84cf0106117422c8457201236243ba8b88805b066c24a400380061e340d0817680071dcc005877102ee00fc001970b02120684179806d080a00b46ca80c901a61dcc3b8970b034201b42028d950192002c0ce86c700761ab402140d38d9a502c15d8fdb01a2536422040c984aa026414a8c4b01ce396a016cd9529ae00b480486c7080a301a001c03f02ee1d9c0058771034201b43668d9501a6000cb76804280071b3400186030191034e304831d0c165bf433684b4807f05dc3b9856509aa134c01f8767001606840368d950d8e1c3c3528042807f1dcc2b281772992112426a85610a421dc429b8d9501a60af413f846b007e0de41d2970b077e381c09b810901c232240a9824d0a564e420bbc351069e0efa0bad88705de05d2084c1a11b2a01b43c69569021231dc16b89288213042420284be82eb527c76e411180ae071c0ed8e04813b04442d8809c817f097453c40aba156073c7394025851223cc06686b5004a020c9cb8173173a061408b81290eb616f43d4891723224cdc01c4025851223cc06686b5004a045c5ce8236804b0a2447980cd004a02ac999825a8157353417a4025851223cc06683f5004a139c309402583de0a2447980cd030e082c1fa83ff01f600e4055812909ca468c48b884b0bbe1ad448d97cf04d61034012985b075e05dc0ba83290fa20b4c245402585121b440f785df07fe03ec47980cd0d6a0fd48d1891b2f9e120c446832d0d1a0f44273822b004a0b9c62340ab8bbe1ad48d1891b2f9e223413589170eb61a34165817901563aec273832b0652184c7a697d3017e116c17d81e2846f23cc01c90d3046e0c243c781290a3213aa184c43b019a03ec1fd89670a2a13ac272806f312a16fc3ae8919112e0c22275c0fb019a533409444e78c525192270c745308a4b0c9da44dd89e637c427442b1830a168c15844db86be162a029c75d0ad6014c8e840c3af8e030a036c6d300d9005e369801685831b4c160428d851a030a082c10501850a4614880c28027004c061426984d2030a14dc29b0185135e60480c28203040406140298052030a065c0cb0185098e13180c2845b08b406142898da60a22097c12f018513068af80c2803f007c061424f8da6093a25fc6d3283905760ae80c283ff07fc061415182a2030a09dc13b018512f652a80c281e703cc06140e581ca030a001c6d3000512e63fc80c286ff0dfc06141038206030a075c0eb0185084e10980c2817b1b4c05e409f813e030a25bc6d313d112d6369891089632b4c06144ad9e92030a255c6d3181d12a6c3680c289472ef406144a1960a030a1d6c3ad01850ab636982ac801300240614345868a030a24ec9e30185126e4f080c2892b5e0406144938b42030a240c675018511fe71e80c288fb378406144798da62a02238d485018511bebec80c288db1b4c2ce44679b5a030a231cd650185118642080c283b30764061445f8e56030a22ec96b0185116642480c288af5ebc061430d861a030a228d3bd018511364f680c2888f2a8c061444593d6030a221c6d32f3111063698be2887f26d406144398da6533a21ad449018510c678580c287db0fb4061442f8eae030a031c6d300c510b64c080c2885730fc0614429a9a6030a212d1cf018510864a080c288375f2c0614419925e030a20bd6c50185105661a80c2881f43ec061440b934a030a204d73701850fe6b9980c287e719c406143f18cd2030a1f7c62f01850fa68e280c287cf185406143df8be6030a1eed62b0185) (q (ReplayFast.packedGroup 6 0x2a140b1814e80d3358c03481a3255903160d08411018a0b34314856901921dfa003c06d0342074418b80bd07c6001c2d789dd25ce05cc14a88150375074603681d0837701b40dd81d1980605cc1878205167106ee2d881a107c660540d080bd07c6618c0a390e482ef0e3c016801a822b4b945b28395022a4c4c1329307157d045604293bb14e500b61638115005a05dc1e4808082ef245c8be808701a60f441fc8254822b2bec08c8a73061605e408683d104ca5cc422882e8821b05e408a8242810351b4c5d406780ce0fd4040939702e64624457890f048a0f449494081922e22fc043817307a20f2a033c27b06ca3e349bf80d3122e22fc1af8837010e05ccc27402d858e00b413d933303a24a62016d46d058e00b452f83c901022bd43ad974d01ad00b61f5830b2e62034c97a80671f19006e1c78b53025200b4577801b021900b61c78b53169205dc48b87d503762acc094827b253200b4533869728ba2cb20ddc1290e8e2f3c57790f124e2299c06983e507f105de2db91d9021b0f245a6401b8d722d241fd801b179e468c5338ab3122e11443ea97dc82170f24085975509b64e5c05f81290462034c0b9831482170f2408b80fb02160fec8d1410b922e212cbce40bf8256045ca3b812881032bd457780fb09222bc2031c1b925e5009e066812b0102009c35b975b080a060a013c081004e5d6c03785b5080a008c069868b01fa22f431480bf00c502060698027025604a40378081007103f6037856b007101fe2dd85b101f9009e03f851d004656943c680d321e64f1420280b90f2600e408b8b87004e083203fd5a501a655942e480fb021a01fc09581290216045a086c12901a6060c1fa868b04da1adc0959329021a1c9445640d3837605dc57480d31652078c0fa8a61163207fc58f98450232243c58e87d7004613945278b1a83eb07d40ffcaad03c6034c594817715d22c6418c8b1d163e008caf982a7121e2a343eb97672d8e2c6c2d590fe83eb1d4c0f1817703ea1cf458c83eb15d24dec09381ff163a05e458f82058d1261020ffcb1901a62ca44718b1b09c22c7a0fac0d309662ca20f1c0d3165205dc57484bd163e2c742d8811914c2078c54690d90a8e0a2c48284b325ca1fc459041e381a612e4594417781a62ca4036843481a706ec0f180d3163e2f0c5469863122e1f54a2e8b1881a705dc0699397079205cc0c281e303762c7c5e18b1d164616dcc3f41e381a60f9494980d301ee06ec6018173163e2c7410e8a8c82ef07d41028b1f0b6e06ec0ff80d3066a078cbb48a3102ed081606982b103e907fe3a28b1883eb06ec35a8b1d0b7a078c518820683c706ec0f18b210e861a2435a80d325262e741e898811645078e0dd80d303c60fd45189333155a1d1c9499397173a0f440c28b23163a1d6c2de8bec83c7078c58c4177837605dc84f41e383761ad406981e30b56075c2df8b1b163a06142cf8b0083c70a0c0dd41d78b7a605a069cae907f6034a07fc7450eba145c2d980fe81a7075c58d81e303fe07d40dd8b1905060cb41d0928d0ea20ef41ca829b083a305c2b4937b024e2f0c06941f583762ba40f181f483ff078c0eb8b1b037607fc2728b1f16421efc58e41ff83762ba40fac1331559078e2db8b1e83af16fc0dd8b1925ce1d743d689170faa246c4648ae90266075c0f18ac100f24d320f1cb190a6e06ec19683a1025e0fac94689bd073e4d245ba81f7231e18a45bb818b2e15075e0dd8b190eba1eb448b87d5178651720c5ce7526d216020c0c181050259720bbcaad1d4e06ea03ac37d00e9051e541818307b2294207ac393032503be077877a809f013c77a40ef83fe1df2073c4bb1ac503763c686cf099903664a684010b95029e33f827704e6307203ec47f0ede135a020c4670ede1182015c1a1085d008e2d1878f09ea1b342e384973066531c0eb942d25b24f14227802b30965e14011843d11fe08ba015c4f5097a171c36694c703ae1664292873d0e5e4f1400292d900da125cc19800b0326390c30f81db005602648a3804101de05dc1c5402b897a13d42e386cd298e075c24b98330e5e4f1400281930c3e149439e844f0f1e27ec2f4807d03ea1eac015407d89ea12f403685c70d9a531c0eb81db092e60cc225942d0e5e4f14002819301ce191c96c800b1c8656b407a821b014e037406c8dd7057619140d48147047613dc992801d09f2062c03e898f24c90076578801d1529076e2e3849730661cbc25e93c5000a064c96c800b1c86149439e844f0d9a531c3c7836d03b627ec1f5802b0bd1076e020988b03da3caa0ebc1d70e5e076a0ebc1e30b8e13d436694c73096075c398975b2e7e10f4102822f892e171cb3d8c43097a01b43c784f512e201e47948331038208bc78b86df1ce108be2e384bd2d8e02fa102c4f5097a01b42e386cd298e612c0cd8c432eb610f46ef973f0e62125cc1995ad032e367cb3d87a70f1e160c29b87651f860dec1c289df12e23a4c80f8079040a3ca42e088b319621f7c774804f2059075e0eb85c709ea08d4bc2903311fd075e0f182352e7e13d42e386cd298e612cbad843d07ea0c8425e806d032e05cc24b967b18861e3c002822f046e002c0b8807903ae1b7411d8af11cc24ae211bc4bd000a01b427a84f90516325a11ac78f0825078e3a984b303b713d42e384bd092e) (ReplayFast.packedGroup 6 0x9c55a8017091a009401383230e8e05e41d580172cc6007413c8b5d01ba29a2013c5b10219008e0319478803316ec2d88b3c802f010c0138017004e034c012801903422d7459c9845092e2434485888d1112008c5b582a9284e2d94314802f168e14742e18be9007e071c9898084805f611448787d709f2293a011cb3916ba4f1473a8b4725062d943a8802e8033006424b85c70d9a2bac597878f01a600943e083f500464f148798b3302fe0aa45988b01064214a45318ba926fa02e44fd402380321b342e387c107ea2bac4c98997165e008c06980250d122cac2da805f1cc22abc03c83231f5e595c50a8c05120e14a433088eb0ade15b40f0815b05665f5202fc019000a171c8b2800b15d61d4c3be86290d9a171c3e083f5165e008c3c780d3004a1a242028967151e1adc370815b11d61d0c51c8b310fe2298a00cc01900f2034c012868928ba243c3eb890d111a21ec464875300461b342e384ab22ca002c02f8d4f0175017e0128689000a1df4314916d0dc21acc35b805f149e2a545aa95f916ad017e59f8e431681006606980250f3e243c3eb890d111a21ec011868900322bc40b386b7146e1b342e386e114be12ac3148a21149e3a349e28aec8033034c012879f120a441c486888d10f6008c3c7806900325cfc2e3975b001611b41fa805f02e6612c879872f000a257c3be8d090d8d01a603483f52eb501a606980250f3e2414883890d111a21ec46480230d125cfc36685c7092e002c274805f02e6612c87983710e5e00143be86292b6645b4370864103b619847d78ab680bf1a2446e83b327a21984331826f2fc229da00bc06d0342005a013c0250d6a1a240138b2f03a6017c5958c3b181616cc1108e60804f009c02fc4e50a3a1e9c24b975f0b8600fe03c82c0804f034c3d382c5004a4aa448290d7121a2234c1191d9167a2d04a3d8629281a2eda012c027019a009402f85a3025200940378027019a04acc12891d0eba0ce401c402f8c8221447698776804b00bc01381a1004900be01380cd005e04a4095803f01a608ec345807f00d200e203fc3f5314e096a034c027019a16dc14286b50416061ca3e8b91015e286448d856908d615cc0f08629111a064c37387310ea60accbb4804d00f2253c07d403f805e168c094402f825600bc01380cd0226042407d402f804e03340c183fd00723aec017811302e6205407d402f804e03342de8a290226034c16f80fa804f1e9c3c6806d01f6009c0348129007200bc002812b007e05e42d880a1266e0134458832323d24d4c33b8182807f00bc00280ab009a01b407d81ef00d204ac01c81290f1a05e42d884f1266e51a445683a1143a30541fa882f11b2060a017c12b007e1b3c036802f017a01fc02687530f4e009c3c680fd0742259cb8580df080a5b1c50e811f02461a940c68a110c3a52747b88c7a807f01b407d802f017a01bc03481290b7601fc0268183044a0c5c1fb812b01fa4154820803f26a100be03f804d0f4e01b4013878d01a21ab41f5821512ce5c2c107839f149200bcb9a40bd80d204ac03f804d007204a403680fb02f216c499b88ad111a02840f7970b0c52262c24c8182814301b43d38027014e08a203fc7a700da009c055807f0d9a17242468229014204b4113855e80ff02ac03680fb064600e403481290f4e009c3c6807f0cee060c0bc973926a502ae03680fb03de00e40348129179204aa034c7a700da168c01340618b46034a02fc2d301a5015602a849f0342168c0308069064a223405e80c500be27747c38b2d0322039c956405f83423afc866849f02e6043c0648ff5034e37d407682cd00be0a0c1fa81cb1e7229ec05540ed9d7e433427a84bb08224ab40a440c983ba090481b40c5a19a06b40cb81a31bea3e1c7fa8935210205643f68411196211ac2bb81b9050502f603480610b46015405e8b2b165a27744d9817316661d6c60987431cc22cc4495946d15d502f60d0856900d2168c02a86890e8a51741418c13121e1d6c3eb85d50bb202f44ee80c1967626cc5a640bd87ea2f52034c1a100c200042d1868916a62ce428c8745308a4a1cbba848d121622e40b9888900d215a42ec853103ba049c0d980d1099212dc3d1808480d3168c5a98b39308a24148d990df0912121c32f928711d62344344977513aa015424f81a1219a15c42b98069035a068c6fa8ff5210225a4370824d0dcd01a60d090cd0ae615c45a389d513a2127c75f92ad021e12ec26382cd263e37d427e8b6b01821fb442d87d10fbe568c11186330c2d018602a81a11b12127c0d881a9035e06746fa8ff51d7e3e1c28281b903aa06dc1418e73168e0bb4030903680ab02f429b8689093e068403482cd018a12ec26190cd133e42fc6fa856b0ade15b459c85f718161d74c1480550e86121c07682932c5a221a062c569017a175445c88b7250e435cc118b38817b168c5a989bd165901a603481a1093e02f427a90cd1ac615ac0d381a3032237d475f805f1f0d02f60348569017a2ce4bd1875d1132247205ec4fb09fa13d403481a11d221234344874525ce611494384e113aa242c48288eb111246ccc2b8587083a197c06286d1288a034405e40c5b16e3b4c83b8b791d1d01a60d08e91091a1a245958b470e8a0a0c943977503920fd445c88eb02e62d043648e75018a13d427480690b02)))) (q (q (ReplayFast.packedGroup 6 0x451c01b8313003a072c17e40379a0200dc01f81b905e100fe0a184a51b5500de0df81b51b79009600f80031dc64434a4b836300260df41aa80250b96506403a849d092e1a144ed846f17960bfc4db800d033a281a012c00306aa0df400f8ee3292e004c3b2803d006e063c25184710d8e009405b403d86c61dbc3b2816303160a1a01bc07b00ae062416a86730085007e001910d292e004c1a5844d005e12c4218839d003e080c83a818f0336039200fc4770b02058c00f402f8006004c9e6401f802e000c009844d091a525c88683630936007c5ed93cd07bd007e001835f136e101c39b8bea803b3f2c6e584a51f9d003e88694970006004c00b8049001e034c22685a30b9610c483a839d07be063c0ab400f893e010c00b94970006003c1ad83ed093e0ef46d392d5003a11dc2c0816325b6004c0248ee306c61e3c20f89670f1e000c03c82a500e60fc4151840706060baa00ec00306c61e4400e83ef15ae552420f400f893e000c2b4820d08461a44007804307de0ac403781fb0a2e0c1a007c0170ad203ec00180130f12033403785170eba003c39481f706420c8c1b6804c802f1dcc00180170eea007c1bf833b221a00dc240802e806f052cb79402f83ce0e8422c8082803f05bc41e401782de20f400f800302de00f43ba833b0902097c0098197033606740a8800d221a034c9748107002d004e00983b6803f05bcad54013800612f43c683f5080210141c783e9002616ac00f80d3005e000c1f485ab0026108425e80fb15de2aa45768af304c6492c6158aea805f034c0178179060a22c48f48037009a100c0c14037890a029419b402f82523174559402983b2010a013c003004e010c1af8791073a0f7c2c5954d08f9009e00184350b95009600186c700ae1e441e283e70085008e4a58128803b1e44001801d071e172c2588042803b000c3c880d90033102c0214017a17e37d425290ca802b000c1ca83ed06b60d8c26081eb0925001e0018029066a0b7c11f8f32800b14645834003800a01b40d080170b46005400380050006005c0128a671566093c878890d11922e745a6943f05922d2a00ac003000a01b400b85a307c2001c94981a1049d001e002806d002e0b7c0d0811c800b005c2d18005000600940038015122e1f54562401580062d4cc29917b234616ac3ae80c0800f00140018b5307f6001a002c019004a000c00a8b2d0e8a1e3400380170cee2d245338bc5308a242c482890f2d8e101444491070fae172459d80050736138452798570046049c27a841d15664decb85958f28de17f46194019804a000c00a8b2d0e8a001c00b868915261adc136801914ce631cbbb8a25121a07dc8c286290d9a5bf45a583f70c563fac5a64019800e000c00a8a9304da00943c680170d125dbc5598019000a1b34053854a8033000c00b82151696177435680d115261adc0128b2d0e8a1a243c18b49308a243448588a51112120c00c84f509961074a64985704c2330200cc025308a2434446800315261adc344970d0dc100562d18016800f005cc3d8003800600545788019004a005c16f80070d6a1a242de801d21ca075c4ee83d107ea05cc147401d9cc22abc53183d92cc21c4c547875b024100660128007003220540b9830e803300940038003167a4b9c597400780da2d74001c0150b62000c32f86b50d66001c00c8afb15ea24148d9858711b6145457685c91355001e00186b30d6a00940368007173a2daa001c5b1004a160c00b8689000601b400380550b16172c2628d4f003a05cc3ec97751671007600b802500da001c2c584c90f2219dc13d82c9253214d423c804b02f6241499590d707ea4dfa001c0030b62009400a801700321234482890f21ae1f5c2ed85d909ea15a400e86ad15d600dc1028173004e2bec3c686cd2066172416185d713fd009e2d8808130c6114c8698a88803b16c40018019121e1f5c2ec8569003a06849a88082803b005452f85b10006006448787d70bb613d42ec890d105e005c24680370532569406a83f505a2101454440038b62009400a8017093e1a240ee81df03c2000c27a84fb0ba600744bd897f0032009c246890d1216241444688892366435c01f8afb15d6146486f82050a5a14c42438173037206d420e804514be017c3ff9537067e00bc041405f90ca455c21382f90c6e1b8a017c12704aa026401781c3036600142a98fdb053101160688045045100be12a809920f2325a00ec025002e01b4003802f0592007448290d7167200fe18781b926fd000e0f081df0b6200942c180170d12000c036800700aa0b242e58537005e0074486890f111a1f5c37086e70baa18a4235824d26d212bc4cb9390805f0094003827b00da005c16485b1040a4a1c0b981b9122e4a649bf804a800707742d88025002a005c3448019121a2414487888d2366435c3eb86e10baa18a42b4802f266e00dc0b981b926d24dfc7468afb0d4a1d44ad285c90efa536c1bd8002805f00545754027804a1d145754019802a0064012401d804a4b945984019b08a2baa00ac017091a00940bc830f0032081400a811916722a3c06e8a62803300940bc830f07562cbc5ae86cd003229a412c91612ec616ac1fa87c0803300940bc801d061e2d74366878d165e005c24684cd04522a5400c89053089006648a80a70031007601283ab014a) (q (ReplayFast.packedGroup 6 0xac0018057072a013c314836b083a1dbc1c08375009261bc0698027091a132c067842c8057000c0088393072a1dbc015808500f60224045c11301f5022619680110ee2000c2d78393072a02245af8fdf16610226314980103ee0db2042c12916962d341ed92e480f7000c015877106ae0e541978ad707c20da40cb96688057000c1c983950c5201ec0158007010a085c106804d022e02fc07d874b0eb6245c19188f5007102160018007002216bc0bb808523b2245c3ea808725ca0294579408596be2ae457a834d153100ae00885af00560abc5638795120a435c8ec8b5f15724ee4536407b8006006c0948b4b15662a4c347894515de001c9dc8a66805708340f7804d13fa02fa013c02700560504074402b8006009c049813701a600ac0b5815f00e20a6ca6493f70ac501c600181a7081100ae09b80d3004e0044042802b00cb000c1a5835f03ce07641e080090aba532417b8a2c8057000c013813701a600ac032829b2dba029a015c003013e009c008813701a612341a5853701160d8c02b807b09da00ac016800301a60d2c1af8363016601a469f8d4500e2323a015c00306be1e4401580b280f7000c0138011026e034c042848d06960d7c045809106c615742718a07033a065c17b817502e253241d48345093601ea042c00306960d7c1b18431073a200409f85e9016227bc0f881f3248d009e0138043004e034c04280030ea20e540c940278b46009c048800306960d7c008836300ba105c1ce88010e5a0d12013c0030022015c013835f0b16168c016809e804f009c04480430006002c14d408981a6021600880738092015c34a945d1216222402c9283009d009e001809100e602e4314801103ce0e4c01383a503fa02140218089035e0fc405d9755013102ee0fe805718be013a042c00301120fc405d8085000102ee13d823f0799009e001835f0cee162c1a58399091a02141708e7d004e3c740d3925481730e943bf40738006079c1b183ed077a0e5424984290efe04f41348072816f13942e1978f140a01e47e240b58cfe09f40f684331311009e24680271cf902be56382ce8027004c08a402d802600b204ec013013900ae009802a815b004c08840ab80260802054c0130519029e00982da8143004c14b409f80262d4a042c0130109026e00982c68097004c025408180260b1203fc01304a501ee009826480eb004c193406d80262e52034c0131015018e009908a80bf004c203405d8026172a02dc01315f501660098b4680af004c066405580262afa028c01314e5013e0098b648093004c59c40458026000c51681c503550106009802d002100fe00183650942027a01ec01314be2f3c539402f80262a7a012c51530de4aa4314890b1bb65c12008c003004a004c5ae801107f60e1c0c28af08023004c0958011156a1d1c5ae802f165e00fc01e80f70b462f0c16c95f9234a2d5a01fc01316ba00bc001875b07922d5a01ec01300222ad45788323049604ac3a394b716b900462728013165e00bcb8d8af116ba0fec3c7812b00060d941628967045a0f24291825916ae00442fc83f3122e00f4069402f8026010455a8a9516ba04ac0178003056208b401f8af08083004c54a8b5d00822cf419e89170faa212c1fe812b005e4d7c57880f721e229a2020c02f09ca004c5ae8a9507fa04ac0178ab500822bc413685a31c02034a020d75f005d00feaa58a68807b1f543cf403b872a1d441e08b01002f005c3bc403786c20d8c1e183b1085a04ea017c0030049009e8a69872804b00bc013802516922bc41fd8179167a0924be48ab5115204bc12c402f965e0094095802f0076001c13380368077092c01bd0e5169100be0178b490a325334578402f800e17ac40a851502e62d243a28a692ef64eba012cb5d0027000c1f485c90025007e7ac904103723e9a00ec00d03ce00bc205400d8ede005c001801306c6525c8868ee3003e00940068037003a01ec02b92a100760d141eb8463088e5a1c17f914b033a08fc1b38255058a0baa01dc003002601ec02b92a1099e2f6c22f82e3071900de0068003221a525c3b2816320ea046c01e88d31f3d0076006801f00064434a4b83630eca005c00e84771eb65c94b4995ad06ee10542798125244200ea00ec00d003e000c7718017077a007423d83770b0205a401b80430d8e1e3c01d4037806e09fc0ce8301073e544a01bcdf100760b9c910401d80060ef40068025003e034c771910d292e0d8c3b7801707ae0f740208349088e451cc5b866b05fe377c6cf814d008600749508599030a054c0ce82e706a609546138dc9009e342c04d80ad03823c3a00ecddf0006111c00983711252282c69581f908aa183c00e80371dee11a4162805b24c900de1898fdd039a0bf200ec4a508ca3bdca558208801b009400f80031dc64434a4b836300261dbc3b280170b96506424b8685006e0ef400e803f07ae003417f8051085611bc4b381250169003600680a9228e33bc0d882b9053e073ca89400d801a01141dc8154808b101c04c80590432384a01fc76f00063b8c00f80250026172ca0c868506c6125c01b801d221a525c00b847b08be0ddc26885810856031c0b480e310aa00341dd80990022101a01bd49708ee4b54b92816107da0d14148805d001900760018363003a1364506401d81a6000c1eb8595140e) (ReplayFast.packedGroup 6 0x45968b3b00362a4c954875d28cd005600885af25e9004e0068009002204c400780d300de00e40948053056e06fc47c400f80060004006802700220d2c222805d10020f7a006c0610006004c007800d001207a400a8079025e035a00ac0112706241486b8bbf00562bfa009c00f093e0004005818505625d5419a8f330026004400485b70075004e3c7802c801f00e4006c0010016002400885a301a6005c00c800d2eaa003c48c8c3b0d7a060a007c003066a006400480110b66145c2b5875d1112225c9418543235610ec09c842b07163a741f6820c801b000c000800b0026005400685a301a6005c00c8009002215ac3c78099050a0d8c24b800f07e220a40d481af04ae017c00f89df25da03c48334019801200442d9875d0e8a1a5407f9323033e0c841fa889726aa0e2200bc0010016127c00c801700de1d140128b3e803300040058021167e01bc00c8015002600ca00cc0150061003600a80190062000400a802f0b46034c0068423003200443c780090f0a00dc3ae856b0a2e4a0c394888b11120c8444988bb005246ac2ec81b51ee900de0068015002601bc019c0030012617c48290d726c247640198a8707922b3a019c01100122f3c11c8aec801b000c00c80010016005401783bd002600c40068b3f002200243ae856b0a2e083407f819906822ada018c5ab308d009621180248033000c2c885230e5e0004005859706c6003400c402f8b460004005802f002e558a017c001001600bc0188021804202aa018d72529025bfa017c0032b5a10ac000800b0f1e05849cd808f0126025423a969d086e00cc001814506c613b411e8388805b005c9cd40158006000400980090022061403c85b7005a06742ca85a301a656b421580150ad60034849402d833a165400183bd002200242db8013030a01e42d1907f01a6108c0cb819b1d6237942b484a5094e30141064019ae0a00641c095b309d100ae94b801080531d942094021801a0002009c78f0026259a00cc00301e9004e00180010032148c39e80130ea6002c3c780a10b220db40ca914b043207b422f83a301de60bc254401980060d5ca4b8f30802f000c1ca83bd0a465b34b82401580de06f45a04013800600041de800b0f1e259c14d85230b465b32004c0570022005404d8013000e014400b805507b2002403a80488013005c00880150002009c04f809b0012015c009800700a24c5c48291b3121a20ac001805700aa0f6434b80490096437c3a8866306c60d2c207401780060054009801701a60f8406540138006004400a809f00ae00b402d8013005e151c4824017802a027c008809b0012015c938848524de241402c91b306224ca402d40158012018400180010016004400a8057002249c44829107002e01543c7975f21e641bc02d807902e60c8c153929104f200bc1fa803f0079005e2d180d300060004005801109ca0056006829b00e5002602b87450091000600180190f1e125c00a800107e2020c0048021002e068c08281a9223e0cca00bc003000200640048021002a125c3c783f10106005c3a980310159008600180150032125c3c7800107e2020c2c88966802f000c00c8015092e1e3c00083f10042020a004c003002a006424b878f00020fc4041819d032e4dea000c01500320044034805f00025e3c2e190f3142e37c43604001802a017c0348001010242aa000c003002a017c03480190b46034c3c780110b2a005c000802900121364aa68361214e37b4252909d2e4a03ccc1d898c8053017c015848f035208aa000c0030b2a1e3c03c808300020d840d480090089005600180190052168c069801107de013c9c580370b6e005401dc0af120a435c9b08a83152e2a3c5fc8a50806f000cbaf83ef0b46034c00a8072803b39849ae89170faa1e643ca80a50cb22bbc0028aea8033000c01480371cc200741b181e70022026c00c83c7087e029c01d80d324e2241486b91d916be2d3480b8b328077000c1b1843f03ce0764032840a8033000c02e8018806f4d4400ec00306c6079c0148011013600740238037007610fc2788a7c803b000c00e80428077000c1b18047078e00dc21f8001015e029cc4d82be8057017c0d540298006079c0148569007600ac212840b03b20e5402e806580ca5324038402b8076010a014c003007600a40f38018805300ec094809d00ba00a42a8800306c6079c21f81d9007208347df80d2805300ac0148003078602341b1843f03f6087c80e4029800600ec02e806b0aba3604014406b80f63cd47f88e6f1f0601ac0df92a107fe42a203dc02b009a447c0f2907302ca3af41a380e0806f000c2bf80368057000c015810100d7015c008808b007604a2015c02b00d605ac0b6877e80d7000ca3891ed067500ae001803b0252015c00895e500560fd432a88af00d60d2c04b89c701a604d456b932901f500ae01d81290056015c12d83fd2666060a015c191266200ac7b9406b80d6000c0f291ed020a03e41da84ad00ba19ac2ab896680d706a41cf401780061d441ca8017078100ee01d804d007213940079350809f000c3c7810100d65d141f081a3014500ee0278285067e020c001804f0022168c19a803901a600ec106893911962244baf928300dd013e0f7800306c20cfc02b801101ee16dc03c80fb064606940c182710ce500ae0bc80fa804f))) (q (ReplayFast.packedGroup 4 0x4404e80170caa00544578039266e4e34002836302e6034c241939706be0d2c22283e70cf20f7c08180a908dd005e0078128802b000c005800d0bd6145440a879104660f1400980090022520c1f380d28027000c004800b001a001c00981ef07ea08cc02683fd0216060a009c0030002003400583f5046600240078007002216dc1fe801300ce051c8728a8e8027000c00d8ad4801f002cbaf800c8017002c006800109ca009c00183a10ea6305c68d832d06d24a043be83c70026003c001857d0afe0c3405a8017137e0d4406d801500f9005e001857f0afa0c34109803504a25c9403b80c2802b000c1a8806302b9004e001875307421df42be857f182e0f1c222830d001f017c5d2400b801e004c005807915dd002e00180130016004400485b715d64d3448290d723b24d8457a83c91511004e005800f002200242db83fb014a04cc5df890527065f6a005c00f001601e4094400b801e04a400180fb0012096c00885b7001a00043c7800b21e6125c50285c3016e05cc18d906103c2077c880805f01d6487c81e400f8006160c00880090b6e003c020946d00d20074544400f8022022c004400d800600340048011001e034c009806d002e3a448be801524da439c8ec87410e862ccc20a8b30802f000c008800d00da004c00780d30012) (q (ReplayFast.packedGroup 2 0x17ac0c0817d0a3e5c2c1d08c150196106410840058006002400780110002006c54986bd000a002c0038a670d2e004c55980230e8e43c496389050eb6435c5a6807f26b900460028013001a002c0038009002216bc9bf8917117e4a1c043817314c60f6440a8aae800b000c0098001001e009c00587910012) (ReplayFast.packedGroup 0 0xc000800f004e003400580070f2200141f08233102a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40658 : (runProg 6 (evenMask 217) (s40658,get4 s40658 0) p40658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h91 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40658 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,Z7510,(R u1 Z4 1)⟩,⟨Z888,(R Z4582 u106 106),Z888,Z888⟩,⟨(R u91 Z1592 91),Z6074,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2602,(R Z6900 u64 64),Z2602,Z2602⟩⟩,⟨⟨(R u68 Z163 68),Z3690,Z7746,(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),Z5179,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1865,Z6302,Z1865,Z1865⟩,⟨(R u117 Z2751 117),Z7050,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3866,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1205,(R (R Z5544 u106 106) u112 112),Z1205,Z1205⟩,⟨(R Z2053 u39 39),Z6506,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2902,Z7235,Z2902,Z2902⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4372 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1379 91),(R Z5764 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6688 u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3105,(R Z7387 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3501,Z7571,(R u65 Z23 65)⟩,⟨Z917,(R Z4650 u112 112),Z917,Z917⟩,⟨Z1726,Z6140,Z1726,Z1726⟩,⟨(R Z2660 u123 123),Z6920,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u1 Z182 1),Z3729,(R Z7781 u64 64),(R u1 Z182 1)⟩,⟨Z1105,Z5283,Z1105,Z1105⟩,⟨Z1928,Z6342,Z1928,Z1928⟩,⟨(R u117 Z2783 117),Z7107,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3922 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R (R Z5592 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6548,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),Z7263,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4436 u32 32) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5816,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R u110 Z2382 110),(R Z6747 u64 64),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u110 Z3200 110),Z7425,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3583,Z7655,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),Z4702,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1788 u39 39),Z6193,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2694 124),Z6944,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3763,Z7820,(R Z250 u14 14)⟩,⟨Z1126,Z5355,Z1126,Z1126⟩,⟨(R u110 Z1964 110),Z6394,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u117 Z2834 117),Z7173,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4204 u32 32) u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1291,(R (R Z5620 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2208,Z6581,Z2208,Z2208⟩,⟨Z2946,Z7297,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4453 u32 32) u96 96),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1479,Z5958,Z1479,Z1479⟩,⟨(R Z2422 u39 39),Z6776,(R Z2422 u39 39),(R Z2422 u39 39)⟩,⟨(R Z3263 u123 123),Z7447,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3633,Z7694,(R u4 Z146 4)⟩,⟨(R u68 Z1015 68),(R (R Z5115 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),Z6246,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),Z7004,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,Z3801,Z334,Z334⟩,⟨Z1165,Z5407,Z1165,Z1165⟩,⟨(R u103 Z2018 103),Z6450,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R Z2880 u64 64),Z7194,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4274 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1329,(R (R Z5639 u32 32) u96 96),Z1329,Z1329⟩,⟨(R Z2238 u123 123),Z6634,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R Z3024 u27 27) u60 60),(R Z7352 u64 64),(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4487 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u78 Z1532 78),Z6018,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6826,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3355,(R Z7467 u64 64),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3427,Z7520,(R u1 Z10 1)⟩,⟨Z895,Z4600,Z895,Z895⟩,⟨Z1659,Z6094,Z1659,Z1659⟩,⟨Z2608,Z6905,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z167 68),Z3696,(R Z7753 u64 64),(R u68 Z167 68)⟩,⟨Z1079,(R (R Z5222 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u53 Z1891 53),Z6312,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2755 53),Z7068,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3875,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1211,Z5553,Z1211,Z1211⟩,⟨(R u103 Z2059 103),Z6522,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2906,Z7245,Z2906,Z2906⟩⟩,⟨⟨Z645,Z4414,Z645,Z645⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5774 u106 106),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2318 u46 46),(R Z6708 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7397 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3530,Z7586,(R u65 Z27 65)⟩,⟨(R Z941 u27 27),(R Z4655 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1736,Z6150,Z1736,Z1736⟩,⟨Z2666,Z6924,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z206 65),Z3735,(R Z7790 u64 64),(R u65 Z206 65)⟩,⟨Z1114,(R (R Z5327 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z1945 u46 46),Z6354,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2787 117),Z7123,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z450,(R (R Z4138 u32 32) u96 96),Z450,Z450⟩,⟨(R u57 Z1253 57),(R (R Z5597 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2140,Z6558,Z2140,Z2140⟩,⟨(R u57 Z2929 57),(R Z7271 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4440 u32 32) u96 96),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u124 Z1436 124),(R Z5822 u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6751,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨(R Z3232 u64 64),Z7431,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R Z7666 u64 64),Z88⟩,⟨(R u4 Z986 4),Z4730,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1796 103),Z6210,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2703 124),(R Z6970 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u78 Z262 78),Z3780,(R Z7836 u64 64),(R u78 Z262 78)⟩,⟨Z1134,(R Z5378 u106 106),Z1134,Z1134⟩,⟨(R u110 Z1970 110),Z6406,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7178,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4220,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1302,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1302,Z1302⟩,⟨Z2215,Z6592,Z2215,Z2215⟩,⟨(R u57 Z2954 57),Z7302,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4461 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1496,Z5974,Z1496,Z1496⟩,⟨(R u103 Z2444 103),Z6783,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u124 Z3301 124),(R Z7452 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3641,Z7716,(R u4 Z150 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),Z6262,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),(R Z7015 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3826,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1175,(R (R Z5509 u32 32) u96 96),Z1175,Z1175⟩,⟨(R u103 Z2024 103),Z6466,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2885 u64 64),Z7199,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4286 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1336,(R (R Z5645 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2242,(R Z6652 u64 64),Z2242,Z2242⟩,⟨(R u124 Z3092 124),Z7362,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4494,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1536 78),(R Z6028 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6847 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3372,Z7476,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3471,(R Z7530 u64 64),(R u1 Z14 1)⟩,⟨Z903,(R Z4622 u112 112),Z903,Z903⟩,⟨(R u65 Z1689 65),Z6114,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6909,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z171 68),Z3713,(R Z7758 u64 64),(R u68 Z171 68)⟩,⟨Z1088,(R (R Z5238 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1905 117),Z6318,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2759 53),Z7076,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3879,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1221,(R Z5571 u112 112),Z1221,Z1221⟩,⟨Z2072,(R Z6532 u64 64),Z2072,Z2072⟩,⟨Z2910,Z7250,Z2910,Z2910⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z4424 u32 32) u96 96),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1394,(R Z5789 u112 112),Z1394,Z1394⟩,⟨(R u110 Z2322 110),Z6717,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7403,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,Z7616,(R u65 Z31 65)⟩,⟨(R u91 Z954 91),(R Z4667 u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1760 u106 106),(R Z6166 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2672,Z6934,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z213 65),Z3741,(R Z7802 u64 64),(R u65 Z213 65)⟩,⟨Z1118,(R (R Z5343 u32 32) u96 96),Z1118,Z1118⟩,⟨(R Z1950 u46 46),Z6364,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2806,Z7134,Z2806,Z2806⟩⟩,⟨⟨(R Z466 u14 14),(R Z4150 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u121 Z1270 121),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2159 u46 46),Z6564,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2934 121),(R Z7282 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1470,(R Z5852 u112 112),Z1470,Z1470⟩,⟨(R u15 Z2405 15),Z6762,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3237,Z7436,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3595,Z7676,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5060 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1805,Z6224,Z1805,Z1805⟩,⟨(R u124 Z2710 124),Z6979,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u78 Z274 78),Z3786,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1153,Z5389,Z1153,Z1153⟩,⟨(R u103 Z2008 103),Z6414,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7185,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4251,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1314,(R (R Z5630 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2220,Z6606,Z2220,Z2220⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7317,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4465 u32 32) u96 96),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1500,Z5989,Z1500,Z1500⟩,⟨Z2463,Z6790,Z2463,Z2463⟩,⟨Z3321,Z7456,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3647,Z7724,(R u4 Z155 4)⟩,⟨(R u117 Z1053 117),(R (R Z5125 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),Z6274,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),Z7034,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3830,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1181,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1181,Z1181⟩,⟨(R u103 Z2028 103),Z6486,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2894,Z7215,Z2894,Z2894⟩⟩,⟨⟨Z595,Z4292,Z595,Z595⟩,⟨Z1340,(R (R Z5652 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2253,Z6664,Z2253,Z2253⟩,⟨(R u124 Z3096 124),Z7368,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u65 Z849 65),Z4510,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u78 Z1546 78),Z6042,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2576,(R Z6873 u64 64),Z2576,Z2576⟩,⟨Z3378,(R Z7482 u64 64),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R Z7545 u64 64),(R u1 Z18 1)⟩,⟨Z913,Z4642,Z913,Z913⟩,⟨(R u65 Z1703 65),Z6129,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,Z6914,Z2639,Z2639⟩⟩,⟨⟨Z175,Z3722,(R Z7767 u64 64),Z175⟩,⟨Z1098,(R (R Z5242 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6330,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2763 53),(R Z7081 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3883,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1231,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1231,Z1231⟩,⟨(R u57 Z2089 57),Z6541,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2917 57),(R Z7256 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R Z5800 u112 112),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨(R u110 Z2328 110),Z6728,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7416,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3566,Z7641,(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,Z4674,Z966,Z966⟩,⟨(R Z1764 u106 106),Z6176,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2690 u60 60),Z6938,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z225,Z3759,Z7809,Z225⟩,⟨Z1122,(R (R Z5347 u32 32) u96 96),Z1122,Z1122⟩,⟨(R u110 Z1959 110),Z6374,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u53 Z2817 53),Z7150,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z493,Z4175,Z493,Z493⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2194,Z6570,Z2194,Z2194⟩,⟨(R u121 Z2942 121),(R Z7291 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4448 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1474,Z5871,Z1474,Z1474⟩,⟨Z2413,Z6766,Z2413,Z2413⟩,⟨Z3257,Z7442,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3613,(R Z7686 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),Z5079,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),Z6234,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),Z6992,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u103 Z311 103),Z3795,(R u103 Z311 103),(R u103 Z311 103)⟩,⟨Z1161,(R Z5399 u112 112),Z1161,Z1161⟩,⟨(R u103 Z2012 103),Z6430,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2871,Z7190,Z2871,Z2871⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4263 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1322,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1322,Z1322⟩,⟨Z2228,Z6622,Z2228,Z2228⟩,⟨(R u121 Z2981 121),Z7338,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4474 u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1518,Z6000,Z1518,Z1518⟩,⟨(R (R Z2477 u46 46) u64 64),Z6800,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3341,Z7461,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3671,Z7736,(R u68 Z159 68)⟩,⟨(R u117 Z1062 117),Z5159,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),(R Z6290 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),Z7038,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3840,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1195,(R (R Z5519 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2044,(R Z6492 u64 64),Z2044,Z2044⟩,⟨Z2898,Z7224,Z2898,Z2898⟩⟩,⟨⟨(R u15 Z615 15),Z4311,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u91 Z1372 91),(R Z5692 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2267 u60 60),Z6678,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R Z3100 u123 123) 124),Z7377,(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨Z879,(R (R Z4563 u106 106) u112 112),Z879,Z879⟩,⟨Z1568,Z6058,Z1568,Z1568⟩,⟨Z2585,Z6884,Z2585,Z2585⟩,⟨Z3412,Z7501,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3420,(R Z7511 u64 64),(R u1 Z7 1)⟩,⟨Z889,(R Z4584 u106 106),Z889,Z889⟩,⟨Z1594,Z6078,Z1594,Z1594⟩,⟨Z2605,Z6901,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z164 68),Z3691,(R Z7747 u64 64),(R u68 Z164 68)⟩,⟨Z1070,(R (R Z5195 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1871,Z6306,Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z7053,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3868,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1207 u32 32),(R Z5547 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2055 u39 39),Z6510,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2903,(R Z7237 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u78 Z634 78),Z4374,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u91 Z1381 91),(R Z5766 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2295,Z6702,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7391 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3503,Z7572,(R u65 Z24 65)⟩,⟨Z921,(R Z4651 u112 112),Z921,Z921⟩,⟨Z1729,Z6142,Z1729,Z1729⟩,⟨(R Z2661 u123 123),Z6921,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u1 Z186 1),Z3730,Z7784,(R u1 Z186 1)⟩,⟨Z1107,(R Z5294 u112 112),Z1107,Z1107⟩,⟨Z1931,(R Z6346 u64 64),Z1931,Z1931⟩,⟨(R u117 Z2784 117),Z7108,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4122,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5593 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6549,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),(R Z7264 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4437 u32 32) u96 96),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z5817 u112 112),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6748,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨(R u110 Z3204 110),Z7426,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3585,(R Z7659 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),Z4704,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,Z6194,Z1789,Z1789⟩,⟨(R u124 Z2697 124),(R Z6945 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z251,Z3775,(R Z7831 u64 64),Z251⟩,⟨Z1127,Z5362,Z1127,Z1127⟩,⟨(R u110 Z1965 110),(R Z6398 u64 64),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7175,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u91 Z535 91),Z4206,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1294,(R (R Z5621 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2210,Z6582,Z2210,Z2210⟩,⟨(R u57 Z2951 57),Z7298,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4454 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1485,Z5962,Z1485,Z1485⟩,⟨(R u103 Z2438 103),Z6779,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u124 Z3291 124),Z7448,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3635,(R Z7696 u64 64),(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),Z6253,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),Z7006,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3803,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1167,Z5411,Z1167,Z1167⟩,⟨(R u103 Z2021 103),Z6453,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2881 u64 64),Z7195,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4275 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1330,(R (R Z5641 u32 32) u96 96),Z1330,Z1330⟩,⟨(R Z2239 u123 123),Z6642,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u124 Z3089 124),Z7353,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4488 u112 112),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1533,Z6020,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6828 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3357,Z7468,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3430,Z7523,(R u1 Z11 1)⟩,⟨Z897,Z4602,Z897,Z897⟩,⟨(R u1 Z1663 1),(R Z6098 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,Z6906,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z168 68),Z3707,Z7754,(R u68 Z168 68)⟩,⟨Z1082,Z5233,Z1082,Z1082⟩,⟨(R Z1893 u39 39),Z6313,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u53 Z2756 53),Z7070,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z387,Z3876,Z387,Z387⟩,⟨Z1212,Z5564,Z1212,Z1212⟩,⟨(R u103 Z2060 103),Z6524,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2907,(R Z7247 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4421 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5778 u106 106),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2319 u46 46),(R Z6710 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7399,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,(R Z7587 u64 64),(R u65 Z28 65)⟩,⟨(R Z942 u27 27),(R Z4656 u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1738,Z6158,Z1738,Z1738⟩,⟨Z2667,Z6927,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z207 65),Z3737,(R Z7795 u64 64),(R u65 Z207 65)⟩,⟨Z1115,Z5334,Z1115,Z1115⟩,⟨(R Z1946 u46 46),Z6358,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2788 117),Z7126,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4140 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1254 57),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2151,Z6560,Z2151,Z2151⟩,⟨(R u121 Z2931 121),Z7272,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1447,Z5823,Z1447,Z1447⟩,⟨Z2401,Z6755,Z2401,Z2401⟩,⟨(R Z3233 u64 64),Z7432,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3591,(R Z7672 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),Z4731,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z1797 103),Z6212,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2706 124),Z6972,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u78 Z263 78),Z3782,(R Z7841 u64 64),(R u78 Z263 78)⟩,⟨Z1135,(R Z5381 u106 106),Z1135,Z1135⟩,⟨Z1973,Z6409,Z1973,Z1973⟩,⟨(R u117 Z2845 117),Z7179,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4228 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1305,(R (R Z5626 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2216,Z6594,Z2216,Z2216⟩,⟨(R u57 Z2955 57),Z7304,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4462 u32 32) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1497,Z5978,Z1497,Z1497⟩,⟨(R (R Z2450 u79 79) u112 112),Z6784,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7453,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3642,Z7718,(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R (R Z5121 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),Z6266,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2739 117),(R Z7021 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3827,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1177,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1177,Z1177⟩,⟨(R u103 Z2025 103),Z6470,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2890,Z7200,Z2890,Z2890⟩⟩,⟨⟨(R u68 Z589 68),(R Z4287 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1337,(R (R Z5646 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2243,Z6654,Z2243,Z2243⟩,⟨(R u124 Z3093 124),Z7364,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4499,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1543 78),Z6030,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6850,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,Z7477,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,Z7534,(R u1 Z15 1)⟩,⟨Z905,(R Z4624 u112 112),Z905,Z905⟩,⟨(R u65 Z1692 65),Z6118,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z6910,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z172 68),Z3716,Z7760,(R u68 Z172 68)⟩,⟨Z1090,(R (R Z5239 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u117 Z1907 117),Z6322,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2760 53),Z7077,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3880,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,Z5576,Z1224,Z1224⟩,⟨(R Z2082 u112 112),Z6533,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2911,Z7252,Z2911,Z2911⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5794,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u110 Z2323 110),Z6719,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3158,Z7409,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R Z7622 u64 64),(R u65 Z32 65)⟩,⟨Z956,(R Z4668 u112 112),Z956,Z956⟩,⟨Z1761,(R Z6168 u64 64),Z1761,Z1761⟩,⟨Z2673,Z6935,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z214 65),Z3753,Z7803,(R u65 Z214 65)⟩,⟨Z1119,(R (R Z5344 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1951,Z6366,Z1951,Z1951⟩,⟨(R u53 Z2807 53),(R Z7136 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4163 u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1271 121),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2161 u46 46),(R Z6565 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2939 121),Z7284,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4445 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1471,Z5855,Z1471,Z1471⟩,⟨Z2407,(R Z6763 u64 64),Z2407,Z2407⟩,⟨Z3245,Z7438,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3596,(R Z7677 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5075 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z1808 103),Z6226,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2715,(R Z6981 u64 64),Z2715,Z2715⟩⟩,⟨⟨Z277,Z3787,Z277,Z277⟩,⟨Z1157,Z5395,Z1157,Z1157⟩,⟨(R u103 Z2009 103),Z6418,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2859,Z7186,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z560 4),Z4258,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1316,(R (R Z5631 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2222,Z6610,Z2222,Z2222⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7332,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4466 u32 32) u96 96),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1505,Z5990,Z1505,Z1505⟩,⟨Z2472,(R Z6792 u64 64),Z2472,Z2472⟩,⟨Z3325,Z7458,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3649,(R Z7726 u64 64),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R (R Z5126 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),Z6282,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2743 117),(R Z7035 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3833,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1182,(R (R Z5515 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u103 Z2029 103),(R Z6489 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2895,Z7216,Z2895,Z2895⟩⟩,⟨⟨Z599,Z4295,Z599,Z599⟩,⟨(R u91 Z1368 91),Z5681,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2255,Z6666,Z2255,Z2255⟩,⟨(R u124 Z3097 124),(R Z7369 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4556 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1548 u96 96),Z6046,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2581,(R Z6877 u64 64),Z2581,Z2581⟩,⟨Z3380,Z7486,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7556 u64 64),(R u65 Z20 65)⟩,⟨Z914,Z4644,Z914,Z914⟩,⟨Z1706,Z6130,Z1706,Z1706⟩,⟨Z2645,Z6915,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z176 1),Z3725,(R Z7768 u64 64),(R u1 Z176 1)⟩,⟨Z1101,(R (R Z5243 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u117 Z1914 117),Z6332,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2780 117),Z7083,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3884,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u96 96),(R (R Z5589 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2095 57),Z6544,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z7257,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z4433 u32 32) u96 96),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5801 u112 112),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u110 Z2330 110),Z6733,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7422 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3568,(R Z7642 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,Z4676,Z970,Z970⟩,⟨Z1765,Z6178,Z1765,Z1765⟩,⟨(R Z2691 u60 60),Z6940,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z228,Z3760,Z7810,Z228⟩,⟨Z1123,(R (R Z5348 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u110 Z1961 110),Z6378,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u53 Z2819 53),(R Z7162 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z517 u27 27),Z4182,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 Z1279 121),(R (R Z5617 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,Z6577,Z2196,Z2196⟩,⟨(R u121 Z2943 121),(R Z7292 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4449 u32 32) u96 96),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1475,Z5914,Z1475,Z1475⟩,⟨(R u15 Z2414 15),Z6768,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3258 u123 123),(R Z7443 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3620,(R Z7687 u64 64),(R u4 Z143 4)⟩,⟨(R u68 Z1010 68),Z5080,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),Z6236,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),Z6998,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3797,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1162,(R Z5401 u112 112),Z1162,Z1162⟩,⟨(R u103 Z2013 103),Z6442,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2872,Z7191,Z2872,Z2872⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4264 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1325,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1325,Z1325⟩,⟨Z2230,(R Z6626 u64 64),Z2230,Z2230⟩,⟨(R u57 Z3010 57),Z7340,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4480,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1525 u14 14),Z6002,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6803,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3351,Z7462,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3675,Z7738,(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),Z5171,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1862 68),(R Z6292 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2748 117),Z7042,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3854,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1198,(R (R Z5520 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2047,Z6493,Z2047,Z2047⟩,⟨Z2899,Z7228,Z2899,Z2899⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4369 u32 32) u96 96),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u91 Z1373 91),Z5707,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2268 u60 60),Z6680,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z7382 u64 64),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨Z882,(R (R Z4564 u106 106) u112 112),Z882,Z882⟩,⟨(R u15 Z1569 15),Z6061,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2598,Z6885,Z2598,Z2598⟩,⟨Z3413,Z7502,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3422,Z7512,(R u1 Z8 1)⟩,⟨Z890,(R Z4586 u106 106),Z890,Z890⟩,⟨(R u91 Z1597 91),Z6082,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2606,Z6902,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z165 68),Z3692,Z7749,(R u68 Z165 68)⟩,⟨Z1076,(R Z5198 u106 106),Z1076,Z1076⟩,⟨(R u53 Z1879 53),Z6309,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2753,Z7056,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z377 68),Z3873,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1208 u32 32),(R Z5549 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2056,Z6512,Z2056,Z2056⟩,⟨Z2904,Z7239,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z635 78),(R Z4382 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1384 91),(R (R Z5769 u106 106) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2306,Z6704,Z2306,Z2306⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7395,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3505,Z7576,(R u65 Z25 65)⟩,⟨(R Z938 u27 27),(R Z4652 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1734,Z6146,Z1734,Z1734⟩,⟨(R Z2663 u123 123),Z6922,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z199,Z3732,Z7785,Z199⟩,⟨Z1108,Z5305,Z1108,Z1108⟩,⟨Z1937,(R Z6348 u64 64),Z1937,Z1937⟩,⟨(R u117 Z2785 117),(R Z7117 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z436,Z4126,Z436,Z436⟩,⟨(R u57 Z1244 57),(R (R Z5594 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),Z6550,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),Z7267,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4438 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R Z5819 u112 112),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6749,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3206,Z7428,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3586,Z7661,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),Z4707,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1790 u39 39),Z6202,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u124 Z2700 124),Z6949,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z253 u14 14),Z3776,Z7834,(R Z253 u14 14)⟩,⟨Z1128,(R (R Z5375 u106 106) u112 112),Z1128,Z1128⟩,⟨(R u110 Z1967 110),(R Z6400 u64 64),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u117 Z2836 117),Z7176,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4214 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1299,(R (R Z5623 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2212,Z6584,Z2212,Z2212⟩,⟨(R u57 Z2952 57),Z7299,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4455 u32 32) u96 96),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1487,Z5966,Z1487,Z1487⟩,⟨Z2439,Z6781,Z2439,Z2439⟩,⟨Z3292,Z7450,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3637,Z7699,(R u4 Z148 4)⟩,⟨Z1018,(R (R Z5118 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u4 Z1834 4),Z6254,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),(R Z7008 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3806,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1169,Z5414,Z1169,Z1169⟩,⟨(R u103 Z2022 103),Z6454,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2882,Z7196,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z583 68),(R Z4276 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1331,(R (R Z5642 u32 32) u96 96),Z1331,Z1331⟩,⟨(R Z2240 u123 123),Z6646,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u124 Z3090 124),Z7359,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4490,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u78 Z1534 78),Z6022,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6845,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3359,Z7472,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3445,Z7525,(R u1 Z12 1)⟩,⟨Z899,Z4616,Z899,Z899⟩,⟨(R u1 Z1672 1),(R Z6100 u64 64),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,Z6907,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z169 68),Z3710,Z7756,(R u68 Z169 68)⟩,⟨Z1084,(R (R Z5235 u32 32) u96 96),Z1084,Z1084⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6314,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2757 53),Z7071,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3877,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1215,Z5565,Z1215,Z1215⟩,⟨(R u103 Z2062 103),Z6526,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2908,Z7248,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4422 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5782 u106 106),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2320 u46 46),(R Z6712 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7400,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3534,Z7592,(R u65 Z29 65)⟩,⟨(R Z943 u27 27),(R Z4659 u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1744,Z6160,Z1744,Z1744⟩,⟨Z2669,Z6929,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z208 65),Z3738,(R Z7796 u64 64),(R u65 Z208 65)⟩,⟨Z1116,(R (R Z5340 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z1948 u46 46),Z6361,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2789 117),(R Z7127 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4142,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2157 u46 46),Z6561,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2932 121),Z7275,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1450,Z5837,Z1450,Z1450⟩,⟨Z2402,Z6758,Z2402,Z2402⟩,⟨(R Z3234 u64 64),(R Z7433 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3593,Z7673,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),Z4732,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z1802 103),Z6214,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u124 Z2707 124),Z6973,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u78 Z268 78),Z3783,(R Z7847 u64 64),(R u78 Z268 78)⟩,⟨Z1146,Z5384,Z1146,Z1146⟩,⟨(R u103 Z2005 103),Z6410,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7180,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4234,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1310,(R (R Z5627 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2217,(R Z6600 u64 64),Z2217,Z2217⟩,⟨(R u57 Z2956 57),Z7305,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4463 u32 32) u96 96),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1498,Z5982,Z1498,Z1498⟩,⟨Z2459,Z6785,Z2459,Z2459⟩,⟨Z3317,Z7454,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3644,Z7720,(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),(R (R Z5122 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),Z6270,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),Z7028,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3828,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1178,(R (R Z5512 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u103 Z2026 103),Z6474,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2891,(R Z7201 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z590 68),(R Z4288 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1338,(R (R Z5648 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2247,Z6656,Z2247,Z2247⟩,⟨(R u124 Z3094 124),Z7365,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4506,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1544,Z6034,Z1544,Z1544⟩,⟨Z2560,(R Z6855 u64 64),Z2560,Z2560⟩,⟨Z3375,(R Z7478 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R Z7538 u64 64),(R u1 Z16 1)⟩,⟨Z908,Z4626,Z908,Z908⟩,⟨(R u65 Z1694 65),Z6122,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,Z6911,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z173 68),Z3718,(R Z7762 u64 64),(R u68 Z173 68)⟩,⟨Z1093,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1093,Z1093⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6326,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2761 53),Z7079,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3881,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u96 96),Z5582,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2083,Z6537,Z2083,Z2083⟩,⟨(R u57 Z2914 57),Z7254,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R (R Z1416 u27 27) u32 32) u60 60),Z5795,(R (R (R Z1416 u27 27) u32 32) u60 60),(R (R (R Z1416 u27 27) u32 32) u60 60)⟩,⟨(R u110 Z2325 110),Z6721,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7410 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,Z7633,(R u65 Z33 65)⟩,⟨(R u91 Z958 91),(R Z4671 u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1762 u106 106),Z6170,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2678,Z6936,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z218 65),Z3756,Z7806,(R u65 Z218 65)⟩,⟨Z1120,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1120,Z1120⟩,⟨(R u110 Z1952 110),Z6370,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u53 Z2808 53),Z7139,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4167,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2162 u46 46),(R Z6566 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2940 121),(R Z7286 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4446 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1472,Z5862,Z1472,Z1472⟩,⟨(R u15 Z2408 15),Z6764,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3246,Z7439,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3601,Z7679,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),Z5076,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,(R Z6230 u64 64),Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z6989,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z281,Z3789,Z281,Z281⟩,⟨Z1158,(R Z5397 u112 112),Z1158,Z1158⟩,⟨(R u103 Z2010 103),Z6422,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2865,(R Z7187 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4261 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1317,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1317,Z1317⟩,⟨Z2224,Z6618,Z2224,Z2224⟩,⟨(R u121 Z2977 121),Z7334,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4467 u32 32) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1507,Z5994,Z1507,Z1507⟩,⟨(R (R Z2475 u46 46) u64 64),Z6796,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3331,Z7459,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3651,Z7730,(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R Z5148 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),Z6284,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),(R Z7036 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3835,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1186,(R (R Z5516 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2030,(R Z6490 u64 64),Z2030,Z2030⟩,⟨Z2896,Z7217,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z611 15),Z4299,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u91 Z1369 91),(R Z5687 u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2264,(R Z6670 u64 64),Z2264,Z2264⟩,⟨(R u124 Z3098 124),Z7372,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z859,(R Z4558 u106 106),Z859,Z859⟩,⟨Z1553,Z6050,Z1553,Z1553⟩,⟨Z2582,(R Z6882 u64 64),Z2582,Z2582⟩,⟨Z3382,(R Z7487 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R Z7560 u64 64),(R u65 Z21 65)⟩,⟨Z915,Z4648,Z915,Z915⟩,⟨Z1712,Z6134,Z1712,Z1712⟩,⟨Z2646,(R Z6916 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z180 1),Z3726,(R Z7775 u64 64),(R u1 Z180 1)⟩,⟨Z1103,(R (R Z5245 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u117 Z1917 117),Z6338,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2781 117),Z7087,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3885,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1233 u96 96),(R (R Z5590 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2121 121),Z6545,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2920 57),Z7259,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z4434 u32 32) u96 96),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u91 Z1422 91),Z5802,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2334,Z6734,Z2334,Z2334⟩,⟨(R Z3183 u46 46),Z7423,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3581,Z7649,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),Z4678,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1773,Z6182,Z1773,Z1773⟩,⟨(R Z2692 u60 60),Z6941,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z244,Z3761,(R Z7811 u64 64),Z244⟩,⟨Z1124,(R (R Z5350 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1962,Z6382,Z1962,Z1962⟩,⟨(R u53 Z2821 53),(R Z7166 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u91 Z522 91),Z4187,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u121 Z1280 121),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z6578,Z2198,Z2198⟩,⟨(R u121 Z2944 121),Z7295,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4450 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1476,(R Z5950 u64 64),Z1476,Z1476⟩,⟨(R u15 Z2417 15),Z6770,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3259 u123 123),Z7444,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3629,Z7691,(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),Z5084,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),Z6238,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),(R Z7000 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u103 Z323 103),Z3799,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1163,(R Z5402 u112 112),Z1163,Z1163⟩,⟨(R u103 Z2014 103),(R Z6446 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2875,Z7192,Z2875,Z2875⟩⟩,⟨⟨(R u68 Z574 68),Z4266,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1326,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1326,Z1326⟩,⟨Z2233,(R Z6628 u64 64),Z2233,Z2233⟩,⟨(R u57 Z3011 57),(R Z7342 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z758,Z4482,Z758,Z758⟩,⟨(R (R Z1526 u14 14) u32 32),Z6006,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6805 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3352,Z7465,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3677,(R Z7740 u64 64),(R u68 Z161 68)⟩,⟨(R u117 Z1065 117),(R Z5174 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1863 68),Z6294,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2749 117),Z7047,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3856,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1203 u32 32),Z5531,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2050,Z6494,Z2050,Z2050⟩,⟨Z2900,Z7229,Z2900,Z2900⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4370 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1375 91),(R Z5755 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u124 Z2276 124),Z6682,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7385,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨Z885,(R Z4566 u106 106),Z885,Z885⟩,⟨(R u15 Z1573 15),Z6062,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2599,Z6886,Z2599,Z2599⟩,⟨Z3415,Z7506,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3424,Z7516,(R u1 Z9 1)⟩,⟨Z892,(R Z4594 u112 112),Z892,Z892⟩,⟨(R (R Z1603 u79 79) u96 96),Z6092,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2607,Z6904,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z166 68),Z3694,Z7751,(R u68 Z166 68)⟩,⟨Z1078,Z5199,Z1078,Z1078⟩,⟨(R u53 Z1888 53),Z6310,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2754 53),Z7062,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3874,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1209,(R Z5552 u112 112),Z1209,Z1209⟩,⟨(R u103 Z2057 103),Z6514,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2905,Z7242,Z2905,Z2905⟩⟩,⟨⟨Z644,(R Z4394 u112 112),Z644,Z644⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5770 u106 106) u112 112),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2316 u46 46),(R Z6706 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7396 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3506,(R Z7577 u64 64),(R u65 Z26 65)⟩,⟨Z940,(R Z4654 u112 112),Z940,Z940⟩,⟨Z1735,Z6148,Z1735,Z1735⟩,⟨(R Z2665 u123 123),Z6923,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z202 65),Z3733,(R Z7786 u64 64),(R u65 Z202 65)⟩,⟨Z1113,Z5308,Z1113,Z1113⟩,⟨Z1943,Z6350,Z1943,Z1943⟩,⟨(R u117 Z2786 117),Z7122,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z440,Z4127,Z440,Z440⟩,⟨(R u57 Z1245 57),(R (R Z5596 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2131 u106 106),Z6557,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2928 57),Z7269,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4439 u32 32) u96 96),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u124 Z1435 124),(R Z5821 u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6750,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3211,Z7429,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3587,Z7665,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),Z4716,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1791 u39 39),Z6206,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2701 124),(R Z6958 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z254 u14 14),Z3778,Z7835,(R Z254 u14 14)⟩,⟨Z1129,(R Z5376 u106 106),Z1129,Z1129⟩,⟨(R u110 Z1968 110),Z6402,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2843 117),Z7177,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z546,Z4218,Z546,Z546⟩,⟨Z1300,(R (R Z5624 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2213,Z6590,Z2213,Z2213⟩,⟨(R u57 Z2953 57),Z7301,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4456 u32 32) u96 96),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1495,Z5970,Z1495,Z1495⟩,⟨(R u103 Z2441 103),Z6782,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u124 Z3295 124),Z7451,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3639,Z7700,(R u4 Z149 4)⟩,⟨Z1023,(R (R Z5119 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u4 Z1836 4),Z6258,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),Z7013,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3823,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1172,Z5417,Z1172,Z1172⟩,⟨(R u103 Z2023 103),Z6462,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2883 u64 64),Z7197,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4282,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1335,(R (R Z5643 u32 32) u96 96),Z1335,Z1335⟩,⟨(R Z2241 u123 123),(R Z6650 u64 64),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u124 Z3091 124),(R Z7361 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z811,Z4491,Z811,Z811⟩,⟨Z1535,(R Z6026 u64 64),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6846,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3370,(R Z7473 u64 64),Z3370,Z3370⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3470,Z7528,(R u1 Z13 1)⟩,⟨Z901,Z4619,Z901,Z901⟩,⟨Z1680,Z6110,Z1680,Z1680⟩,⟨Z2613,Z6908,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z170 68),Z3712,Z7757,(R u68 Z170 68)⟩,⟨Z1087,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1087,Z1087⟩,⟨(R u117 Z1903 117),Z6316,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),Z7072,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3878,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1218,(R Z5566 u112 112),Z1218,Z1218⟩,⟨(R u103 Z2066 103),(R Z6530 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2909,Z7249,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4423 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5785 u106 106),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2321,Z6716,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7401,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,(R Z7596 u64 64),(R u65 Z30 65)⟩,⟨(R u91 Z948 91),(R Z4666 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1750,Z6162,Z1750,Z1750⟩,⟨Z2670,(R Z6931 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z212 65),Z3739,Z7801,(R u65 Z212 65)⟩,⟨Z1117,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1117,Z1117⟩,⟨(R Z1949 u46 46),Z6362,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2805,Z7131,Z2805,Z2805⟩⟩,⟨⟨Z464,Z4143,Z464,Z464⟩,⟨(R u121 Z1268 121),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2158 u46 46),Z6562,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2933 121),Z7280,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1469,(R Z5842 u112 112),Z1469,Z1469⟩,⟨Z2404,Z6761,Z2404,Z2404⟩,⟨(R Z3235 u64 64),Z7434,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,Z7675,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),Z5057,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z1803 103),Z6222,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u124 Z2709 124),Z6976,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u78 Z269 78),Z3784,(R Z7852 u64 64),(R u78 Z269 78)⟩,⟨Z1151,Z5385,Z1151,Z1151⟩,⟨(R u103 Z2007 103),Z6412,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2847 117),Z7182,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4236,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1313,(R (R Z5628 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2219,Z6602,Z2219,Z2219⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7306 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4464 u32 32) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1499,Z5986,Z1499,Z1499⟩,⟨Z2461,Z6787,Z2461,Z2461⟩,⟨Z3319,Z7455,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3645,(R Z7722 u64 64),(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),(R (R Z5123 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1851 68),Z6272,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),(R Z7030 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3829,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1179,(R (R Z5513 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u103 Z2027 103),Z6484,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2893,Z7212,Z2893,Z2893⟩⟩,⟨⟨(R u68 Z592 68),Z4291,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1339,(R (R Z5649 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2249,Z6662,Z2249,Z2249⟩,⟨(R u124 Z3095 124),Z7367,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4508,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1545 78),Z6038,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2573,(R Z6862 u64 64),Z2573,Z2573⟩,⟨Z3376,Z7480,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3491,Z7540,(R u1 Z17 1)⟩,⟨Z911,Z4630,Z911,Z911⟩,⟨(R u65 Z1700 65),Z6126,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2636,Z6912,Z2636,Z2636⟩⟩,⟨⟨(R u68 Z174 68),Z3719,Z7766,(R u68 Z174 68)⟩,⟨Z1095,(R (R Z5241 u32 32) u96 96),Z1095,Z1095⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6328,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2762 53),Z7080,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3882,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1230 u96 96),Z5583,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u57 Z2086 57),Z6538,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2916 57),Z7255,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5796 u112 112),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u110 Z2326 110),Z6725,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R Z3180 u64 64),Z7412,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,Z7640,(R u65 Z34 65)⟩,⟨(R u91 Z961 91),(R Z4672 u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1763 u106 106),Z6174,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2679,Z6937,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z219 65),Z3758,(R Z7807 u64 64),(R u65 Z219 65)⟩,⟨Z1121,(R (R Z5346 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u110 Z1955 110),Z6372,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u53 Z2810 53),Z7146,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4171,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2189,(R Z6568 u64 64),Z2189,Z2189⟩,⟨(R u121 Z2941 121),Z7290,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4447 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1473,Z5868,Z1473,Z1473⟩,⟨(R u15 Z2411 15),Z6765,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3247,Z7441,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3603,(R Z7681 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5078 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1818,(R Z6232 u64 64),Z1818,Z1818⟩,⟨(R u53 Z2722 53),(R Z6991 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3794,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1160,(R Z5398 u112 112),Z1160,Z1160⟩,⟨(R u103 Z2011 103),Z6426,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2866,Z7189,Z2866,Z2866⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4262 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1319,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1319,Z1319⟩,⟨Z2226,Z6620,Z2226,Z2226⟩,⟨(R u121 Z2979 121),Z7335,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4468 u32 32) u96 96),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1509,Z5998,Z1509,Z1509⟩,⟨(R Z2476 u46 46),Z6798,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3337,(R Z7460 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3665,(R Z7731 u64 64),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R Z5153 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),Z6286,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),Z7037,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3837,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1192,(R (R Z5517 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2042,(R Z6491 u64 64),Z2042,Z2042⟩,⟨Z2897,Z7220,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z613 15),Z4300,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u91 Z1370 91),(R Z5688 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2266 u60 60),(R Z6672 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R Z7376 u64 64),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨Z864,(R (R Z4562 u106 106) u112 112),Z864,Z864⟩,⟨(R u15 Z1567 15),Z6054,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2583,(R Z6883 u64 64),Z2583,Z2583⟩,⟨Z3384,(R Z7488 u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z7567,(R u65 Z22 65)⟩,⟨Z916,(R Z4649 u112 112),Z916,Z916⟩,⟨Z1724,Z6138,Z1724,Z1724⟩,⟨Z2649,Z6917,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z181 1),Z3727,Z7776,(R u1 Z181 1)⟩,⟨Z1104,(R (R Z5246 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1924,Z6340,Z1924,Z1924⟩,⟨(R u117 Z2782 117),Z7089,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3886,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1234 u96 96),(R (R (R Z5591 u32 32) u96 96) u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2123 121),Z6546,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),Z7262,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4435 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 Z1423 91),Z5812,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2347,Z6740,Z2347,Z2347⟩,⟨(R (R Z3184 u46 46) u64 64),Z7424,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3582,(R Z7651 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),Z4679,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1787 u39 39),Z6186,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2693,Z6943,Z2693,Z2693⟩⟩,⟨⟨(R Z249 u14 14),Z3762,(R Z7816 u64 64),(R Z249 u14 14)⟩,⟨Z1125,(R (R Z5351 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1963,Z6390,Z1963,Z1963⟩,⟨(R u117 Z2833 117),(R Z7171 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z523,(R (R Z4202 u32 32) u96 96),Z523,Z523⟩,⟨Z1288,(R (R Z5619 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2207,Z6580,Z2207,Z2207⟩,⟨(R (R u121 Z2945 121) u123 123),Z7296,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4452 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1478,Z5954,Z1478,Z1478⟩,⟨(R u15 Z2420 15),Z6773,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3260 u123 123),Z7445,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3632,Z7692,(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R (R Z5102 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),Z6242,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),Z7003,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3800,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1164,Z5404,Z1164,Z1164⟩,⟨(R u103 Z2016 103),(R Z6448 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2878,Z7193,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z577 68),Z4268,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1328,(R (R Z5638 u32 32) u96 96),Z1328,Z1328⟩,⟨(R Z2236 u123 123),Z6630,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z3013 57),Z7350,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4486 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1531,Z6010,Z1531,Z1531⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6823,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3353,Z7466,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3689,Z7745,(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R Z5177 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),Z6298,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2750 117),Z7048,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3861,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1204 u32 32),(R Z5542 u106 106),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2052 u39 39),Z6502,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2901,Z7232,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4371 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1378 91),(R (R Z5761 u106 106) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u124 Z2278 124),(R Z6686 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R Z3103 u123 123) 124),Z7386,(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨Z887,(R Z4570 u106 106),Z887,Z887⟩,⟨(R u91 Z1590 91),Z6070,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2601,Z6898,Z2601,Z2601⟩,⟨Z3417,Z7509,Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40658 ok40658)
