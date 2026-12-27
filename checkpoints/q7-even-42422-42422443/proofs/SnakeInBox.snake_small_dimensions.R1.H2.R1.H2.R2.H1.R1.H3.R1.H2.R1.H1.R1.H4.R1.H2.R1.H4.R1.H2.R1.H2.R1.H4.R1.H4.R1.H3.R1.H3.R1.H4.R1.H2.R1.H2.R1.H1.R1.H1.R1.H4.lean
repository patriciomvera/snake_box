import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s28367 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 15436406946) (lf 138546787041326) (lf 15436406946) (lf 15436406946)) (node (lf 121509793849541) (lf 1022420478901846028) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056429) (lf 7674566193072293806102) (lf 2056429) (lf 2056429))) (node (node (lf 1140973581) (lf 1035926877187244037) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 9298086853637220974644) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1022438073504071728) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859763) (lf 8560081968405024210970) (lf 1859763) (lf 1859763))) (node (node (lf 10404224882845061103626) (lf 86868935229470) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 68723570860085) (lf 9371864826031473524794) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241820749) (lf 7010555458514021908492) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 7674692301558441803812) (lf 3383707) (lf 3383707))) (node (node (lf 86441664369572064459407374) (lf 9297969755648862617644) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953940561512599404548) (lf 9371909873022863589454) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6241787937) (lf 8560081961807954444302) (lf 6241787937) (lf 6241787937)) (node (lf 3522863) (lf 8560226102284798001212) (lf 3522863) (lf 3522863)))) (node (node (node (lf 565253) (lf 3539303) (lf 565253) (lf 565253)) (node (lf 3959775267) (lf 113257214492718) (lf 3959775267) (lf 3959775267)) (node (lf 100949364644899552838074382) (lf 1022420479438716948) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501029) (lf 8191102048734865047574) (lf 8389501029) (lf 8389501029))) (node (node (lf 10134659219) (lf 1144030862041055237) (lf 10134659219) (lf 10134659219)) (node (lf 64325524332597) (lf 1026919678603984948) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038939215052822) (lf 1022438074309378108) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 15638143161) (lf 6789149504627947126816) (lf 15638143161) (lf 15638143161))) (node (node (lf 12684894363) (lf 9298077834343338311710) (lf 12684894363) (lf 12684894363)) (node (lf 1548461) (lf 8486466146488078221370) (lf 1548461) (lf 1548461)) (node (lf 6376087639) (lf 7674512145478718750734) (lf 6376087639) (lf 6376087639)) (node (lf 3260687) (lf 7674638259462424887334) (lf 3260687) (lf 3260687))) (node (node (lf 122608365592727) (lf 9297996777246626889772) (lf 122608365592727) (lf 122608365592727)) (node (lf 12027736546106338197510) (lf 9371972926716181774420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 8191327224318187470862) (lf 1876069) (lf 1876069)) (node (lf 3277113) (lf 8560289163674697580624) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1812062219) (lf 3391859) (lf 1812062219) (lf 1812062219)) (node (lf 95119232770189) (lf 126451354222638) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965261) (lf 1022413883174158368) (lf 7583965261) (lf 7583965261)) (node (lf 7584210991) (lf 7305766419586253045782) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295408787) (lf 7527046288075924013086) (lf 14295408787) (lf 14295408787)) (node (lf 34638441930791) (lf 1026932871938015286) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973401685) (lf 1022435876628267088) (lf 5973401685) (lf 5973401685)) (node (lf 8389566525) (lf 8560136014899087638560) (lf 8389566525) (lf 8389566525))) (node (node (lf 14832607381) (lf 8412697169198452523038) (lf 14832607381) (lf 14832607381)) (node (lf 11732696719070564040734) (lf 1144016568390123578) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825364418639) (lf 6051225688587089690638) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 7674692308155511570480) (lf 3277083) (lf 3277083))) (node (node (lf 12013838499) (lf 8412670155297269645356) (lf 12013838499) (lf 12013838499)) (node (lf 1777873) (lf 1144031961552912470) (lf 1777873) (lf 1777873)) (node (lf 57731273252903) (lf 7674638249566820237332) (lf 57731273252903) (lf 57731273252903)) (lf 3227973))) (node (node (node (lf 13758472331) (lf 3539325) (lf 13758472331) (lf 13758472331)) (node (lf 34637904994319) (lf 7822257255745224917044) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 1022424878559035428) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 8560280124589605617686) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410071) (lf 1144001175226794014) (lf 3825410071) (lf 3825410071)) (node (lf 34638710399003) (lf 1035953265466703926) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350171) (lf 7010438364923710062604) (lf 122610379350171) (lf 122610379350171)) (node (lf 140204511707326) (lf 8191345248612301635616) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 34636831121423) (lf 918828887084220460) (lf 34636831121423) (lf 34636831121423)) (node (lf 104466222612640) (lf 9298140910026889052236) (lf 104466222612640) (lf 104466222612640)) (node (lf 1144036915530023070) (lf 6936714440123032567822) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309861) (lf 8117414170323392626744) (lf 3309861) (lf 3309861))) (node (node (lf 98967590576290) (lf 9371981911925203976236) (lf 98967590576290) (lf 98967590576290)) (node (lf 14698504331) (lf 1144039658134306916) (lf 14698504331) (lf 14698504331)) (node (lf 1908967) (lf 8191291198819703324692) (lf 1908967) (lf 1908967)) (lf 3490127)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 7046766631) (lf 981886979388424238) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 1022431474018287628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958091) (lf 8560009908611962896406) (lf 1958091) (lf 1958091))) (node (node (lf 2214731789) (lf 954865381221548037) (lf 2214731789) (lf 2214731789)) (node (lf 3691405347) (lf 954862084565925940) (lf 3691405347) (lf 3691405347)) (node (lf 990909030104334484) (lf 1022420481854636088) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389566549) (lf 8560145018799807512602) (lf 8389566549) (lf 8389566549))) (node (node (lf 14698143899) (lf 7600896314765679738910) (lf 14698143899) (lf 14698143899)) (node (lf 12685107381) (lf 8486430117691059191866) (lf 12685107381) (lf 12685107381)) (node (lf 121510733455565) (lf 7010609501709550452748) (lf 121510733455565) (lf 121510733455565)) (node (lf 3260681) (lf 7674701308757696561188) (lf 3260681) (lf 3260681))) (node (node (lf 88521357582479) (lf 954857684640120876) (lf 88521357582479) (lf 88521357582479)) (node (lf 125907840311491) (lf 1026933972255146062) (lf 125907840311491) (lf 125907840311491)) (node (lf 729121) (lf 8191201123528620867598) (lf 729121) (lf 729121)) (node (lf 3375413) (lf 7969930293024530235454) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3359083) (lf 581639) (lf 581639)) (node (lf 11611234443) (lf 1135023662652096558) (lf 11611234443) (lf 11611234443)) (node (lf 122609439662223) (lf 1044959918052671508) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389500973) (lf 7969786155846221561878) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403111059) (lf 1135032458745249797) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 1135006070466281524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 1022424880303865918) (lf 119311441748119) (lf 119311441748119)) (node (lf 15571026104) (lf 6936768493214165762080) (lf 15571026104) (lf 15571026104))) (node (node (lf 14832328853) (lf 927828392173748254) (lf 14832328853) (lf 14832328853)) (node (lf 16980091053) (lf 8486484160886587736122) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 6124994650483552600078) (lf 6376054863) (lf 6376054863)) (node (lf 3195157) (lf 7674674288259443916838) (lf 3195157) (lf 3195157))) (node (node (lf 8191210140627843104918) (lf 7896125292435443646508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14430101703) (lf 1135023662652325972) (lf 14430101703) (lf 14430101703)) (node (lf 107598678076773038304280612) (lf 7010438369321756573716) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440955))) (node (node (node (lf 13624254603) (lf 3539315) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 139646433361966) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 1022425977802244128) (lf 1728595) (lf 1728595)) (node (lf 8523735119) (lf 8560145016600784257046) (lf 8523735119) (lf 8523735119))) (node (node (lf 30238650343447) (lf 774706004842872862) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 1144026463994478646) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1022438076188426328) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 8117423164328507850784) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990895282853200020) (lf 8486529181489698734110) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 140200551866527) (lf 9298086866831360507980) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699612375) (lf 7674539167076483022862) (lf 140202699612375) (lf 140202699612375)) (node (lf 3490079) (lf 8560145030894435418160) (lf 3490079) (lf 3490079))) (node (node (lf 1351717) (lf 9371900847131911159852) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 9298185953719744233562) (lf 5302231115) (lf 5302231115)) (node (lf 1071984270166999238) (lf 7674674278363839266836) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3227975))) (node (node (node (lf 25840603766799) (lf 3441023) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 837768494254080052) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1744981) (lf 1022439172210409508) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 7010483408616565243930) (lf 958563) (lf 958563))) (node (node (lf 5972893717) (lf 7822230222052832739358) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550600218) (lf 126451354222646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 6051225687487578062860) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1040509) (lf 7674593222366639472676) (lf 1040509) (lf 1040509))) (node (node (lf 34636696870935) (lf 94565516558380) (lf 34636696870935) (lf 34636696870935)) (node (lf 4765294659) (lf 9371972922318135263308) (lf 4765294659) (lf 4765294659)) (node (lf 778333) (lf 6936723447322287325198) (lf 778333) (lf 778333)) (node (lf 3260711) (lf 8117423177522647384120) (lf 3260711) (lf 3260711))) (node (node (lf 125356406571173) (lf 98959670804526) (lf 125356406571173) (lf 125356406571173)) (node (lf 42336231399437) (lf 9372081023002843512934) (lf 42336231399437) (lf 42336231399437)) (node (lf 893003) (lf 6051225692985136201750) (lf 893003) (lf 893003)) (lf 3424597)))) (node (node (node (node (lf 1597579) (lf 3391845) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 1144016568389681198) (lf 3825606697) (lf 3825606697)) (node (lf 1695823) (lf 1022413881966198798) (lf 1695823) (lf 1695823)) (node (lf 2056395) (lf 7231862349700968775702) (lf 2056395) (lf 2056395))) (node (node (lf 5436088337) (lf 1135009369000722437) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 963869283820683316) (lf 12148170899) (lf 12148170899)) (node (lf 65427317923927) (lf 882808887701962812) (lf 65427317923927) (lf 65427317923927)) (node (lf 7852433461) (lf 8560226083593100328986) (lf 7852433461) (lf 7852433461))) (node (node (lf 14698111115) (lf 8486340030305348829214) (lf 14698111115) (lf 14698111115)) (node (lf 103916399665325) (lf 8043735281518988918842) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832853197) (lf 8191210129628363997196) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 8191237164420267802660) (lf 3195149) (lf 3195149))) (node (node (lf 122606352326799) (lf 1135001672419295276) (lf 122606352326799) (lf 122606352326799)) (node (lf 15369674949) (lf 1144027563506401358) (lf 15369674949) (lf 15369674949)) (node (lf 827491) (lf 8117423154432903200782) (lf 827491) (lf 827491)) (node (lf 3522869) (lf 8117540274411494113342) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204817) (lf 3506539) (lf 204817) (lf 204817)) (node (lf 33538393350181) (lf 1144031961552699438) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297806) (lf 1022431474689376278) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906676909) (lf 7674674279463350894614) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 138546787516423) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 954865381221548086) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631447) (lf 1044959920871243838) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007707) (lf 8560081971703559094304) (lf 1007707) (lf 1007707))) (node (node (lf 10805747853) (lf 8412670147600688250910) (lf 10805747853) (lf 10805747853)) (node (lf 69823216705591) (lf 8486529196882861523002) (lf 69823216705591) (lf 69823216705591)) (node (lf 6375989279) (lf 7010438366023221690382) (lf 6375989279) (lf 6375989279)) (node (lf 3326229) (lf 7969849215037097885734) (lf 3326229) (lf 3326229))) (node (node (lf 2214846481) (lf 9298077842039919706156) (lf 2214846481) (lf 2214846481)) (node (lf 127008023109831) (lf 981902374027870294) (lf 127008023109831) (lf 127008023109831)) (node (lf 8707908163813707907236) (lf 7674566191972782178324) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244349))) (node (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 954862082686631988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586627) (lf 1022438072430329888) (lf 6107586627) (lf 6107586627)) (node (lf 16040911055) (lf 7674737329858134196246) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517438318590189256710) (lf 837756396002197534) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730988573316399126) (lf 1135023662652096566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232909840411) (lf 5903597691702104670220) (lf 52232909840411) (lf 52232909840411)) (node (lf 139104999932092) (lf 8117450185926272122912) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 1302559) (lf 1035914783230836766) (lf 1302559) (lf 1302559)) (node (lf 12819341473) (lf 9298113888429124780108) (lf 12819341473) (lf 12819341473)) (node (lf 140202699612319) (lf 6789122473134578204686) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244321) (lf 7674737344151785357360) (lf 3244321) (lf 3244321))) (node (node (lf 55528894341157) (lf 8412697176895033917484) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107521035) (lf 9371981937213971415130) (lf 6107521035) (lf 6107521035)) (node (lf 1908841) (lf 8117414150532183326740) (lf 1908841) (lf 1908841)) (lf 3391821))) (node (node (node (lf 81604190059559036492267526) (lf 86868935032837) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 7822338320538517733428) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 846767996055027750) (lf 51132995510293) (lf 51132995510293)) (node (lf 974931) (lf 8560009910810986151962) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 9297969747952281223198) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 1144052852273938486) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956382669815962) (lf 7674566187574735667212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 7010555471708161441828) (lf 3195139) (lf 3195139))) (node (node (lf 52231030431771) (lf 6862999537914772619308) (lf 52231030431771) (lf 52231030431771)) (node (lf 14161600707) (lf 1135019264605814860) (lf 14161600707) (lf 14161600707)) (node (lf 6376071201) (lf 8117315068041846112270) (lf 6376071201) (lf 6376071201)) (node (lf 3457325) (lf 7231979464182001549372) (lf 3457325) (lf 3457325))) (node (node (lf 56628540203047) (lf 1026919677798285358) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458639373) (lf 1022398488668962828) (lf 51132458639373) (lf 51132458639373)) (node (lf 909355) (lf 7674539171474529533974) (lf 909355) (lf 909355)) (lf 3359063)))) (node (node (node (node (lf 106663500726410) (lf 3408231) (lf 106663500726410) (lf 106663500726410)) (node (lf 3154485291) (lf 1135019264605519918) (lf 3154485291) (lf 3154485291)) (node (lf 52232104501263) (lf 1022431474152505358) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194661) (lf 6936723451720333836310) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812111379) (lf 1144026463994478597) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 981883682330198068) (lf 1482805) (lf 1482805)) (node (lf 65427317907527) (lf 1022431477239513148) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986798679) (lf 7674584212968361459744) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073901723) (lf 7600977379558972555294) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100906021037) (lf 9298113878533520130106) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980353237) (lf 8560226075896518934540) (lf 16980353237) (lf 16980353237)) (node (lf 3326221) (lf 8560280132286187012132) (lf 3326221) (lf 3326221))) (node (node (lf 122606218076303) (lf 7896044227642150830124) (lf 122606218076303) (lf 122606218076303)) (node (lf 47834057990211) (lf 981901274516242516) (lf 47834057990211) (lf 47834057990211)) (node (lf 1876195) (lf 8191246159524894654478) (lf 1876195) (lf 1876195)) (node (lf 3522871) (lf 8117540284307098763344) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3441009) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 1144034160575987758) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843434573) (lf 1022424877887946778) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 7674692293861860409366) (lf 1957999) (lf 1957999))) (node (node (lf 10182836929063844724740) (lf 1144052852273938439) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846777897163571348) (lf 1135009369000722486) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 972895731106496662) (lf 1022438074846249028) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056411) (lf 7674692299359418548256) (lf 2056411) (lf 2056411))) (node (node (lf 14832377997) (lf 8043744273325080887326) (lf 14832377997) (lf 14832377997)) (node (lf 34638307647519) (lf 1035930176393625658) (lf 34638307647519) (lf 34638307647519)) (node (lf 52232909938719) (lf 8117243010447808053262) (lf 52232909938719) (lf 52232909938719)) (node (lf 3277079) (lf 8560226090190170095654) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 8412643133699505373228) (lf 2617548835) (lf 2617548835)) (node (lf 1908935) (lf 9371972927815693402198) (lf 1908935) (lf 1908935)) (node (lf 65428391796839) (lf 7674584206371291693076) (lf 65428391796839) (lf 65428391796839)) (lf 3547567))) (node (node (node (lf 9887652990688889487364) (lf 3416479) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 1135006070465806388) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 1022413883442593828) (lf 14295916739) (lf 14295916739)) (node (lf 62129856913457) (lf 8560226081394077073430) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14362591383) (lf 963857187447619614) (lf 14362591383) (lf 14362591383)) (node (lf 1405154423445192728) (lf 1026940568519524406) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 104576584816600607743361050) (lf 8117234002149041668108) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523604031) (lf 8191291205416773091360) (lf 8523604031) (lf 8523604031))) (node (node (lf 52229017165851) (lf 1144001175227334686) (lf 52229017165851) (lf 52229017165851)) (node (lf 12685090993) (lf 9298122895628379537484) (lf 12685090993) (lf 12685090993)) (node (lf 140202699514015) (lf 7969714093854136991758) (lf 140202699514015) (lf 140202699514015)) (node (lf 3522851) (lf 8191345257408394657840) (lf 3522851) (lf 3522851))) (node (node (lf 99517413499043) (lf 8486529189186280128556) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758980235) (lf 1035953266137808996) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059760168) (lf 8560145015501272629268) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3359055))) (node (node (node (lf 113260302033034) (lf 1035922479140667397) (lf 113260302033034) (lf 113260302033034)) (node (lf 11215841098488869093392) (lf 918833287546896436) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400518164) (lf 1044959919260631078) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 679987) (lf 7010555466210603302938) (lf 679987) (lf 679987))) (node (node (lf 50029859659787) (lf 927828389891850270) (lf 50029859659787) (lf 50029859659787)) (node (lf 9224218816401005428890) (lf 8412634134196832010298) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369947) (lf 6936714439023520940044) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 7674674287159932289060) (lf 3326211) (lf 3326211))) (node (node (lf 52231030431759) (lf 7896017206044386557996) (lf 52231030431759) (lf 52231030431759)) (node (lf 55530505150531) (lf 9298113889528636407886) (lf 55530505150531) (lf 55530505150531)) (node (lf 6241853521) (lf 7674638246268285353998) (lf 6241853521) (lf 6241853521)) (node (lf 3408175) (lf 8560145037491505184828) (lf 3408175) (lf 3408175))) (node (node (lf 1368226) (lf 102258474139694) (lf 1368226) (lf 1368226)) (node (lf 100344827939107644646129676) (lf 1022407284762116108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 614443) (lf 6493974572352735019030) (lf 614443) (lf 614443)) (lf 3490135))))) (node (node (node (node (node (lf 286731) (lf 3473755) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 139646432886830) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 1022421578413490188) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941707) (lf 7969714098252183502870) (lf 1941707) (lf 1941707))) (node (node (lf 2214731791) (lf 98963563118597) (lf 2214731791) (lf 2214731791)) (node (lf 3691421747) (lf 8043735278220454035508) (lf 3691421747) (lf 3691421747)) (node (lf 990910679573217476) (lf 1022439173015715888) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1728691) (lf 8191201130125690634266) (lf 1728691) (lf 1728691))) (node (node (lf 10404368998033136959498) (lf 1134993975837900830) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 68723570860077) (lf 7822347331036307374138) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389369941) (lf 7674638245168773726220) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 8117414159328276348964) (lf 3178761) (lf 3178761))) (node (node (lf 88521357615255) (lf 9371756731943835041836) (lf 88521357615255) (lf 88521357615255)) (node (lf 11953940565910645915652) (lf 981897975981359182) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 761889) (lf 8191183109130111352846) (lf 761889) (lf 761889)) (node (lf 3211569) (lf 8117540273311982485564) (lf 3211569) (lf 3211569)))) (node (node (node (lf 122887) (lf 3178857) (lf 122887) (lf 122887)) (node (lf 3959775243) (lf 1135020364117164078) (lf 3959775243) (lf 3959775243)) (node (lf 122609573945543) (lf 1022424877485293588) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315693645) (lf 6936768487716607623190) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094675) (lf 1144030862041055239) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 9371972909123995729972) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 999902478013808700) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1900760) (lf 7010510433512864399392) (lf 1900760) (lf 1900760))) (node (node (lf 14832378011) (lf 9371864810638310735902) (lf 14832378011) (lf 14832378011)) (node (lf 16980091053) (lf 963872582355566650) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 8191020979543525720078) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 8117360117232259432486) (lf 3293455) (lf 3293455))) (node (node (lf 122608365592719) (lf 9371783753541599313964) (lf 122608365592719) (lf 122608365592719)) (node (lf 12027736550504384708614) (lf 1035944470044786772) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 59930430971941) (lf 8191345238716696985614) (lf 59930430971941) (lf 59930430971941)) (node (lf 3309881) (lf 8191345279398627213400) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9597722763) (lf 3424627) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 1135033558256893998) (lf 103915728511141) (lf 103915728511141)) (node (lf 7583965201) (lf 846764697520144416) (lf 7583965201) (lf 7583965201)) (node (lf 8523735143) (lf 7674701301061115166742) (lf 8523735143) (lf 8523735143))) (node (node (lf 14295670933) (lf 7822194193255813709854) (lf 14295670933) (lf 14295670933)) (node (lf 34638441930775) (lf 1035940071326974006) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384981) (lf 1022438075651555408) (lf 14564384981) (lf 14564384981)) (node (lf 8389501021) (lf 7231979448788838760480) (lf 8389501021) (lf 8389501021))) (node (node (lf 14832607373) (lf 981871587702292510) (lf 14832607373) (lf 14832607373)) (node (lf 12819325087) (lf 9372080998813587701818) (lf 12819325087) (lf 12819325087)) (node (lf 52232641437727) (lf 6493947546356924235790) (lf 52232641437727) (lf 52232641437727)) (node (lf 3408159) (lf 8191201142220318539824) (lf 3408159) (lf 3408159))) (node (node (lf 12013854883) (lf 8486457131592242069548) (lf 12013854883) (lf 12013854883)) (node (lf 1908945) (lf 9372081014206750490710) (lf 1908945) (lf 1908945)) (node (lf 108203214782563847118798918) (lf 8117360107336654782484) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342661))) (node (node (node (lf 13758734477) (lf 3359103) (lf 13758734477) (lf 13758734477)) (node (lf 34637770711055) (lf 7896044232040197341236) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569923) (lf 1022431475628900388) (lf 14698569923) (lf 14698569923)) (node (lf 7583965233) (lf 8560289131788860375062) (lf 7583965233) (lf 7583965233))) (node (node (lf 5972893719) (lf 810734797969588254) (lf 5972893719) (lf 5972893719)) (node (lf 33539064422427) (lf 125351842578486) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733439131) (lf 7231799293808627335180) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204511576254) (lf 8560280130087163756576) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 52229017165839) (lf 954857684640055340) (lf 52229017165839) (lf 52229017165839)) (node (lf 104466222547104) (lf 9371927886321861476428) (lf 104466222547104) (lf 104466222547104)) (node (lf 1144036915261587614) (lf 7674584203072756809742) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3162407) (lf 8191201146618365050936) (lf 3162407) (lf 3162407))) (node (node (lf 125355869642914) (lf 1135001672419770412) (lf 125355869642914) (lf 125355869642914)) (node (lf 8043708269824413548682) (lf 9372081021903331885156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908965) (lf 8560226080294565445652) (lf 1908965) (lf 1908965)) (lf 3539279)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1026922976333217838) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 1022435872064864268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958059) (lf 6125057705276382412822) (lf 1958059) (lf 1958059))) (node (node (lf 3288473613) (lf 1026922976333217797) (lf 3288473613) (lf 3288473613)) (node (lf 3691405331) (lf 9298113875234985246772) (lf 3691405331) (lf 3691405331)) (node (lf 990910679573102740) (lf 1022424879901212728) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8389566517) (lf 7969930273233320935450) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627475) (lf 7822257243650597011486) (lf 12550627475) (lf 12550627475)) (node (lf 12685107373) (lf 927843785336537146) (lf 12685107373) (lf 12685107373)) (node (lf 139103053766869) (lf 7674692288364302270476) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293449) (lf 8117423166527531106340) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282391) (lf 981879282806997036) (lf 105014166282391) (lf 105014166282391)) (node (lf 125908377182403) (lf 1035941171509903438) (lf 125908377182403) (lf 125908377182403)) (node (lf 663585) (lf 8560136005003482988558) (lf 663585) (lf 663585)) (node (lf 3424565) (lf 8117504245614475083838) (lf 3424565) (lf 3424565)))) (node (node (node (lf 139271) (lf 3391851) (lf 139271) (lf 139271)) (node (lf 12550758563) (lf 1144030862041055278) (lf 12550758563) (lf 12550758563)) (node (lf 131406606491791) (lf 1022413882503069718) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315497005) (lf 8117360108436166410262) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 126451354222597) (lf 12013723795) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 1144013269855240244) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110881991) (lf 936853182742134846) (lf 122610110881991) (lf 122610110881991)) (node (lf 15571026104) (lf 7674638256163890004000) (lf 15571026104) (lf 15571026104))) (node (node (lf 12684845197) (lf 9298086841542593069086) (lf 12684845197) (lf 12684845197)) (node (lf 1564735) (lf 981886980865081402) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 6493929531958414721038) (lf 8523604055) (lf 8523604055)) (node (lf 3227925) (lf 8117396146029278461990) (lf 3227925) (lf 3227925))) (node (node (lf 8191210140627843072142) (lf 8043699245025388494892) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503843527) (lf 1144030862041284692) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076771388835266596) (lf 7674521155976508391444) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473723))) (node (node (node (lf 10403045515) (lf 3252619) (lf 10403045515) (lf 10403045515)) (node (lf 103915460010125) (lf 1144052852273938478) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 936836690067718176) (lf 5839167571) (lf 5839167571)) (node (lf 8523735087) (lf 7674728322658879438870) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832447000599) (lf 9297933719155262193694) (lf 47832447000599) (lf 47832447000599)) (node (lf 65425170161703) (lf 113257214492726) (lf 65425170161703) (lf 65425170161703)) (node (lf 52233044189267) (lf 1022439175700070488) (lf 52233044189267) (lf 52233044189267)) (node (lf 139104127525053) (lf 8191210140623480274976) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 990895282853200012) (lf 1026907583976079390) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 139650796044446) (lf 9371873843126332932172) (lf 139650796044446) (lf 139650796044446)) (node (lf 122610245099679) (lf 8191048001141289992206) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522847) (lf 7674728336952530599984) (lf 3522847) (lf 3522847))) (node (node (lf 55528894275619) (lf 8043744281021662281772) (lf 55528894275619) (lf 55528894275619)) (node (lf 6107537483) (lf 9371972930014716657754) (lf 6107537483) (lf 6107537483)) (node (lf 1071984270166999206) (lf 8117396136133673811988) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3260743))) (node (node (node (lf 43432789811215) (lf 3473791) (lf 43432789811215) (lf 43432789811215)) (node (lf 91277957943850287122169870) (lf 9297996781644673400884) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 1044959919126413348) (lf 46734814781461) (lf 46734814781461)) (node (lf 958547) (lf 7674566195271317061658) (lf 958547) (lf 958547))) (node (node (lf 3825475609) (lf 8043591150937750011934) (lf 3825475609) (lf 3825475609)) (node (lf 94905178115550791936065562) (lf 1135033558256894006) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029675162) (lf 6493974566855176880140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1040497) (lf 8560036937906308562980) (lf 1040497) (lf 1040497))) (node (node (lf 52228882915351) (lf 1135001672419229740) (lf 52228882915351) (lf 52228882915351)) (node (lf 5570650179) (lf 1035940071998275660) (lf 5570650179) (lf 5570650179)) (node (lf 6376103969) (lf 7010510423617259749390) (lf 6376103969) (lf 6376103969)) (node (lf 3309863) (lf 8560145035292481929272) (lf 3309863) (lf 3309863))) (node (node (lf 1368103) (lf 837768490630152238) (lf 1368103) (lf 1368103)) (node (lf 51132727140421) (lf 1144052852273938544) (lf 51132727140421) (lf 51132727140421)) (node (lf 892971) (lf 6493947550754970746902) (lf 892971) (lf 892971)) (lf 3473749)))) (node (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 927853678659469358) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784583) (lf 846754801915494414) (lf 52232238784583) (lf 52232238784583)) (node (lf 1663147) (lf 7674584207470803320854) (lf 1663147) (lf 1663147))) (node (node (lf 5436219409) (lf 1135009369000722439) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 9298122882434240004148) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1022424880169648188) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 6936714450018637217824) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698373275) (lf 837756399626174494) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 8412670162993851039802) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 8117450174931155845132) (lf 16980353243) (lf 16980353243)) (node (lf 3244301) (lf 8117504231320823922724) (lf 3244301) (lf 3244301))) (node (node (lf 105014032031895) (lf 1144008871808253996) (lf 105014032031895) (lf 105014032031895)) (node (lf 125908377247941) (lf 9372081009808703979598) (lf 125908377247941) (lf 125908377247941)) (node (lf 843875) (lf 8191210130727875624974) (lf 843875) (lf 843875)) (node (lf 3408183) (lf 8191291225207982391364) (lf 3408183) (lf 3408183)))) (node (node (node (lf 335889) (lf 3539307) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 1026940568519524398) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092016033906830) (lf 999881587292880918) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484301) (lf 8117396137233185439766) (lf 16980484301) (lf 16980484301))) (node (node (lf 7748434236364146507923) (lf 139646433361925) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 981886979388424246) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 1022425980218163268) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007675) (lf 7010591498306157215776) (lf 1007675) (lf 1007675))) (node (node (lf 12684894357) (lf 954849989938020382) (lf 12684894357) (lf 12684894357)) (node (lf 34638576082975) (lf 1026922977138868282) (lf 34638576082975) (lf 34638576082975)) (node (lf 8523603999) (lf 7305586271203111387150) (lf 8523603999) (lf 8523603999)) (node (lf 3162391) (lf 8117423167627042734118) (lf 3162391) (lf 3162391))) (node (node (lf 1297054836638023696) (lf 9371864818334892130348) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1630405) (lf 9298140915524447191126) (lf 1630405) (lf 1630405)) (node (lf 1044961022799544484) (lf 8191075026037589147668) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3277117))) (node (node (node (lf 13624369291) (lf 3219847) (lf 13624369291) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 981883680853508148) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586579) (lf 1022439171941974048) (lf 6107586579) (lf 6107586579)) (node (lf 17114718415) (lf 7969930271034297679894) (lf 17114718415) (lf 17114718415))) (node (node (lf 10604437650) (lf 918821190502826014) (lf 10604437650) (lf 10604437650)) (node (lf 1515577) (lf 1144030862041055286) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961290) (lf 6936615359831718608908) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1139548160517701820) (lf 7674737335355692335136) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 18144022454295) (lf 9298194927933650157598) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819308721) (lf 9371900864724097204300) (lf 12819308721) (lf 12819308721)) (node (lf 140202699579599) (lf 6936696425724523053070) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277089) (lf 8117504237917893689392) (lf 3277089) (lf 3277089))) (node (node (lf 88253503491431971867082756) (lf 981879284283686956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893214411) (lf 1135026961187209306) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243941) (lf 8191201126827155750932) (lf 62129454243941) (lf 62129454243941)) (lf 3440973))) (node (node (node (lf 81605370651179753903570950) (lf 86868935032839) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 62125695688749) (lf 7896125296833490157620) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632900) (lf 1022424878693253158) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974899) (lf 6125057707475405668378) (lf 974899) (lf 974899))) (node (node (lf 32437673615379) (lf 9371756724247253647390) (lf 32437673615379) (lf 32437673615379)) (node (lf 9224227824150620029098) (lf 7600977394952135344186) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 8117288045344570212364) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 7674638258362913259556) (lf 3227907) (lf 3227907))) (node (node (lf 34636696838159) (lf 7527082324569524437036) (lf 34636696838159) (lf 34636696838159)) (node (lf 14161633475) (lf 1144026463994773580) (lf 14161633475) (lf 14161633475)) (node (lf 778321) (lf 8191102044336818536462) (lf 778321) (lf 778321)) (node (lf 3506477) (lf 7674701321951836094524) (lf 3506477) (lf 3506477))) (node (node (lf 88858040197222780681601030) (lf 98963563118638) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947140) (lf 1022399588180606988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811083) (lf 8191048005539336503318) (lf 811083) (lf 811083)) (lf 3408215)))) (node (node (node (node (lf 106501) (lf 3424615) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 1144026463994478638) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929465414) (lf 1022407285298987028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389533805) (lf 7010510428015306260502) (lf 8389533805) (lf 8389533805))) (node (node (lf 5570207763) (lf 1144026463994478599) (lf 5570207763) (lf 5570207763)) (node (lf 33538661834773) (lf 9298140896832749518900) (lf 33538661834773) (lf 33538661834773)) (node (lf 52232641372183) (lf 972880880249536572) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 8117306070738196004896) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539877081226) (lf 8043699237328807100446) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16980091067) (lf 9371900854828492554298) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 8191345237617185357836) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 6789194543922755797030) (lf 3162383) (lf 3162383))) (node (node (lf 122608365592731) (lf 8043618180232095678508) (lf 122608365592731) (lf 122608365592731)) (node (lf 56630151012419) (lf 9298140914424935563348) (lf 56630151012419) (lf 56630151012419)) (node (lf 1892579) (lf 8117504219226196017166) (lf 1892579) (lf 1892579)) (node (lf 3178809) (lf 8191327260602071187536) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 125351842578478) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535523155985) (lf 1022431474957811738) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211047) (lf 8191201127926667378710) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182981044251920580612) (lf 6641602572536254922782) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 828761849185206420) (lf 1144016568389681206) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 999917878962077846) (lf 1022439174357893188) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2056379) (lf 7969840204539308245024) (lf 2056379) (lf 2056379))) (node (node (lf 14832607393) (lf 963857189192777758) (lf 14832607393) (lf 14832607393)) (node (lf 69823216672815) (lf 9298194943326812946490) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451407) (lf 8191029986742780477454) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326231) (lf 6936804530807277813808) (lf 3326231) (lf 3326231))) (node (node (lf 87650737709102135901454371) (lf 927836088755142700) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1712325) (lf 1035945569556414550) (lf 1712325) (lf 1712325)) (node (lf 61029942616103) (lf 8117306064141126238228) (lf 61029942616103) (lf 61029942616103)) (lf 3359043))) (node (node (node (lf 9887797105876965343236) (lf 3441021) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941189349391) (lf 1144013269854765108) (lf 26941189349391) (lf 26941189349391)) (node (lf 14295916691) (lf 1022418281489170468) (lf 14295916691) (lf 14295916691)) (node (lf 7584194609) (lf 8117540252421261557782) (lf 7584194609) (lf 7584194609))) (node (node (lf 117658348609682) (lf 1035914782559289374) (lf 117658348609682) (lf 117658348609682)) (node (lf 1405154423310975000) (lf 119854284357686) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 104576584825607806998102042) (lf 8191020978444014092300) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 115457101795695841518534718) (lf 8560226086891635212320) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 18144022421519) (lf 9372080983420424912926) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685090977) (lf 9371909871923351961676) (lf 12685090977) (lf 12685090977)) (node (lf 1144036915530088654) (lf 8117288046444081840142) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3178789) (lf 8560280138883256778800) (lf 3178789) (lf 3178789))) (node (node (lf 125905692565667) (lf 1026915280557473836) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698537163) (lf 9298194966416557129828) (lf 14698537163) (lf 14698537163)) (node (lf 1621357445551800360) (lf 7674728321559367811092) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3408207))) (node (node (node (lf 13825597578) (lf 94565516541957) (lf 13825597578) (lf 13825597578)) (node (lf 11216124826914795094032) (lf 9371864822732938641460) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311307530389) (lf 1022420481317765168) (lf 119311307530389) (lf 119311307530389)) (node (lf 111830139851395718072385586) (lf 7674638252865355120666) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738740763) (lf 981871586225602590) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227823600260169882) (lf 8486421110491804434490) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294605) (lf 7010501415318493364236) (lf 51133398294605) (lf 51133398294605)) (node (lf 3416479) (lf 8117396144929766834212) (lf 3416479) (lf 3416479))) (node (node (lf 86441664369572614550798358) (lf 8043591158634331406380) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 55531042021443) (lf 8043744299713359953998) (lf 55531042021443) (lf 55531042021443)) (node (lf 761945) (lf 7969786151448175050766) (lf 761945) (lf 761945)) (node (lf 3440943) (lf 7969930291925018607676) (lf 3440943) (lf 3440943))) (node (node (lf 15436406946) (lf 112155286749230) (lf 15436406946) (lf 15436406946)) (node (lf 100344827939109294114897932) (lf 1022408384273760268) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 109412288176133264657432618) (lf 6789122477532624715798) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539287))))) (node (node (node (node (node (lf 548875) (lf 3490139) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 918836583665713198) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 1022424876948422668) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941675) (lf 8117288050842128351254) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 1135006070465789957) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 8412670159695316156468) (lf 3959857203) (lf 3959857203)) (node (lf 990910679573217428) (lf 1044959919931719728) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 137454121795762) (lf 7674701303260138422298) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 10671579275) (lf 1144001175226859550) (lf 10671579275) (lf 10671579275)) (node (lf 68723570810925) (lf 8043708259921224646714) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369933) (lf 8191147079233580695564) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 8191201135623248773156) (lf 3211529) (lf 3211529))) (node (node (lf 88521357615247) (lf 837764092583657516) (lf 88521357615247) (lf 88521357615247)) (node (lf 15369543875) (lf 9298140911126400680014) (lf 15369543875) (lf 15369543875)) (node (lf 729169) (lf 7010609502809062080526) (lf 729169) (lf 729169)) (node (lf 3244337) (lf 8191345264005464424508) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3228009) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 1144027563506122798) (lf 11611234467) (lf 11611234467)) (node (lf 114912858267791) (lf 1022431474555158548) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693613) (lf 7010555464011580047382) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013707411) (lf 1035947767908483077) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 1035926877858742324) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110882003) (lf 1044938474623098940) (lf 122610110882003) (lf 122610110882003)) (node (lf 1900728) (lf 7674593220167616217120) (lf 1900728) (lf 1900728))) (node (node (lf 10403094669) (lf 8043708244528061857822) (lf 10403094669) (lf 10403094669)) (node (lf 2072765) (lf 9298122885732774887482) (lf 2072765) (lf 2072765)) (node (lf 8523604059) (lf 5682272792713718054926) (lf 8523604059) (lf 8523604059)) (node (lf 3326223) (lf 8191147093527231856678) (lf 3326223) (lf 3326223))) (node (node (lf 7010483411371519295630) (lf 7600977387255553949740) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12027736550504854511622) (lf 9298194957620464107604) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731139018789) (lf 5903633724897170210836) (lf 57731139018789) (lf 57731139018789)) (lf 3359035))) (node (node (node (lf 10403029131) (lf 3473779) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 1144040757645852718) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448525) (lf 1022420480244023328) (lf 14027448525) (lf 14027448525)) (node (lf 7449927759) (lf 8117423158830949711894) (lf 7449927759) (lf 7449927759))) (node (node (lf 116560313360530) (lf 8043555122140730982430) (lf 116560313360530) (lf 116560313360530)) (node (lf 65425170178103) (lf 112157702848566) (lf 65425170178103) (lf 65425170178103)) (node (lf 1777879) (lf 1022439175163199568) (lf 1777879) (lf 1777879)) (node (lf 8389500989) (lf 7674701306558673305632) (lf 8389500989) (lf 8389500989))) (node (node (lf 846764701211852940) (lf 9298140884738121613342) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 17114325179) (lf 8412643151291691417676) (lf 17114325179) (lf 17114325179)) (node (lf 69825364418591) (lf 6936669404126758780942) (lf 69825364418591) (lf 69825364418591)) (node (lf 3440927) (lf 8560136023695180660784) (lf 3440927) (lf 3440927))) (node (node (lf 12013887651) (lf 954857686519414828) (lf 12013887651) (lf 12013887651)) (node (lf 1908953) (lf 8486529214475047567450) (lf 1908953) (lf 1908953)) (node (lf 108203214782563847118798886) (lf 8191147083631627206676) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162439))) (node (node (node (lf 112161729912970) (lf 3383707) (lf 112161729912970) (lf 112161729912970)) (node (lf 61027123585063) (lf 8043618184630142189620) (lf 61027123585063) (lf 61027123585063)) (node (lf 14698569875) (lf 1022435873675477028) (lf 14698569875) (lf 14698569875)) (node (lf 111225344864161882050265136) (lf 6493974574551758274586) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2214797333) (lf 6862999530218191224862) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665770) (lf 1135032458745249846) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245066907) (lf 7674521151578461880332) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148555359906676926) (lf 6494001601647080685604) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 52231030448159) (lf 981879282806931500) (lf 52231030448159) (lf 52231030448159)) (node (lf 104465954111648) (lf 8486529206778466173004) (lf 104465954111648) (lf 104465954111648)) (node (lf 6376104025) (lf 8191093037137563779086) (lf 6376104025) (lf 6376104025)) (node (lf 3211559) (lf 8560136028093227171896) (lf 3211559) (lf 3211559))) (node (node (lf 125356406513826) (lf 1144008871808729132) (lf 125356406513826) (lf 125356406513826)) (node (lf 1679437) (lf 1135033558256975974) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 8560289130689348747284) (lf 893027) (lf 893027)) (lf 3375445)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 102262098051118) (lf 3825541157) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 1022439170599796748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859787) (lf 6493992586751244533782) (lf 1859787) (lf 1859787))) (node (node (lf 5435957261) (lf 102262098051077) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 9371900851529957670964) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1022431476971077688) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 8117504225823265783834) (lf 7852564565) (lf 7852564565))) (node (node (lf 14698111123) (lf 8043618172535514284062) (lf 14698111123) (lf 14698111123)) (node (lf 1548475) (lf 9298086856935755857978) (lf 1548475) (lf 1548475)) (node (lf 14832853205) (lf 8191201122429109239820) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 8191210142822503530532) (lf 3326217) (lf 3326217))) (node (node (lf 122606352326807) (lf 1026915279751790636) (lf 122606352326807) (lf 122606352326807)) (node (lf 14295867589) (lf 9298194954321929224270) (lf 14295867589) (lf 14295867589)) (node (lf 12986931216839938277408) (lf 7674701296663068655630) (lf 12986931216839938277408) (lf 12986931216839938277408)) (node (lf 3473717) (lf 8191291221909447508030) (lf 3473717) (lf 3473717)))) (node (node (node (lf 204807) (lf 3441003) (lf 204807) (lf 204807)) (node (lf 12550758539) (lf 117655261069358) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297862) (lf 846759199962005526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484325) (lf 8191147084731138834454) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161207443) (lf 1135033558256893957) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 9372080995515052818484) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881943) (lf 1022431477373730878) (lf 122610110881943) (lf 122610110881943)) (node (lf 1024123) (lf 8117360113933724549152) (lf 1024123) (lf 1024123))) (node (node (lf 14832328845) (lf 9371873817837565493278) (lf 14832328845) (lf 14832328845)) (node (lf 34638576148527) (lf 9298140900131284402234) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376054815) (lf 6789077437138304417806) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 7010609516003201613862) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 8412634126500250615852) (lf 1318945) (lf 1318945)) (node (lf 118211393151171) (lf 9372081013107238862932) (lf 118211393151171) (lf 118211393151171)) (node (lf 1062977070778040516) (lf 8191029990041315360788) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3506491))) (node (node (node (lf 11476787339) (lf 3342711) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 837768490630168628) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 1022431475360464928) (lf 6107603027) (lf 6107603027)) (node (lf 7449731119) (lf 8117450180428713984022) (lf 7449731119) (lf 7449731119))) (node (node (lf 47832447049751) (lf 9371720695450234617886) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 1135020364117164086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52233044189211) (lf 1044959922884509788) (lf 52233044189211) (lf 52233044189211)) (node (lf 139105000063196) (lf 8560145022098342395936) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 990895282450497676) (lf 9298185920734395400222) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12819341497) (lf 8043735291414593568844) (lf 12819341497) (lf 12819341497)) (node (lf 140202699612367) (lf 8559982882616152113166) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178785) (lf 8117450194722365145136) (lf 3178785) (lf 3178785))) (node (node (lf 29140078370853) (lf 8412679162496524402732) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107553867) (lf 1035947768579670106) (lf 6107553867) (lf 6107553867)) (node (lf 1044962122311188646) (lf 8191183112428646236180) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3342663))) (node (node (node (lf 43433863553039) (lf 3506559) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122137102) (lf 9371783757939645825076) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51133264076869) (lf 1022413883576811558) (lf 51133264076869) (lf 51133264076869)) (node (lf 958515) (lf 7969714100451206758426) (lf 958515) (lf 958515))) (node (node (lf 5972959257) (lf 8412526032412612132894) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124557991190806554) (lf 138546787516470) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029609626) (lf 6936696424625011425292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1024113) (lf 6789194542823244169252) (lf 1024113) (lf 1024113))) (node (node (lf 34636696870927) (lf 1144008871808188460) (lf 34636696870927) (lf 34636696870927)) (node (lf 97322144410151951708749891) (lf 9298194953222417596492) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6376071249) (lf 7674593210272011567118) (lf 6376071249) (lf 6376071249)) (node (lf 3375405) (lf 8117504242315940200504) (lf 3375405) (lf 3375405))) (node (node (lf 30239724216359) (lf 954862082686615598) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 138001326563388) (lf 44535388872717) (lf 44535388872717)) (node (lf 909411) (lf 6936669408524805292054) (lf 909411) (lf 909411)) (lf 3490133)))) (node (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 1026932871938015278) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 1022424877082640398) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023323630321834) (lf 8117306065240637866006) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1204243) (lf 1035940071326973957) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 8412697181293080428596) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 891816086956720188) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 7010501426313609642016) (lf 8523800663) (lf 8523800663))) (node (node (lf 102815008776339) (lf 9297996769550045495326) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021045) (lf 8486457139288823463994) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103053717709) (lf 8191237151226128269324) (lf 139103053717709) (lf 139103053717709)) (node (lf 3260685) (lf 8191291207615796346916) (lf 3260685) (lf 3260685))) (node (node (lf 122606218076311) (lf 7527109346167288709164) (lf 122606218076311) (lf 122606218076311)) (node (lf 1026937276964839618) (lf 963886876006727764) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 811075) (lf 8560145012202737745934) (lf 811075) (lf 811075)) (node (lf 3424567) (lf 8560226106682844512324) (lf 3424567) (lf 3424567)))) (node (node (node (lf 335897) (lf 3285391) (lf 335897) (lf 335897)) (node (lf 33538393350157) (lf 119854284357678) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712209) (lf 1044959918186889238) (lf 1712209) (lf 1712209)) (node (lf 16980484269) (lf 8191183113528157863958) (lf 16980484269) (lf 16980484269))) (node (node (lf 1220629) (lf 139646433361927) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1026922976333217846) (lf 101716973625493) (lf 101716973625493)) (node (lf 999917878962176198) (lf 1022431477776384068) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2072827) (lf 7674674284960909033504) (lf 2072827) (lf 2072827))) (node (node (lf 14832378005) (lf 9298113863140357341214) (lf 14832378005) (lf 14832378005)) (node (lf 69823216705583) (lf 9298185936127558189114) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909938767) (lf 7674521152677973508110) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 8117504232420335550502) (lf 3211543) (lf 3211543))) (node (node (lf 1319071) (lf 7822347323339725979692) (lf 1319071) (lf 1319071)) (node (lf 1712327) (lf 9371927891819419615318) (lf 1712327) (lf 1712327)) (node (lf 1062975421309026468) (lf 6936714443421567451156) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3309887))) (node (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 1026919677798301748) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430150867) (lf 1044959918857977888) (lf 14430150867) (lf 14430150867)) (node (lf 139654017630414) (lf 8117504223624242528278) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 117658348609682) (lf 927828389891784734) (lf 117658348609682) (lf 117658348609682)) (node (lf 31339772813337) (lf 117655261069366) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357961242) (lf 7674485122781442850828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548160517701820) (lf 7969930276531855818784) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 18144022454287) (lf 9371981904228622581790) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819308705) (lf 8412679180088710447180) (lf 12819308705) (lf 12819308705)) (node (lf 122609976598687) (lf 7010483402019495477262) (lf 122609976598687) (lf 122609976598687)) (node (lf 3359011) (lf 8191291214212866113584) (lf 3359011) (lf 3359011))) (node (node (lf 88255274378863047984037892) (lf 9298140892434703007788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980291) (lf 1144034160576168026) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243881) (lf 8117423157731438084116) (lf 62129454243881) (lf 62129454243881)) (lf 3457357))) (node (node (node (lf 113810124955787) (lf 810742494416699397) (lf 113810124955787) (lf 113810124955787)) (node (lf 62125695688745) (lf 8043699249423435006004) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974726248130400632852) (lf 1022425978204897318) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 6493992588950267789338) (lf 811091) (lf 811091))) (node (node (lf 50029859659795) (lf 837756396002263070) (lf 50029859659795) (lf 50029859659795)) (node (lf 9224227824150620029082) (lf 7896125300132025040954) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869909) (lf 8191075021639542636556) (lf 6241869909) (lf 6241869909)) (node (lf 3260675) (lf 8191147092427720228900) (lf 3260675) (lf 3260675))) (node (node (lf 52228882882575) (lf 7600869300864496861228) (lf 52228882882575) (lf 52228882882575)) (node (lf 8338874188302428700867) (lf 9372081008709192351820) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376005665) (lf 6936768483318561112078) (lf 6376005665) (lf 6376005665)) (node (lf 3522861) (lf 8117423179721670639676) (lf 3522861) (lf 3522861))) (node (node (lf 88859811084653856798556166) (lf 1135006070465789998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344237589254090412032012) (lf 1022401787203895308) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 811051) (lf 8559982887014198624278) (lf 811051) (lf 811051)) (lf 3424599)))) (node (node (node (node (lf 172037) (lf 3457383) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 981897974504865838) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465358) (lf 1022418280415428628) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194637) (lf 7674593214670058078230) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812127763) (lf 1035944469373550597) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286629) (lf 9371927873127721943092) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151174) (lf 1022435875286089788) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 8191093047033168429088) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805797013) (lf 8412634118803669221406) (lf 10805797013) (lf 10805797013)) (node (lf 1548469) (lf 8043744288718243676218) (lf 1548469) (lf 1548469)) (node (lf 1135028616763703500) (lf 5534689832924518449166) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3211535) (lf 6936768496512700645414) (lf 3211535) (lf 3211535))) (node (node (lf 105014031999119) (lf 8412553061706957799468) (lf 105014031999119) (lf 105014031999119)) (node (lf 56630687948871) (lf 9371927890719907987540) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859779) (lf 8191291195521168441358) (lf 1859779) (lf 1859779)) (node (lf 3211577) (lf 8191345275000580702288) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1812045835) (lf 3482023) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 1135032458745249838) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7583965263) (lf 1022407286104293408) (lf 7583965263) (lf 7583965263)) (node (lf 8523751535) (lf 8560136009401529499670) (lf 8523751535) (lf 8523751535))) (node (node (lf 10182981059645284720644) (lf 774706000950558750) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 846776247694688404) (lf 963882476215304246) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 999917328870719638) (lf 1044959921273897028) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 8117414157129253093408) (lf 2072701) (lf 2072701))) (node (node (lf 12684796045) (lf 9298122870339612098590) (lf 12684796045) (lf 12684796045)) (node (lf 69823216672799) (lf 9371981919621785370682) (lf 69823216672799) (lf 69823216672799)) (node (lf 52232909873183) (lf 8559964868217642598414) (lf 52232909873183) (lf 52232909873183)) (node (lf 3162395) (lf 7674674293757002055728) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 7896161321232462676012) (lf 11208532131) (lf 11208532131)) (node (lf 1777861) (lf 9298194958719975735382) (lf 1777861) (lf 1777861)) (node (lf 65427989127239) (lf 8191093040436098662420) (lf 65427989127239) (lf 65427989127239)) (lf 3178821))) (node (node (node (lf 9887797121270329483268) (lf 3473789) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34637904994343) (lf 7527109350565335220276) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698602707) (lf 846766896543399972) (lf 14698602707) (lf 14698602707)) (node (lf 7584161873) (lf 8191327228716233981974) (lf 7584161873) (lf 7584161873))) (node (node (lf 1677910037) (lf 86868935163934) (lf 1677910037) (lf 1677910037)) (node (lf 1515701) (lf 1135026961187029046) (lf 1515701) (lf 1515701)) (node (lf 122610379350227) (lf 5903633720499123699724) (lf 122610379350227) (lf 122610379350227)) (node (lf 140203773386943) (lf 8117540257918819696672) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 34636831121431) (lf 810742494416715820) (lf 34636831121431) (lf 34636831121431)) (node (lf 12416589985) (lf 8412697194487219961932) (lf 12416589985) (lf 12416589985)) (node (lf 1004422578034032798) (lf 8191075022739054264334) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195173) (lf 8560289146082511536176) (lf 3195173) (lf 3195173))) (node (node (lf 125906229436579) (lf 9298185928430976794668) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893197963) (lf 9371981942711529554020) (lf 13893197963) (lf 13893197963)) (node (lf 1621357445551783976) (lf 8117450179329202356244) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3440975))) (node (node (node (lf 13825720463) (lf 1135001672419213317) (lf 13825720463) (lf 13825720463)) (node (lf 11216124826914660876304) (lf 8043708256622689763380) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 121510599237829) (lf 1022424879364341808) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056419) (lf 8117360110635189665818) (lf 2056419) (lf 2056419))) (node (node (lf 50031738707987) (lf 1026907583170396190) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548349) (lf 918836586081779770) (lf 1548349) (lf 1548349)) (node (lf 68725718605909) (lf 7674584201973245181964) (lf 68725718605909) (lf 68725718605909)) (node (lf 3514795) (lf 8191183121224739258404) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550798350) (lf 8486313016404165951532) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 55531042086981) (lf 963883577471844430) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241853473) (lf 8117360104038119899150) (lf 6241853473) (lf 6241853473)) (node (lf 3457327) (lf 8117504244514963456060) (lf 3457327) (lf 3457327))) (node (node (lf 15436406946) (lf 125351036895278) (lf 15436406946) (lf 15436406946)) (node (lf 114912724082885) (lf 1022413881831981068) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958125) (lf 6936696430122569564182) (lf 1958125) (lf 1958125)) (lf 3359067))))) (node (node (node (node (node (lf 286739) (lf 3539291) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 954865381221548078) (lf 3825541159) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 1022425976460066828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958115) (lf 8191075027137100775446) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 918836583665713157) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 8486457135990288580660) (lf 3959873587) (lf 3959873587)) (node (lf 972894631594852500) (lf 846777891659677752) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8389566565) (lf 8191210137324945391642) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550660251) (lf 7527109338470707314718) (lf 12550660251) (lf 12550660251)) (node (lf 1423171021246464044) (lf 8412643141396086767674) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 68725718556749) (lf 8560081960708442816524) (lf 68725718556749) (lf 68725718556749)) (node (lf 3227913) (lf 7231979450987862016036) (lf 3227913) (lf 3227913))) (node (node (lf 122606352326811) (lf 918828887084285996) (lf 122606352326811) (lf 122606352326811)) (node (lf 117111747289283) (lf 9371927887421373104206) (lf 117111747289283) (lf 117111747289283)) (node (lf 5973352481) (lf 7674692289463813898254) (lf 5973352481) (lf 5973352481)) (node (lf 3309873) (lf 7674728344649111994430) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3309929) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 116555749425198) (lf 12550774955) (lf 12550774955)) (node (lf 122609573945487) (lf 1022439171136667668) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389501005) (lf 7674638250666331865110) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161191059) (lf 1035953265466703877) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 9298194940028278063156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 1044959920737026108) (lf 119311441748167) (lf 119311441748167)) (node (lf 1769656) (lf 8191102054232423186464) (lf 1769656) (lf 1769656))) (node (node (lf 12684845205) (lf 8486430102297896402974) (lf 12684845205) (lf 12684845205)) (node (lf 16980091061) (lf 8412697184591615311930) (lf 16980091061) (lf 16980091061)) (node (lf 6376087583) (lf 5903633721598635327502) (lf 6376087583) (lf 6376087583)) (node (lf 3178773) (lf 8560081975002093977638) (lf 3178773) (lf 3178773))) (node (node (lf 8191075032088930599054) (lf 7822338316140471222316) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14430036163) (lf 9371981933915436531796) (lf 14430036163) (lf 14430036163)) (node (lf 107598678076773038304280644) (lf 6789077440436839301140) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391803))) (node (node (node (lf 11476770955) (lf 3506547) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511117) (lf 138546787516462) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027440332) (lf 1022424878290599968) (lf 14027440332) (lf 14027440332)) (node (lf 7449927727) (lf 8191210135125922136086) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 8412490003615593103390) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 1135019264605519926) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777877) (lf 1044959922079203408) (lf 1777877) (lf 1777877)) (node (lf 8389369917) (lf 7969849211738563002400) (lf 8389369917) (lf 8389369917))) (node (node (lf 990879889287708812) (lf 9371927861033094037534) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17114325151) (lf 927853680941187148) (lf 17114325151) (lf 17114325151)) (node (lf 122610245099727) (lf 7010456380421731205134) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473695) (lf 8117423173124600873008) (lf 3473695) (lf 3473695))) (node (node (lf 8338730055520019054755) (lf 9298113870836938735660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1026940569324912730) (lf 1663051) (lf 1663051)) (node (lf 108203214782563297027211302) (lf 8560081965106489327636) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211591))) (node (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 8412553066105004310580) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8043744303020015894674) (lf 1022438072698765348) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974965) (lf 6936696432321592819738) (lf 974965) (lf 974965))) (node (node (lf 3825410069) (lf 7527082316872943042590) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665754) (lf 1144039658134208566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245001371) (lf 8117243009348296425484) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523849841) (lf 6936723459416915230756) (lf 8523849841) (lf 8523849841))) (node (node (lf 17044242358287) (lf 1026915279751725100) (lf 17044242358287) (lf 17044242358287)) (node (lf 103366442483872) (lf 1026932872743518284) (lf 103366442483872) (lf 103366442483872)) (node (lf 6376104017) (lf 6494001589552452780046) (lf 6376104017) (lf 6376104017)) (node (lf 3227943) (lf 7674701319752812838968) (lf 3227943) (lf 3227943))) (node (node (lf 1026919682631049378) (lf 9372080991117006307372) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 51132458688581) (lf 1144040757645934694) (lf 51132458688581) (lf 51132458688581)) (node (lf 1007725) (lf 5903651740395191353366) (lf 1007725) (lf 1007725)) (lf 3391829)))) (node (node (node (node (lf 1335435) (lf 3375461) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 1135009369000722478) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 1044959917515800588) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859755) (lf 6936714444521079078934) (lf 1859755) (lf 1859755))) (node (node (lf 3288604689) (lf 102262098051079) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 8043744285419708792884) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721043) (lf 855787289937690684) (lf 52232775721043) (lf 52232775721043)) (node (lf 7852564533) (lf 8191291202118238208026) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627467) (lf 8412553054010376405022) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 7896161328929044070458) (lf 16980091067) (lf 16980091067)) (node (lf 139103053766861) (lf 7674701295563557027852) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178765) (lf 7674728330355460833316) (lf 3178765) (lf 3178765))) (node (node (lf 105014166282383) (lf 94565516623916) (lf 105014166282383) (lf 105014166282383)) (node (lf 15369609413) (lf 1135020364117442638) (lf 15369609413) (lf 15369609413)) (node (lf 1859683) (lf 7969849201842958352398) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 8560226103384309628990) (lf 3506485) (lf 3506485)))) (node (node (node (lf 204805) (lf 3457387) (lf 204805) (lf 204805)) (node (lf 1417261) (lf 1135024762163740718) (lf 1417261) (lf 1417261)) (node (lf 8781587041621250719886) (lf 1022424877619511318) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906676941) (lf 8560081966206000955414) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 138546787516421) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 918836583665713206) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 999903577525436478) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 8191147090228696973344) (lf 1040507) (lf 1040507))) (node (node (lf 14832607387) (lf 8043735266125826129950) (lf 14832607387) (lf 14832607387)) (node (lf 34638576148511) (lf 9371927876426256826426) (lf 34638576148511) (lf 34638576148511)) (node (lf 8523604047) (lf 6936651389728249266190) (lf 8523604047) (lf 8523604047)) (node (lf 3293461) (lf 7674701309857208188966) (lf 3293461) (lf 3293461))) (node (node (lf 2214846489) (lf 918828889500385324) (lf 2214846489) (lf 2214846489)) (node (lf 127008023044291) (lf 8412697199984778100822) (lf 127008023044291) (lf 127008023044291)) (node (lf 1062977070778040484) (lf 6789122476433113088020) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3522875))) (node (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 918833285130797108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 1022435873407041568) (lf 6107619411) (lf 6107619411)) (node (lf 17114718439) (lf 8191237156723686408214) (lf 17114718439) (lf 17114718439))) (node (node (lf 84022336846697872777953286) (lf 86865042849822) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855638) (lf 116555749425206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232909905947) (lf 1044959923018727518) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105000063164) (lf 7674728328156437577760) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 990895282853150860) (lf 9371972897029367824414) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12819341489) (lf 954875278705459276) (lf 12819341489) (lf 12819341489)) (node (lf 122610245034143) (lf 6493974567954688507918) (lf 122610245034143) (lf 122610245034143)) (node (lf 3211553) (lf 8560172052492199690288) (lf 3211553) (lf 3211553))) (node (node (lf 55528894308389) (lf 9298122878036193493036) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107521091) (lf 9298194960918998990938) (lf 6107521091) (lf 6107521091)) (node (lf 1071983720075411622) (lf 7674692292762348781588) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375437))) (node (node (node (lf 43433863667727) (lf 3539327) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 7600977391653600460852) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972254741) (lf 792724802137096230) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 8191075029336124031002) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 810734801861902366) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559987) (lf 139646433361974) (lf 105016045559987) (lf 105016045559987)) (node (lf 9224362949183415074970) (lf 7231844329804901122060) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162371) (lf 6936768495413189017636) (lf 3162371) (lf 3162371))) (node (node (lf 52228882915343) (lf 810742494550982700) (lf 52228882915343) (lf 52228882915343)) (node (lf 14161584323) (lf 9371981929517390020684) (lf 14161584323) (lf 14161584323)) (node (lf 778329) (lf 7969741115451901263886) (lf 778329) (lf 778329)) (node (lf 3440941) (lf 8191291218610912624696) (lf 3440941) (lf 3440941))) (node (node (lf 30239724199971) (lf 981883680853491758) (lf 30239724199971) (lf 30239724199971)) (node (lf 51132727140365) (lf 1022395190134030348) (lf 51132727140365) (lf 51132727140365)) (node (lf 909387) (lf 7010456384819777716246) (lf 909387) (lf 909387)) (lf 3539285)))) (node (node (node (node (lf 1597603) (lf 3506533) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 112157702848558) (lf 1400875) (lf 1400875)) (node (lf 52232104534031) (lf 936826794463068174) (lf 52232104534031) (lf 52232104534031)) (node (lf 1941613) (lf 8191093041535610290198) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 1135019264605519877) (lf 1543675923) (lf 1543675923)) (node (lf 837768498751226002) (lf 8486484157588052852788) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 47834326425623) (lf 936852083230507068) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800631) (lf 7231862355198526914592) (lf 8523800631) (lf 8523800631))) (node (node (lf 102815008776331) (lf 9371783745845017919518) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685107373) (lf 954865383100809274) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 8191291194421656813580) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 8560226089090658467876) (lf 3293453) (lf 3293453))) (node (node (lf 105014032031887) (lf 7822257251347178405932) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 8412697198885266473044) (lf 1630279) (lf 1630279)) (node (lf 811043) (lf 7674737325460087685134) (lf 811043) (lf 811043)) (node (lf 3473719) (lf 8191345268403510935620) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9740061028098951397380) (lf 3375473) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 33538124849165) (lf 1135026961187029038) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465229) (lf 846761398985261082) (lf 5436465229) (lf 5436465229)) (node (lf 15906480301) (lf 7010609507207108591638) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801155093) (lf 1144052852273938437) (lf 46732801155093) (lf 46732801155093)) (node (lf 846777897163571364) (lf 102262098051126) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 999917878962176150) (lf 1022435875822960708) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2089211) (lf 8191183119025716002848) (lf 2089211) (lf 2089211))) (node (node (lf 12684894349) (lf 9371900839435329765406) (lf 12684894349) (lf 12684894349)) (node (lf 69823216705567) (lf 9371972912422530613306) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451415) (lf 7969669057857863204878) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 8191291208715307974694) (lf 3227927) (lf 3227927))) (node (node (lf 1335331) (lf 8043708252224643252268) (lf 1335331) (lf 1335331)) (node (lf 1777863) (lf 1026938370301657174) (lf 1777863) (lf 1777863)) (node (lf 1892455) (lf 7231862348601457147924) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 98963563135028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 1022408385884373028) (lf 14698586323) (lf 14698586323)) (node (lf 62129856913489) (lf 8191291199919214952470) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14362534034) (lf 954849988058660894) (lf 14362534034) (lf 14362534034)) (node (lf 11511025036863824265240) (lf 1135024762163740726) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608357357895706) (lf 6051198665889813790732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089087) (lf 8117504229121800667168) (lf 2089087) (lf 2089087))) (node (node (lf 34636831121435) (lf 1134993975838375966) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819243169) (lf 963882477960216652) (lf 12819243169) (lf 12819243169)) (node (lf 140202699579551) (lf 7674566188674247294990) (lf 140202699579551) (lf 140202699579551)) (node (lf 3457315) (lf 8560226095687728234544) (lf 3457315) (lf 3457315))) (node (node (lf 88255274414891845003001860) (lf 9371927868729675431980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698520779) (lf 9372081016405773746266) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227497) (lf 8191210134026410508308) (lf 62129454227497) (lf 62129454227497)) (lf 3490125))) (node (node (node (lf 10604372106) (lf 837764092583575557) (lf 10604372106) (lf 10604372106)) (node (lf 62125695672361) (lf 8412634130898297126964) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726246480931749908) (lf 1022431475763118118) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811059) (lf 6936714446720102334490) (lf 811059) (lf 811059))) (node (node (lf 32437673615371) (lf 918821190502891550) (lf 32437673615371) (lf 32437673615371)) (node (lf 9224227824150619963546) (lf 8043699252721969889338) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869901) (lf 6125057699778824273932) (lf 6241869901) (lf 6241869901)) (node (lf 3293443) (lf 8560081973902582349860) (lf 3293443) (lf 3293443))) (node (node (lf 52231030431767) (lf 7822230229749414133804) (lf 52231030431767) (lf 52231030431767)) (node (lf 1613893) (lf 954876378217087054) (lf 1613893) (lf 1613893)) (node (lf 778273) (lf 7010555459613533536270) (lf 778273) (lf 778273)) (node (lf 3359023) (lf 8191210156016643063868) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120685952419553286) (lf 1144013269854748718) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939109294114947084) (lf 1022405085738827788) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007691) (lf 6125039690877872898070) (lf 1007691) (lf 1007691)) (lf 3473751)))) (node (node (node (node (lf 303109) (lf 3506535) (lf 303109) (lf 303109)) (node (lf 3154468875) (lf 1035941170838618158) (lf 3154468875) (lf 3154468875)) (node (lf 100949364644900102929432590) (lf 846758100450377748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194605) (lf 8117315072439892623382) (lf 7584194605) (lf 7584194605))) (node (node (lf 5570224147) (lf 1135023662652096517) (lf 5570224147) (lf 5570224147)) (node (lf 33538930286613) (lf 8486529193584326639668) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151126) (lf 990895278759051324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798732086115580952630) (lf 6494001599448057430048) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10805797005) (lf 918821192918990878) (lf 10805797005) (lf 10805797005)) (node (lf 16980091061) (lf 8412679170193105797178) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 5903624714399380570126) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 7305703377987562766374) (lf 3244303) (lf 3244303))) (node (node (lf 122606218043535) (lf 837764096207568940) (lf 122606218043535) (lf 122606218043535)) (node (lf 12027664488512300269574) (lf 1026937270790029396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1859747) (lf 8560226076996030562318) (lf 1859747) (lf 1859747)) (node (lf 3227961) (lf 8560280156475442823248) (lf 3227961) (lf 3227961)))) (node (node (node (lf 2885787659) (lf 3359091) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292621) (lf 1144039658134208558) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465169) (lf 1022408385615937568) (lf 5436465169) (lf 5436465169)) (node (lf 7584211023) (lf 7231979443291280621590) (lf 7584211023) (lf 7584211023))) (node (node (lf 12147925139) (lf 6862963501421172195358) (lf 12147925139) (lf 12147925139)) (node (lf 846777897163456660) (lf 981896874993221686) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1777753) (lf 1022431477910601798) (lf 1777753) (lf 1777753)) (node (lf 8389566557) (lf 8191201133424225517600) (lf 8389566557) (lf 8389566557))) (node (node (lf 14832279693) (lf 9371909846634584522782) (lf 14832279693) (lf 14832279693)) (node (lf 69823216607263) (lf 1135009369001164858) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825364451359) (lf 5903651735997144842254) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244315) (lf 7010609521500759752752) (lf 3244315) (lf 3244315))) (node (node (lf 11476967587) (lf 8043735273822407524396) (lf 11476967587) (lf 11476967587)) (node (lf 1908933) (lf 1135024762163953750) (lf 1908933) (lf 1908933)) (node (lf 65427989127207) (lf 6936768486617095995412) (lf 65427989127207) (lf 65427989127207)) (lf 3195205))) (node (node (node (lf 11610988683) (lf 3506557) (lf 11610988683) (lf 11610988683)) (node (lf 26941189316623) (lf 7600896326860307644468) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 1022420480512458788) (lf 14430134467) (lf 14430134467)) (node (lf 7584161841) (lf 8191345243114743496726) (lf 7584161841) (lf 7584161841))) (node (node (lf 2214797335) (lf 1134993975837835294) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 1144034160575987766) (lf 1531963) (lf 1531963)) (node (lf 122610379350219) (lf 6936651388628737638412) (lf 122610379350219) (lf 122610379350219)) (node (lf 140204511707358) (lf 8191327234213792120864) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 52229017165847) (lf 94561624244268) (lf 52229017165847) (lf 52229017165847)) (node (lf 104466222612656) (lf 981896876469731404) (lf 104466222612656) (lf 104466222612656)) (node (lf 1144036915530088606) (lf 8560009904213916385294) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3260709) (lf 7674692312553558081592) (lf 3260709) (lf 3260709))) (node (node (lf 125906229502117) (lf 9371972904725949218860) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698504387) (lf 1135032458745348196) (lf 14698504387) (lf 14698504387)) (node (lf 15638257893) (lf 8191237155624174780436) (lf 15638257893) (lf 15638257893)) (lf 3457359))) (node (node (node (lf 113260302033034) (lf 139646432821255) (lf 113260302033034) (lf 113260302033034)) (node (lf 1450156) (lf 927840486801653812) (lf 1450156) (lf 1450156)) (node (lf 121510599237781) (lf 1022431476434206768) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859795) (lf 8191147086930162090010) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707979) (lf 1035914782559354910) (lf 50031738707979) (lf 50031738707979)) (node (lf 33539064504365) (lf 9298077849736501100602) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605901) (lf 8191093036038052151308) (lf 68725718605901) (lf 68725718605901)) (node (lf 3547567) (lf 7010609514903689986084) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550765582) (lf 810742498443296812) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11953868503918561476612) (lf 9298122896727891165262) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 761937) (lf 8191147080333092323342) (lf 761937) (lf 761937)) (node (lf 3506479) (lf 8191291220809935880252) (lf 3506479) (lf 3506479))) (node (node (lf 1884327) (lf 7516635182) (lf 1884327) (lf 1884327)) (node (lf 121510062301387) (lf 846753702403866636) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941731) (lf 7010483406417541988374) (lf 1941731) (lf 1941731)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p28367 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183c30680552069431e78e8f3b058e388a7d6c04500c91f863578649083a1b6c7d687e0a18b1ac43598b2ca18718940e88238a18314cc2928944a17f1ac43578bd697b716442c98bdaa17b0f2421b841c8b5b3f3c2d650bb89861a9a74dced10b4a3a6a1eec455090d01d61ee807500a942e61db83bd06e942de22b8684a16b131c35150b38b26191c34d81f10b890b6607382d8a16340a413450af8b22203c3c485a9054e1744856c2d30d4942ae34386210b221ab4407878910aa16ac15684710d9142a63c68771907a1dc2853c3cd1f653ef610e8fbca14b09c413447df907a1f7a253c4a70d09428e14b8684a1431acc10e832d05c9205640a883d0f19427e409884f0edd3b1676285851d8d42763be87aa9fdb3fb433d502b8c8e1a6c0f8902b04d91dde4328776a12300dc848805ca137404c1f9481b9036213c3ee5099898612d284bc83d10291c1e4258707006d41e601b907903a54256409884f10b51cce428873290832164420867a8e53214c394509393060c044d15091a1021c12391c78710121c8a847c09701a1401e29085230a4a2e025bdcb7b176a14a45c34b7b8a5614bc5bd4b9b973613d427b8b5097372d842808b9a8e23401c388508d8676283a83ecab920fa2bc2845c6930d362bc2844c285050e29623cac84f0f29421e3478843909e210c33d471b90a21c6a842c81d0f55420e1968af0a03f1a6424e901f0b8542064298710a0ff0cc483ec33514012ebe2928baea0f700dc0ea90798eba1c1283bcfbf0f251b5635a85190da93f760838fdca0eb0a5414983d48feb1ac414380fb1f9a13543d7c7af0f72201a3a3c747083e16142c584a102fe1fd442787448e8f1f743ef884f107a1fd43a384a10b1205fa839c6b70c9e1b8282dc69d20b5405635c9014a0e31ad428c86cca0df213c3fa4fa788ae3e9a836c63f087217ec415841aa0d720343f050698f721eba833c797103b20f440e501b8bf6406c3d550658d660a1c19782e4a0c73f9442a5061889e1484269505f8d6603ec29384d68fb321943ec50218b26408282ec60d0cfe13ba82dc0cd05a141661ce85c2a06f0f4c2024fab87ae115c28484ee9f531aec7d482f91f560a4c14a90368203040482bc74d0e7b214439e47538ea61c2638480369f531aec309822b045a3ea23cfc84b0f3d20ae41588590fb51e8e40487a290af113c24f482f905e17ea1ecc6bb0d060a4c14a83d909e11bee37d8856a08b41143fa50538c6e414a82ac227062e414e03182548ffb21943fe46d18a321b42828c31b0d7618cc28d86d2a09f01bc6c9504d819a391a3d0c0370f420b6a825c0a901b5116e260849e88b3116422d8018a0931aec1a486e4a08f1aec08c9032a08b213c4345043876201dc21945c78b26171a820c59b0ca20ec42e7482987a63fea0fdc59b0b3e07ea380c701105217ea81fc5fb04d220ac42c87788ee71f5c4068772a07b3edc7f84805900a3eb47f846fd8dfa201281dc06304ad40e642c87fea06f0f841ecc3df00310f561ec83d500313f8e7f187fea06b16742cf8018a06711742a584f08fab20f43ea4ffb8c6e3fea818c44d09f6134a817c5990c5a16ba816c1c304011e062cc86311ff51bfe37f8780a0571714814c77b204f213c40d5025843a09a2811c21904e609a27dacfb50bf540861ce85c6a03f207441e87f6a01b1b6c8068268a03b17ec401901b907a20ba12dc25b0839406610e828705d9405e225849ca02b142c36650138ffa21943e74f5d8cc619747ae50118ffa219442a477d907a1df2807c6af043a0cd413786db201b1df441e886aa017028406242d985b200dc3d0c7a10e1320d43845009837a0792803c8530e9d401622e84eaa00702240d940a7814e02943425001851a0bca7ffc4a50d093ff67fd86150d72046a7fdc6bb044e185276dc65f0cc63b6a7fcc6b70d091d76429875c8f8b21443e2418185da06043d3c7a710b21d0a7fbc6ad0f4a135c17387fd0cda1c0442a86c88f4b1ab43d287ad0e021bf442a880509aa135c33585e90d913fd6199806f02f93fce35a862d0d9d3fc63578697067a1b6a7f7c5e50d92215438087a5107e0b942fa867a8bcb17942f5867b05ca3fb6421884f0f513fae1a18fde9fd31f5c2fd86fd10613f9e22584c109393f9643287a49fc71bec4334fe1886e0f241fb446388c613c27b8cf711a120fb47b94fdf8d763f76113830b05ed3eee2c8868f0c4a3eea7ecc6bb061e0d0c367860505e53f2e35a863506521b3a7dccfb90e023f645f286b5064a3f2a7edc5990b593f663748be69faf1ae41eb84ee9f87030c0a44fb997ce3f0c1928be70ffa3ee47e94fd58d6a18cc3694fd38d6a1b427dcc6af0a262f342928fb89f971b3c3168bd90c662dac30b8fcb0da13f4616e82b89f971f943e784f30a32144c5d18bcd0d1a11341be83cb07e616142394fb98a323ee47e54fcf877a1a8a7e6c0fb05d93f2e27985130a362f345b583cb09a53f2607880cd02f53f1e35c845d0a8e0f6c2744fc58d7211742a383db09e13f0e3748be49f83219c7dfc8590f4d3ef614282e49f7707442d54fb9889a2e8a7dbc5fb10ce3ed642c882a9f671ac422684fd09a53ec635880fb05d1218e43288629f5f0b7406182b89f5b1bf44364fab89de1a0c17c4fa989de118e231846500313e9e28584e89f4b14a41e4839d0835) (q (ReplayFast.packedGroup 6 0x1914262838d15da1a8c1dc83bf1af62b3c22a9123890e12e4871c0a101a535ee28f90e312010e3626285531596152456d8ae90c8a147c48089ff00fa07fc03786a705ba295c8938ac51ade43a4567838d08aa448a6b7c58b0b0a35646b7835d06aa35ec12e8d8ea277089c17c513986260be289bc49d20de200289ac29b226717a43645131a23a135a285c50b0abd44be1a686d0a11f1ba457789ff0a9a194c16e8adb0dc2295c22784f906560d143458ab7211e0a1418085e4a25b263c17e8a57225707447de51298ba21a8a871d0e313fd449622a9124a24f1a2c27c83cd00de189c85e908f0fb61b8481c86fb0c16417c26b86c9156e03c417e82f6a24b0e4c891c517090540c63119030a24313ec86c8810a23f219c81c8810a2230bf41879110a23b4044364511b8c521b2288cc6e915da44347e686331589445e1bb837d15c618b47ed5115865613d43588689068a2adc10e80fb09aa200440387e9108641a423a8281050a0ba405a8a5705fa0ae2889c7330df144463ff8ab6a21f012c03c510d89ee0f2c419510b8a12442622b84e8a20f13dc8755105850a0bb2285c50b22070c947e951018b4e43fe23987ed102d43f628986cca1f70c947f950f98c5e0e4c7ed450f8c66143c36650f7886e20fa7f7c51f0a6614c47f750f58c4e1ab41e5901d21d943a61e690e91f6543ce3ef8802a1e318cc28a86cc9fab146c7ea50ef8c66146c36650ed889e13fc875c3cb09a543a640187df0839437e34290df0971438e2a9854915962b6c03784f521ce200c3ef90bd158a18cc87186cca1cf1134872c3cd09a5438e27985530a922b2c56d806f089a0f3426990e190061f7c85e851b1589437e05580d2a1b311cc85bc7e9100142be22e84f10d0a12f405780d2a123162c20f508f86560d1455b83010d92418c41d506d8152034a830c3cb09ad416638287878f0e09f2821c4bb096a1184069503b88ba13a2818c37d0b4d40ae31086c8a04708741764fef9fde2bba80fc6530dbd40663ee906f0939403e10c8826a01b210c40084d49fdf1b7c3298aca9f9b0c943674811879620427dec68f215d1d1e29887469f4b194482148658036424242cc3c920d9214e357900c90a3054403e41818d660602427c6ad1fdd213610d90d88feb164c80f45e7865e1fd2231c6b908c517962f385e48b5b16642d6484b8b2640aa424c69920b1211e325900e908b1acc7e6483f8c8a3e9241ec6b9216d20ee3598fbc906b009484748338d624182418c641204520be31b903a904b0cb480c48118d6240c2174c6b305d1169e2c885a68173007405c45c38b26170a0eac01f03a9075e00f81d683a7007c0e9438180420e021bfc02106fd0e0e010838280b3006c02c405b8036016a02ec01b00b9034601280d0819f00940674071804601c2039c02300e507d601381f483e7009c0f940bd803a02f20fbc02703ed02ee00e80ba874300a41d043a380520e8a1cfc029073d0e9601483a48b8b164c2e247d190b21f423f3c8590fcd203642c88108eb321943ac436d90ca0db2385c8650e151fc643287f08deb20d437a4769906a1da23afc8350ebd1c5641a87148e4320d439047cb906a1f2a379c84b0de51f2642588248f83212c3e0476790961d9a39bc84b0e6d1cae425872a8f73212c3e4470d8f721c323ccc7b90f311e463dc87908eeb1ee43ba474b8f721d2a3fcc80d0ff11fb640687ec8faf20343eb4749901a1d22413c83d105d06ee41e81ba902720f441d478b909e1e2a3f4c84f0fd11ede42788128d3f1edc34f47c38f6e1f0a3e6c7b70f99202640488268f6b20243da478790121e1a3b5c8090ed51d8640487608de3214c37847bf90a61efa377c8510ddd1d8e42887628d3f213434f467b909219ea416c8470cf51eee422867a8eb320fc33d45fb906617ea3abc8310bf51d5641685fa86db1eec1b641bb8eae06ea386c75903751c2e3aa81ba806f1c3401b47058e1600da381c705006d1be6381803680171be400546f58dea002a37bc6f700151bce379800a8de31bc400550dd86fa188c34683f900ae095c0e485aaa1b721bc36d47ff8a7e0cdc07d82e70cf21abc17485f90ce617c436d886710b21ffc26d42e58d660b92176c6b305d90b9e35982e685d71acc17546c98d5a1b2236dc6af0db5135e35884d689b71ac426d44d38d62134a26ac6b109a9136635884d88b5316442d445ab8b2216aa85cc59d2171415631b90549fbb1aec7ee46d18d6a1b42819c6b92065401635c9004a0031aec80046e38d6e1b8a370c6b70dc11b7e35b86de8dcb1adc37244ed8d7213b2275c6b909d50bee35d82fa89e31ae427844e98d7213a2277c6b909dd3e9e35c8fa6838f167c0e343758b3a0dd22e7c59b0b9d16be2cc85ae8b6716642d945cd8b3617322e5c59b0b9517262cd85c885e71aec17942f58d760bd217bc6bb05ed0be635d82f88b6316642d845b58b3216d2369c6b50da51b3e35a86ce8d9b1ad436650c58d5a431285fc6ad217d3eae35c8faaa0bb1ae482e50d98606435a415c82b0bf5435e07d87a51f614356186834a8ddf1bbc00550d38ba21a92868c6e915dd433e84e826ea19b28b406688dc809f01dc026804f0c29432e01b80b90e521c12864c65f0cc63ce27bdc60f045a08ac342845f88be118400c4ebb9ef63ae42c28eba9ef7162c2c48f7a80ab) (ReplayFast.packedGroup 6 0x130442b87f320721f9c7d984750be602d4420828105363f44534516b889a0d14506855316160f34873806f0c9a200c40088070dfa43a43ef87e920de1d2c210916b22f145ee8bb8629133d45e621a8689111a223c195817f0192161423a847322ee1b141b4899f060a086405c87570e4e165c37751778c6e018c23a8473016a0ddc0a2840906ae45b63098254a19b13cc1c69165060243342799176a19b45c426a85e7100208748378a27219a45b451651778aa645cc4f9917585ba35ba8b9c21d104a179c3d6844d0dfa44ec5bb5171889e11345ca5165962e283422684d51006200440387df20de1d2c8b59164a2df03348b6c69d0982215a8b5c5890b16459c5858553164645a6066869d10ad459e1e6806f0c9a10728b2d14302f62c2c06685531645458614382e6a2bb1e94173515186720cbc5065143879a01bc26b817d0e96201a89dc3cd20bd44b61e9855ca22317f437050df88aa12121c3c3870905434e18b913a9b4339740ad8da08a170f5c28550af84360a1417550438c6a405619486d29fdf089c1794fa787ae14442774901851a1a12026c04d00fd1fc611390008a1f0c24800447d8bbe43e21c6c9011fde0e3423e8d9915de1ba457686b5202a19448218adb07b6143c7d38ac5159e14048578ad50d2a13043f8912ca15f0f6c2cd83b1215d410e1c6847d1b322bbc3748aed0d6a24048218acf21e2437c5628ad5221a201c83491110da1410e3748aed1fde113427a90ef158a0f2c4088803100e1f5483491111fe61b3c8698ae30c2e16141be83f2a02b366457786e915da2b2c324904315b6143c8a18fa70c0640528a1cac51fde2b3c8a1912d95c616b631685df0b59410e5658d9915de1ba45768fef20862b3c8788ac5088e10dc27b85191f39410e32486e915da3fbc27a90ef21ce2b1440391432085366632786de8a1718dc031840a894b1a44421447d871a12948b08aed0d6a366423e90df0a15445e0078296a1bf166c1d884550986437a23ed16115da43c456285530a9a2b5456d910d0ffa11f457191170a323f4c193831b14ae0a1455b5117a1e22b1431186d1064e0ca4896447d8c5a177c36686a308fa3f6a6ccc38d094a458457686510a3e2b3c88b8aef21de2b142808d990a8e2b5434a84c122a22b8c3f8c37d0c461a3422584730fd61f9484b87f10b4e12742e883970b91454635a859b0c5a457436684dd0d093666480851f15de43bc562838d094a194456d855f10220ec440188070b92425c83485d10bbe44445718d990d9d445e567916115da147c2a9854d15aa2b6c22784c121de2b14886880120de445c333868d093a2b8c1cb91218bbe454288bcac5159e2b6c847912115c6177c88b51638dfa13528b0c6e9226a2bba8afc457090545662ef86a309560ea42e6514982263ea2252d15915da12942878ac5071a2b2c8a48aef0c921ae428f859b1202158c22e868522ba2b8c8a190fd159d450e3118437079214041be83f30f9e1f648a190bca2bb177c3168ff30b5e0c8c18f915b838207828acd14921a1455e089830d1f5145563f6885ea2a7177c35184bf093a0e5c8a8c5c90b9a17f48a7c1f9037a16ba8a6c62309821a34225850122970df423983f30faa1faa8a4c38d226b178489a51478d0e188440186fd212e217c2d486c903920bf415f513d8bbe44d688c86a2a25f1fe441651198c9e0edc1e285c8a1c311542415043a0d22b8c8888ff293ff17842e444a58ac215742528aca931f0ea42e744a5871a41cc56d851f120212944c78aed13fe1a9a6ccc68d225d27fe1e68345069a27fc55b8fd30c9a01bc07d84f321c2135a4c7c32b079a13e44ff83450c9a01bc55b80fb20be200c40387df0e9610742c5817c894b193c35b859b095612942e786850753070c0fc438d871a366480f8aef07521ba48938aec87532b6c3588d99071a2ba42c9901f15de190c3748aed1f9a185c3198635158a263c1e583a915aa44644019135104d0ea626283a92085366689e8ad515d22b2c1ce89011fde0e344ff807d00de44fc6cc513d871a131489e9042a28b0dfc3e18036a28701bc4ff51418c5a1b3289fc3b7227b0ee4351512f8c2e18cc2d3837d1589448e2f185aca1fb131422a90b507720efc891438f8c5e0e3c7ed438da1fa2ba41c68aef0c86164c3748aed225e1ba45768d6f05ba295c35784c50a8e1a8c56d85d10bc63f3457186170c6618d43478ac5131e0f2c0e885a9101e1c0489ac21913fd44be2af9127864a144c7e950fd871a43f288ac84110cd43f657785630ac21ba426286b908ba2bb487e86a30bfe20fe1dc90de8feb1bf4416438d95d20e3456a86990a3e164c48087f50ca615343708adb107e2bb46b79115225e2b3a88ac44f09820d34869cff30d9e2b8c319868d158a423e1be91209b2f012c03b4d6f8d4a0f14353483f8a9a2b6c22786530dc2147c8478d7b13fe2b3c26091148feb2ba456a86990a3e164c565855d0c8a0e743fa8aed0a1e2b1421b883f0fba41bc81388490ba242d43518acf097e405a3fac7f515d22b2c1ce86450d32164c48089ff00fa07fc16e806f14ae434c56784c7216a35bc1e183b91b2d434e34586ad0982112c281849d0fee1fcc3ef87e70df62104210913508e91fd65748acb1af61fd45674d7b898e1a9a3fac39d0c8a130422590d30fe90e3657485531596))) (q (q (ReplayFast.packedGroup 6 0x1b8a10fc6ad0a1e223c4468b39162e283458581f1079a439c0378803100243a43be87df103a461c137826d084242cc144828b043e0864049839b04261e1c37b513b89e645cc2278b7d22762c8a8b9c4f309a6145c4a54e1b8d5a0a1c07d91731c35469616e91a3878a1a928d0c68b0d122a228cfc62716e546567f891950c9628828cecaab17ce466e141868b230d46563248ff0a2d70a1c8b55191964628b407d8824a3131ab48c4868b232946268c4850f16162c8c8c88b38a333189c88e519785ba1a9a8cad18914fe2a445529191819a0e7425151898d361a745dd429b853646244ab86e912b1462614d90bf0abe46245e9838d17d6464487e8ba8a327201c37e906910da21142f88ff0a32313cc2269115155245fc59f880581f6179c26a85f110094456226869705061a448c6911509a5462614d9189231f1ba45ea41df83be16ba7fdcffb071944562f785f3222a3fc28c6c69710021bf4421886d0bda3fc28c4c29b0abe158485f838d231243f428e51898dd23fee28b84f3175611347fd8b41230b179c10e8a489ff7145c5d5844d0d1213cc8bf918915563ecc26a82830bf217a42f785f314923fec19c91851f71419e34d81f12166419c16651858d3607c48c3867b0ef61e64137816705a13fee1e9859b0ca246147fd87b713ca216c8c5c3050d91462640190971002145c5d5868922fe2aac1419187230a2f9a8c3c5930d36210a8c2c3d30b3619441d88ffb0b9244844f285d117c218a40e885a8a2ff0c3435d82dd051a3dec15c812905f1459614682f4a01f19348075161845a0bda8a1c5d10b9544ce26b84d50796113c5ab494b879a0f2c5a3493b8672450a426c2190e0120fe037864d04d5143e07d828722c90a6e1c6829b109a20fc83989510d36164c4ab86ad128613cc4998689089a1b8430586531252439c4008843050e0a0c489850f11dd1d4e3a981b2909b0a6c1c6895712860d1448988dd043a0a1c19586ad109a145c48f90f512a244cc49d869d089e43b4400906f22a6252c2c88687108544ce1a289130aa642ec261844705ba0d341aa8ebb060223ba87ac3cb0c4e1ab42c9869b0c8e07c42fd90f50f3224ec16682d3217521361c6829b068a244c46e832b12ae1ab44388873128613cc4998689094244d44a844a1889a087414385930d36191c0f8884310821dec3d488010f2609bc134882521ce0b441668041010a01cc07082110e0e1c7a14dc29b09422132806c28720b521365e9838d20e62f343708a350c1618e4329833903e22e0c2ae806f109a2cac10e826f22f61de47df9064909b0c3442644a1853620fc250484d85ee0bcc887902d1ad520fe35b86e10c0e194c2ae8455098620fc35144a1853641cc279838d09422134523884d01f60a1c70dc6b1144e2904344844d0b261a6c806484d8d624582250c29b109a2cfc523830d20e61b84305865309412136279884d141a0c34839838d144e290434485930d361b8422686b10c16194c1798a2105021fd4873484d8d6213cc1c68339109a0c34899484da0e613cc1c686e10c1618e432984a106721ac458b8b3916161a2422690e70b261a6c0f8806f100620043be884304da0a0c1388a6905ba0d7a250c38d067213cc17b82f301e2048c085910f205a034c2508b8b03e23a8c70d815b1ad512861e6914309ae200c2c587df22cd0a6e279838d068a0a6c5e98b2b146a0874426851709420c748bf868b1531460e037864d217912861a28b2b146a087414386dd0656460c5d880cd09421ea4832830115320b746bd44a18d3a1e5483782d1059e07ac0f882d3179a1a9c2e784bf072e12828c1c3451656154c85d84c3088e0b741aa8ebb06022a62426c345165628d410e8bd3218a13cc5cc851d0d1245fc4265181a25e127a8bfc2fd064241944e990690c522184364484d8d120d145958287146a1b74195884d01e245fc2ae8bb1019a1a7422584c1109e127c18187f30ff6274c3f388410f3245dc2c982d108462f340f585cea2ff08742a98b8300de19348bd90650f5641a43be886104de1b240f581f10c422f345e3917d8bbe172a8bdc301153245e616e9147898a1a9a426c8250f561ea43d6877d0fbe41bc3a4884d1706154c5d89091819a1a7422dc44b08b5213610e806f0c9a3fd413781eb03e22f342e7839721210a6e1a290c509e60a6c28b884c9fef1ebc26b484d868a0e344268a4722f62cfa426c32b071a45e407d884d22f625a450b83210c4e0f2c82f8ff7060227cc06182dd057e1a940ef85d1228e28ea8bdc0fb043a20942f387ad089e1bf482f83cd07962d1c2a98b56a2f30d1457e832b071a43f459180cd0d3a43b4400879520de215c25f86a705a60b74167916b850629a214dc345218a0cac279838d0a3a4334899829aa2cb179c26a85f50fe9458607d821d22e6179c2a99170a2670bf418e832122660a1c07d915ca2672c5c534899f0d12113414186290d9221543fe8fb321ce17cc58587590aa61a7459150cd948e2cfc5d4821d089a179a14dc345065613cc1c6829b219a03c407d8b17141a1a248b08b0b0aa62c8c066869d0982215c3f990390df644cc7d95161889a1a24873806f0c9a200437e90e90fd2217c21a86c90b0a45ea866c4f30f4a4584279916485370d1419584f3071a433407880f501f203ec58b8689089a45ac59180cd0d3a) (ReplayFast.packedGroup 6 0x87e0a8821f071a1434289915923121ba434b8ba9148e2efc8d680cd10d241bc22d518982a2087c1c691590a22144c2a3919510d61f7c8d0515982a2087c270838d0a22143428984df231a13cc5f58bab16e629243448627067246c4555828322b22f048c4844b0982033434e87f30ff61f9c37d879908ea1b2414f82cea2b3189c52485471722460c8c987db06fa1bec5f0878713ca434c3c091590ca946c610f8513231a2fac2868bab0d120544186838d09e60a348bf8bc12312112c26087f30fce11d405a8fd0a3431ba48d08b8ea35f112c23a450f81720c663948734843f087c8c68bd502a2143c2af838d0d2e0c644078863235a28d218cc51b16be14645cc830d1fe62f1c1be86230d1a16ac1868ff3178e45fc18c8a9903a2274a8d6c33f2353192c36d518da31a144c8d451ab82ce355218ac315051a1b3c30282f8a353087c8c6851b16be14645cc831b09e605447f9838d146a2f1c311868d06fa464c5c185531762130422580cd0d3a127c1458472a32710dc1e4918323260fca8d3c283230d46865b89183148d46368c684e122c9464e3ec87cea31b087c287c1510a1d46265d59091178145961a2830d2229143e2878bd2a2371a2488d511585ee182c3704fef8c46459231ac3cb07f10c6631a83190d9d3ec610c883e8fff033416745ed961610dc57e44a1843a3ec218fc58507e50a6e25f9128843f0a6c10f8519063d0c8e19186ce863f17b4279831f0a36128458b8857169d128622688112312135218fc1510992157c2f684f31006425c28d83251fe63fbc18f880720d21b3c31a84a1162e2a244e282ff0ffd12860a884a1071920163489192894311343588805222a29a218fcff30d6a054418f85ff231a2c5c250838ca31b46347ff9196a31b1134358815105020e348c688050d1a2cca7f7cb7317c2188c7f748538c96214a8c9d193151117b62f6851902a20e341878ff309e6468434b851b234e3fc443386cf061e1ac430286170c6a46a433a844d169e27141e58fb50432289a8d4c6b109aa134c07885f307960be45a78b6705021a3442051a78bde192c269844d144d46865d588110a362dca8bbc651076217222f6c151071a14641878ff31006425c0a884c90ac2157c35a86cf0bfa17fc30b86330c6a3fbc37e886d1fe2190c32585ed1006425c40084f3234211348bb51a1973e27145d1917f0762172454485d1233b074434785a8a2ef1a5c358911522ee0a04146884323271a3455051779ffe465c4f94fef97562dcc5f0844d0d1a423c1be84bf2252169a70dc5f905d9252e33986da90770c0441d421f82a2132410f430b86163fba14dd177099213cc0a8829b2222467470d8553232603ec4a584d50a2a45c28c9cb23221a464a70dc4f30a32386a8cec15109920a6c358880720d24674197828701f62094173884505fa086c4b486350d9d4676400906f0f2a0544264829b222246742a986531646033434e844f093e12fc35391970dc20b4c8b5832b059d46760a884c90536444458588030fbe28348c19192a2230d1418791110d9d0c7e18f86cea327146c57e519186660874422518f8bd61b228c5c0fb05d5386e70d80fb162e439c585518981f62bf28c2c30113e545ee0e882a6a2ef05441c65173889a13528b2c37d0b5544ce16986a6929744cc26b855312950c4e1899164a0030a347bd9000a2770e5c25c50cd879a193421050458c9e173a70dc4d509ae11341e68b7689430a1c1979192843f087c4ab8bd309420e3459f80fb0d6213cc52390cd104a145c3d68b710dfa215e1e5905e8943087c14d8bd3061a0e341448beb0d2e1ac44ab84f310ae2aa414191151752145c2508b71177e443422788010dfa4634837886d0d1e3fc45ef864322a62f9242bc69722fe0e6c5238bbf1752192c06684c11fe2411442b421f843e463c14d821f0a1e0e344a18e1b165543d60f8905aa09f01bc1e4826f1ff71bfc2fd4e1b946a08746cc8bcd03e2191c143832f203e2e0c037826f0ef61de43ca8fbf20b60b948bd8bb08a1f087c14d830d231e250c1c68345146a0ce43728a351286182c32982f7221e413c5c144a18d76115426184b701a602a414a8f7b05f10e6e186828d1f5d087e374829b071a087c4ac839b1b32254446e828912260a1c196821d0a2e43d448f439b8d5a13cc49986890512244c43888731b32254446e832d0941087e35684f3071a087c1cd8b4101f6143c5d5851716e60f2c82f880720d22094524450f889a46121cdc50f043e0e6c555868b071a0a0c356851716e643f45e0869d089e43b4400906f233a210c8a98caf8b222f82287c21f17560e6c555868b071a0a0c356829b09e6147470d8bc11ff62e448738803079a0c343568a490672143c037864d1eee32bc6c986c5104e443c10b82f69c371134066869d0982215c3f99039108224ee2f984d28a1f2924186844d0d162e44037864d21ce43a440086fd086a1fa442f850f01e21e1c4f2858522ed1e1e34586292315143e2c5893a87370a3418482dd0572087c1c6839b08fe465a1cdc28d06120b7415c80b509e62eac344844d22fe2f04066869d0982215c23a828b8fce1fca10fc29b22ea0a2c3718d99203e1b7c19586390d5a13cc1c6821f21fa44ec400880720de41a48c4844f2321087e8d08e1b16722c5c34d844d043d0a2e14d8289868a)) (q (ReplayFast.packedGroup 6 0x413a936c59324d949be06f926ea0eb184483a52cf834601f27bdc6bb1ef5216630e8858a573020495c528f810e4a3a8f2c69b23c9423e346908ea5670a1c95952cd8c9e483a92dc0e724b5499e0439266a4bb038c92e515984064562965c0e5017546de04091b6a3af08248eb51df841a477a402c4691009087e28f821ea30714c48c1436d8b2a0db20ddc59703751c2e2cb870a8e1b165c38650158c5e4052961c42725854aa619392a8a4bf0f6c92f4c1d8bfe3072424c6451091465604391949013024c404483581ba20d2412c6b3104914563198514a567086c19882e4a0eb02c4029811a9b07056c0af8d8285230a4495943d587aa41d408582f8a02b146c80a51678a7a459a964c3d70a2213b2963c7af05d547462ab91d0a58b21043c982cca587067c03e52c183f2004c06b52bf9fb6078a95ec55509754aee2138199221d4ae61f891b6a56f0a6416d525382aa494a12cc5fd0c16094205ec25901794ad602980510c294ace1478018a56306f40fc52af8c4e0f2c27f83f2a55b0a1c168907705c9240635d8900a55717e42f887df103a106c32e85c2a553146c36952a7821e042c81a52a587920fca951c3250da14a86320826aa53f18b4369529d851a0c247e8529b83b6071a94cc45d0a9213a281dc54b20754a5e2a886e2a4f70da4209927aa38703748e152958076020402d424184821852949c0210e11499e0209266a523062403b528f82da499a919c19f24654a3615182daa38b02e412cc72f0f460b6a127c24f0c0a0962058c0b123894a2e39d83a2a5130e8c9308382a50f078490a81e4a48349040d9527fa4fe02e25cdc03d00b5154e2a98b9aa50b1434941c45709dd4a06213807ca4ff1ca43a7c74f036549f61f5837ea4f7126c1cf52798142067406a52778142035a93ac45709d549ce0e08296a4d7065493551bfa10246fa938c3f100b549be01281530ea549b642088190b8d0abe06282af0d0946ee32885ca809303948dd4047808e012430a526b895a412a934c26300e1499e20a8072a37300748dc526586d217041d05263832e365a930c7bf0f8d2e6e32986e4872b154c80f436f86de0e525a6d2611736140c2828b4ca4c313e45cd525f8a9e13a292ec49501a1496e04c82a301714936103924ca4b3004c0625257801e01da0ebc2030372075a92ac4550986121a929c04100e132262d4880d901a206262dc04b2069307630792529837306c62d8c89054a307260cc0831831494e91b8256a4a30fb4046805ca49f0a7c07380b8a49b0b0416b47158e2a1eca8acc2a522b1492e39680baa493010c03b50798112308601e8058983741e4610829d183541e614f82a318bd1ec60dc90788e571cac3d852478112024460451bf8e5246fa922c2b5246d332e021807a9983332c66085711989332e2c385751995490e39c80d0a4831d3439980cea47f3f943c4523d8b4a311a91dc0df01a141660479058a45348a42c38581199148a6661857d1981313e9148c4ea47317e426c52378b32167c0f251018c460df48805235a45e311a919c42700f148c6290844f09a948be2c58cb4a45b162c663522b8b16318a627cc4d0b0a313a914c5890b163302913ccc70cc63212912c8390cc9488e1db86a2a4431a3c2d282a6a43f028c90ec0452069486e403906905cd4866088810d0031485e0e18296a42b18c47ed5213837a078278ec2631e394846149822b05e5483e0fc85ce9427110421e8a12a41b18dc12b4f439dfe3b9c1648e0e9a1b343478282331e853ea608985111f51482e08c83d90232482417d43d98d060f62904c613045608b42315207889e136a902c37d0b4d480e1eb84e8a403066c2b051ff88aa1a128ccd0ed09fe4662424c593109147f632e841aa3f70d1437051f985061a743ac507b841e41ea8fbc0cd1c0d0f6627883e107b147d63188254a3e70f2420d5047a08e046430982fa8a2b145436951f1811609e402c90810f0547be41387baa3db425c40145a78b4e0fcc8f5c7d7102d3f3e1df8fce8cdb177c35446678fbe106a24fc66d0cce19ac3ca906f059e127c16984bf0d4d47a610d82e4817f0a4405f82b8a3cf11747d341df8c62077a800c6bb2001479685981f110421e6416851e3815a034a8f0d1e1137e13e44e351e189ea140c4ea51df8546074a8eec0d7015b02b40558684a3b70e7c392c7cd0e49103e2fe86090811101e2078603080d4766149822b05f1475e2e081f48b5f076c31885aea3ab1ccc067815100ed46e68dc8702a3a71814309840a8e771f3439d51d18c9e1b9283dc027003e06e483d81f50ec61be28e7c0cf000e07ca8e4d1c90175442e1eb910aa39b17f4304840aa397145c24251c98f861cc283dc01f0ba641ea8e3c6030c260942212c42500f547160578684a387025c05d51c1838207928dfc0b9000201628dec4af01ad46ee04c80baa3731ca405d47618ec21cba8dbc03b236d0c6605c831901a146de03991b70e391cfe04e810301a21cdc39f51b7a102016a8dac03d00b2040c39e870e80f3010c03c51b387b6153c27851b1808601928d0c45d096d465604280831d5536de0208072901302440438d4e8e0b0074010801f1b6d177638288090bb9464e22f84b6a31b1a0c25b5189843a09aa8acc1b903a530a612281e2977330a41528c6a975f2ebc5dc42e9866608747fa87a705d1) (ReplayFast.packedGroup 6 0x4a7a940c19125014a3e020928e8a831a542a0450b8a22142a7f7c68d1fdd4cce1a19332a0631a34818519d8c4a46729edc3cb09ee0fda821c51920854f665178a43073a288a9ebc62327854df6143937d21414f5610e901b2141238619788e0a7a701fc6ce53d1a0d61eb282bc099007a0394081905720054f3e10d8982a79b117490153cb85fe279a9e4d03910654f1e19782eca78b0cb446e53c386fa4f0a7f4c3c91fd14f0e21b92a4a78314045ba53bf8642076c8e353bd865a27da9ddc3c910554ee620f906b0efd47461a391d0a76f1bfc13744bd8d6e478c25e5343868e4d0a988c32f2621428614390a09b1336243dd53b59faa29ea9d9c109034d0c6604b8318a763087417250058a2640129d7c52517a5386e7df90391c354eb60448752a75718744d853a9887a2dc28f9c43723e54e9e27c850513554e962869274a747009c01282d0a74309cc51e4e1b9c36136a9cec5910c464e729cfc60908194e76359864b043a209a9cdc6b30436187c4135399887a11045a2538d888229ba7f1c3bd091114ee9c6853b1fc54e5e06689cea72b25140668bb2a7270ddc2445391a0d221bc3d686fd089e14dc36d85ef09b54e3e2929106a71b192429d86daa71708744b245418c92150436d5389903a42ca416c59106fa20b27d8c2731f6147d611391f4a6b34d6499f5387843a418a9c2c28705d94d46078865123b24d42988c2870d6203ec9bb93112471418e17290630d913fb629c8feca7071e2c15353498a224d22824c2f70c1641229c0c3bb0819413e19c8593209d4dfe0899164a6fb07c43d4937b8f2a0b3249dc85b10aa210c3fe893a815b02b406d52eba5d61fda8c7cfbf0df6463c1725085904a421485950478212411a827c1f1209d48e691c82eca6f30c6c08382f69b131acc10d83c91b11411e1d8906d09793fb619782870d66113407d937709b60f662fc85f31fda211208cc1190a960f648235377865e0a1c07d9306a6eb18943ab53738c3209cc8ce909fa13e430a9b8c2850559205640a82aca47f0a1410d81d105d648fc156511f8a7e447c8d650b788ea42dc269536f9fca203a987c0fb0d66464498387a9261e136a9b6c64d07921c02992c3cd26494dae37086e30ca615729b4cfc702463f129b3c60b04a9480e2889202a6cb04441f084f0909b0f2c4265333861a4cca9b1c285043a0baa969d00b0289363e28892d28f4b0ccc0378d8e894303ec3d284a0a6c31864413535f9fca462a9aec21b066609cc41f44a186661282802c10920094d6e99f810926b318249aa535787b6153c27650058a9640129aac45d0a9213c294cd2990c124cfa9a9c3b10ca2483a9a8c3b1241d40fe2c9864703e240fa9a7c6fd1021171e0f885c6a69b14ec873534b877a12d27f1cfe321c912ee1dc84baa693018c0a553478a921b8a9a2c54d203d4d0e2ab86e2a683041c2ae52a98c664aa299fc5490dbd41262ab9048a67b0424964533b8f5e45ca764cd911c8a056c764533987a61022287c09701ba143a889d11301a10ebe1d7920ea66313d499853378c9e172299ac3c90c9a3fa67f492a4a667041c17a53318a46439a997c5d122ed423e226908e88170f5c205532d8faa0fca89cc50709fa2d8a3b4c2870d121da27bdc28d1ef644e2995c2910d094ca6225876a8ed3112c3b444918922210a993c4fd22e54bc627e92f0a2730a3489c47ff8d3a1ffa98dc37d26354c9632688268ed31a7442741f383e61da439c532389fa4c8629e90e6a63f07c441845b18c6216c2287c50f019d4c3600e802108ed1dae2c9930c8def1dac37b4015802a005c851478f8fda1e3a98ec43925494c6e23b8635016a015c0a2465786fa1a342c883cb09f6187484b87d5104e40c432b83f283b30f841ef82910032076415b51d380c6474c8295319a3d618d2416c4730fda20b298bc5930c8a209a98ac45d0d0918d627d8634a62717e417552c7a58e4be2988c7a909b24c3e2f98842a61b1a64421502984d240a42e241c7851e071a985c64f0b954c2605180c4a60f1acc4008807108641a42fa82eca60b18c40ed8250a5f313ec97c52ff89f60f2c97f41c7844a071a981c01502354c06058811aa5ef13ec97b52ffa03a4be26d9cdb321cd38d67578e6502d637e26d9d0390ef1362631588269ab3380c0ba8d589b07354c6fe81751d7d35466ad8e0502ea3b82696cd2d1c76058c6974d2d82be056c6c44d1f9a3e3adc6fd81751aa1347e6c18e3502c634b266ecda51b6605d468f47f199ea33440ba8cdc86230c443f852fd8a7a20427acc1631a5538ae7ac815f1c55482690483d905f14bee4a9890303e2237a962c5930d3607c496252f78d1a0df497b92f9889a4be286ed0970faa437297cc3cb09b14bde8f685aaa5eb17f430484049e9b13ec7a643af875e0062979c5d317d14bc622684d886e70dcc23352ef81a612f2976c6b1089a21022dac1e10b694bae40e85c6a5d3087414392e783e20b3413492e58efa1e5a971c0a101a94b8631086870b514b4e1eb80630c6e10320e3c1d9038d3fee1e68ffb107d42c60f890b125a54b7e10c90c2a5bb07949065131879613fc89852db8c82192c5d552d98d5e192c10e8335104e1eac40182ed0cf2136296bc10909e14b5654183cb14e1322630c85d319124b4e2e990b2a3d30a1417f91e8a5a30b4c1af504f8c9a)))) (q (q (q (ReplayFast.packedGroup 6 0x315c63c8ca713c20d4c1798cb105ba48dc64e82c9186a4ef45dc90b52015278616e8c6518ae32145948ca703f631e42ff860f0b3648dc6358251046227844c981f112d9315e59481fb0c1e16642ff859b18da511ca288be715de0b740f8923718ae0944a1d5451a88e31b459482d30c1e1a042cd827106a60bcc5f38aef16824ba634d8647065a4ba2a23ca4918db17fc59486cf0dda511a594d45d03f616642cd859f06b20ef4a31945f05ba0794a28865f28a631b45948bdca8a316642cd9450a8c751740fd834d06b2319463c8c851962097452483c1244d51863768a4aa8a32f9c5f08aef03e25142a2fc5990b36291452485d3147d32fe2c48cb69893517c65f4c3f987e3122a2fccc70b8231da61fcc3f0b823152a2ecc650d45511e2cc859b25e548f691e8c54a8772f84a1d8aaaa54f183c34092a6a77b4ef45364c9d95e2296c1808aba98cb1a8463283550786313a632c3c305ba48dc350860f0d0216642ff8c4f06b60d7436782f304a23274a238c630b0a319264ecc9d0b0a32623bac77504794dbe8ce936f23d1516e2cc859f03c551666318bf907da3182a2bcc0507de32d2620cc4104623112a23d093288e2ab2849d093060a0c0c536545597ee31041198c3ca54f4a9c17c5361879a4d82a29cc590b4a31f2a28cc570b4a31caa27c5030a0a2d4a91ed23d18795136098811d00a9512e27b8bd6a5e74bcc5f1544984e6292aa23cbe303a2279aa22c4f90a0a2d8aa1fc59f0b3a50faa21c28506020a9aa20c139080950fe90c905ca87b14845e542438b32167c12181e2a87707444f25439850a1a3c10d81d1218642a4153543798ce169465c5435882201f262dc0a918b550ce14f82a31e054dce10c9372a86350c42c585891f3150c676e85851dad50be07281b2a85b130c351542b8a4e135aa14c6eb165d509e2278819103e40e43fc90e50af612729ebc52b0a4a2ec2802d0050a3e4f5a802d427168240143748b3ea00b509c5a0852b0a662c8c8028912a84f509c1a39428a29f45f431885df229d50a6a1489130a5a14c45918395161550a61a294278a3e1b8aa12c5550351508e1868fa8a84316147c553d782260c3490453918a024f5a972c4110a5210dc2238f9aa5a3416c972826ea55f0a1c95752b5832641b2823c45d208d1dae8878d9c84db113c3b5426784da17c4133509d8c8e4272806c32f2019386e22b850d256914de29b844f2722386c17688670be21b6a812c32d050e409485082cd04e20bf4968541f850a1a2c831541d8d2a151436d50218d324082995cfe521410f8635c860d07c24caaa0dc6930db54df634d937c894b113425253618a7a135a427c59126c10fee33a86690cde19dc42743f587f617a41fa541990ba425c8ce54178c8242cc0f8865f04d14dd62c886b304364dd2a0ac5910c460f243ab54138b9e0ee42e5509d865a42840f8909d04d14f362a493cc84570a4c11582faa823388c0ad8d74a81f09fc1b1540d8ce21b6a810c6452041502e083916487170e2c2da4fdd86863f726b9c1f11ae54c5635c9314a3fb19141ce85930eaa3ed481387db23fa21229ddd07317c94c86290852917093fa62c88fe88f63009c3d8483f8d6620fa82cc0fb231619e426a44db889e03ec26d483f8a7a03ec1e693fd0f56200c41f9190835f14c40d7500f8b22188c9dd90bc835f0ccc07d83cd281606bc3d58803264120fe33c84da835f06bc037864d079a0ccc10e86b30b221df49fe900f107e09bc30c820520b1502e07d83cd1fea1d0c81c8fbf2643136c33c9022966301bc990853d1661403e2c8900ea787188c8188501278550263be9024830b061488754078a622e1aa02c23d011608e2429c33510a5403e312900e90a7087442954038c7a192c51353c3a3d64f0a8d7c4c1235d50060968404a0770f5c288903aa7ff149c18f53fd843a4c92983d30709b53fa61be86230a023fa27f6c69d1fd94fee34b86daa7ef112c9fb53f9889a0df427d8476a7ef1304239494b8d5e19241e488270f5621ac4a582e49fd310dc7f4531986fa4c647f752eba5d6128a9f8c0f11fad4fbe30c84f506fa0f2c408844121354ee610c8273254145be293916ea637112c26091809097174c42552fd8ba621228c0c6b3050e033434e9180a55f03340c04b2196424bf294bc09924ff039493f51cf889a4c6a881c37d206219749574b3b868e4a5a59cc64100de3ec421e93b8926303ec4984b3190061f7c8664479803a008423c4b2983e22b9a590d0f322cd2c5646f8273119524469f891030a36144c4884afb886e0f248a6491195f613cc4888b3b162a2ca418f90fb16610c7e40888030faa0f2c1be8623063e423a584c81123da3fba488cb39122214c429685331612473c59053018a223f1a95ac3db0a9a13a259dd3ef25462cea59ed2b526012ce69fb85fd16721bac59e83470dc14fde7e693f0a7eb156480f53f388ae46ce08491b29f5704247d553f196764fbe3768b38a7db0a0c3488840a39f0e5459e44b788aa130c25b44218fbe10823d8c2030f611cde39b8767239d4fae05380c4a7d30a5417d53e78d62443422787f483b718dc1138317105e018c1c981db07aa10329c1c787060a07449c1885aa7cb044c7e250e5889e14d4872525f88ae497a9f1c3270da146e604b91b8a7c30f2c41353dfa05e484c2e553dd8a32) (ReplayFast.packedGroup 6 0x8c3819081026e1cb405a86810b3e167491b8299057202e404a8099003230e40228c05237e4a5236cc1370e5a002464580e70db2318462d8c39013202e414c92368db304dc39680091916496c62d8c388633021c0468091182a30146238043252104de034875f026e09ee13d8734826f002464580e7003a1c240148cb3076e0ee4354406980d230e404c800919160c6414c813701ce471218cc069187202640048c8b01ce0c6405c872f0f4604dc0048c8b01ce0b6a18cc00919160aee2cc859f0db101a60048c8b00d2311c15d829f0242324a15dc069188e002405a860d0cfe1a042ff859f0b3a0c64602875118c20aec3948c93183a08dc091921919721224206897b12ee13ec4b9475180d2311c18c8009016a183c2cc85ff0b3e51743a881e7024209523a8c0090d0202d415c872980d2424a18cc069023e311a034c0091916039c05a8069011e02240418c7d180a3054a2e812b2576316c60d8cbb185e51940af83188db30a8c0f28c60826f0854a3340698012322c0738069036605446cb8c1502c6056c65d8c2f24d632fa034c0091916039c05a87510f3e01a4630945d18fa084495b923680d31d443cf80e7041a4a32004c009210201a436c872918fa1d9462380e5026e1d448eb8cbd0d4232fa09bc08f036651046548137180a04b491a544182ca058465d92bb1829169e31185a6a46b160c65c51d78e5231f41098765188e023c0729441003a1c1a639c03b00b104de047813700b200ec9318c148ecb1ca463e86d900d2002484080b50c1a19fc2ff8121023e048c6498c05081a32e424486d3046a022c02c803b182a4aec2748b4c8e531b6400487290b32167c3b28c05008a30a40958c6119260a9408f92348ecb1d94004908118e6305401d8059045e516c630823723ad31ce63986d900121ca4025835d246b311c07280b9012a40d23b2c0890ec9424e0908c4698e70a6491b8c61054a475a36ccc73188e00248408c390db23014849835d18f9424e0458137184131ce61c86d9180a002484080e520f248d409b8c7319251b6661c8099288201a400487292126311c07280b9053248dc63086d9041e519aa20c0270e69424e8499453246b0264004872901720a64152923718c1424e03480e9078232da36ccc39013200243948c4701ca02e414c923718c20a9464986d918e70d6463e46d9988e039461c801d011e1c1c38f86d9182a494c12f873583f631ca36cc01d188e03940478c3900d202d433f86810b3e16740218019016648cc65d81590ea501a691a806918fa07ec63983551952097463e8cb50c0e17fc1ad86e10d9e198c52482038dd2291a09bc5990b3e08bc11981e318c101a6004875d03f631cc13d908100d2305439a8c050076080c6238059045e516c09b8c60840701a460a8735180a00ec004875d03f631cc13d8027196a420400e80e5288e318494a82030e0e1c7c84981610db1424e21b80728e6b0d642cf8599185231840fd8c7300121d743948c93054a45641178735008a30e404c80b901ca1d9239ac60d0bfe0194202812d027230e4623809928a101a6004875d03f631cc13d8729212631840348c4701ca1cd40219035012a48bc6499435854a02e2917c60d0bfe091c0a1840523611cd60fd8c7300121d7413d909318c2301439a91d786b2324a8dfd45722bb04bc65c5093801242042cc859f246e078c6148299045e30148df8c2101ba30e462d8c2e80d300243ae81fb18e631840348c05026f04dc6498735846e456209bcc0500121d740fd8c7304f64204090813b187232e4a2b8b9a80d304dca208069192509ee65a85990b3e024c043808d012231f460a8c05188e04dc614944119263184034c22f22b100260fd801d18e6009c13d8c2f01ba517c3818009212632d2004c00918e609ec61780dd28be00740138703012e1cd43e383c1076a0f0c65b8cb3197a497424a85c102a201a41d2943518290026639827b185e0374a2f801d004e1c0c84980091969424e049809118fa1d961ae8c46801309ec6178c730eca1f1c1e083b5078632dc6598cbd092a475c2e08009074509ee13d8ca921260d4c63e509384f632a4849808b011e02146028c47182a010c0c58076a12731cc102827b1952009c00e870301ca0d5462346d986a632a213dcc730c1e1a04195827b2126097460a8c7d22ba278419d833f066a0d6417986d911ea067c65d515d8c0e1b8213dcc730f0648bc63e820522ba32d4049866304f54576639922f18fa181c19586e113c21b6465d915d28cf0f0c65e515d8eca1c743e383b5258632cc60a85c123ae0214001800922ba0e8c0a8848d01b148be1958607245e1b844f0522f865631cc3b2860f0d02166c1ae8359188e0bcca2f922f07860ed465e8cb30b8207dc1988910a8bf082465e83c328bd5196249849b196e0edc6595463804e0824381545f996a1a842c28cb6a8bb1a0412182b9246d432e04b90caa8a704dc64954418c1a17fca2091b0a8a3039405c5447a8b608bc02c53cb820a40d2849c59b0b3e098c849515d8b36167c9349093840231ca608c083011e3042658c6ed15e131e62cf859d0096028c00c4c6d8c3618845f04c6b81f6149c27c915c98cb086c8314c579fca3ef261ac0710e361d340d94bb9a1262d0c9e58aac96532d0c3768b4093c335bc0fd8c650c1e1a042ff8b290d9e)) (q (ReplayFast.packedGroup 6 0xb743524835861a0d8a125c02504951e8e9108fba8f3f1644843479d889e44bc8b44765846a3bd23b0d05f0bf241623aec62722611d6e0b781671c0d1d466ae816b1a4d122634184888e9f1a0c24347419cd246ac6ff472f8a5a47da394c0fb0e13486c26a46e588ce428a266ce9b1dc512d627a85e685f70e7480b42f98c52319216bc10920650aee346910084f3188c0e892f68487467417f909e83af0df47dd41d5a3be1d8492d419d84be09e209bc0872525010e0a980df248100ce31192048057001c04480830066491c5f783c303f6303c5fd83b5180e0da42e0802b17e6010c5fa809d02a604dc1d1873b247504de1da8c07092a0f046054043800e0ed4603836918f24aec5f88c0d02be126c945883480570224019808317de316c019808901062fbc0fd8bfb248e0f0c60783b5180e170433f860f0d02166c5fa802b0086300417c891105c2300c93c92c3078212d2021c03301121c240418bef03f62fec92383c3181e0ed460385c1000e090c5fc85a5069e2fd4303860f0d0216642cd8136805702240198bf50e12020c5f781fb17f6491c1e18c0f076a301c2e080070c0e183c34085990b36010c1218bf90b4a00ac394813798060bec0ab89111292067c37282bb15c100ae019808901062fbc0fd8bfb17f206e400392470786303c2d28bf101320ed460385c106d200ac01085990b36003401c81371806055c00586f512921f343a0819f24ca0e8c0818535181904de0ce80d2808706b40a240338e120244018800706ee183c34085990b3e30a439f84cd245e318c02181fb193240d463b80950066169466381d50e9e30ec17c82d7026e1ca40eb82bd184a32b439782a505c2055c3d188e5249a067c64686a119811d3e2cf85991852318c00383770c1a17fc90f8c2522b208bca00806485af024439f8709000e167c2cc8c2918c600cc2d28cc7099a010c81a867f0d0202cc09f83c524510756048873f000e167c38485991852318c26681fb18ee010c81a809506ee48bc018875b0ebe1cb40eb8c3123aa07541638cad06a632320ebc1d7193100ce048859f0e121664614873f18c613340fd8c77008640d404a800706ee48bc64c80310c1e1a0416b8cad05e600cc3ad875f0e5a075461881d7826e50d461241d580620b248ea4033837200cc2cc81d703aa08bc18282ff00ca3f5459a42d78e120d4c39f80910e1213340fd8c77000e0ddc9178c990b3e16646148c63006200cc340859b191a0adc14e8a9f03ae1d743ce82d703e227c239fc3c10e730f0c35141f3806207ca39ac697050e14da394c19d00ed07ce39480d0819f07cc06747298e721f2c1cf4709811e024433f868118221c2463f8043206a1ca40638735190204b409f80b28e6b023c3848c11012231fc021856b1906109c03d4729985648cc2bb8c828db307ec36c47118e220172384c08f01122ff236cc029004e31d2266c0911831103632e9226800f3f3c0034319840a08d412f91f085770cc44f0418386aa1a92054c0a90306034a125c0dd2371074e266849b0e7d01a61ae86a480ab0c0c364400994be2a041818974800f001c6118055196e002409a8589188d00260038c230012028418c4009985e015465b80091972001c61181d30cfe120c12586d880ab0aec623805500d212b4617800924690aee02a8069095a30bc0048cb9000e308c306867f023a13bc261824b8c1a17fc15d4055881a001c611805525c630bc0048cb9196e092c82e811d0db315f4623440d800e308c02a92e3185e0024a1f8007184601549718c2f001232e4206860d0bfe0f0420286cd169910360038c230182001c611805525c630bc0048319997201a42c1857f188e32d4940944c8497001c611805525c630bc0048cb90c1a19fc2ff84830496311c15dc131026610343698b4c8497001c611805525c630bc00482bb196d00260038c23025200220e9c0071846167c2ce943f2432002609a8c39188e074c0044055800e308c93b8c2f0496015461c42bb8afa32e2125c0071846028c9e54055849601a40038c230c1a17fc07882bb026a04c40998191197210343698b4d0182015215dcc4702a248d4004c0df000e308c0a0813f19263014044800920f209ee840874e849705440038c230992042461c905d013a050409a813f1926311c6028089001246d20e9c0071846054c0ad8c3918f2305209bc0a1206901a665d80691972001c61185ff03a604dc36941d38c1a17fc034824b081a301465d8cb903a630e4266867f09d2001c61185990b3e2d34061827b03ce31842b58c470266324c11b93a713a909ee03480071846030c65c824b1976307409bc133026d092e65d80691972001c6118131026d074e0038c2300d232e465d811d026f15ac62340699976001c61181350aee311a004c22f046e516c6304007800e002464580b50422083463e945d18c1001e03480091916039c0038c2f012e074c602824b01721cb409b875f04f5092e0048c8b0b32167c14c82a3053e3184649824b03cd074e0038c2f012e01a465a80091916039c046813701720a6415d4137804a002464580e7003a1c24396400780d232d40048c8b01ce007409b872d06321b6460a80230e0642043ae872918c20a8c92d80b91872025400381d3243a301494a823728ae4574649472980d232d418c801d0012322c07386d9182a) (ReplayFast.packedGroup 6 0x4002067c5fd154a1bb47e68aa680070074072808f0df1000610287370e3e01c40008003019d12b6256818d25c5124e04e849300e51fbe19a91a8893b080c3fc906b073a12722f7c69704061bf429286af09ea113426985ef0be61b6c9f688668c67177c3524203840618cc292886d0dd61fba43aca69133e467459948158bc242d23facd11046e3c323f7d2a3159e1a5ca0186da8407080c37586e915d9080e292886d0dd61a5c36d864b040518ce37487f510da18cc29286eb0fdd1fd640a8325061a1fd240ac6e905be0c9437587ad0fea0c741908aa923d2278a18dc31b0a391fd637486eb167d18ce7f986eb0a4a1b3c31987f50d2e1b6c3258a3b063e285a3facac5063e2b8a3f7ca470c961b6c34b8aec8f1f3fcc37585250d9e2ccc319831f15f9190e321941a820b0ecc1b7934a808f011c0324075820a01d2216c3c308591dce35893e08c530f0c1c7432985fa0c3418e8321065218a443a88770d160fd43c5885b0d92186c43d46298c521bb444146298c521cb400d801f00421a2c3c3885d10b61f543b8878b0f1e08f41fa88890bf2222c3c883f9110d0ca6190831d061a0c9417e801b003e0074448888510fa086c1428773047a1dbc3db878b19ce0ab44548691113e1e4419488968ee7187c45743298036007c44888af10fa086c30e83290ee608f21fac68b07e90ca600d802106511e462f190f88f1f007c00e88aa8e5b18843968cb68ebf1a2427e8cc722aa446a316c6ad089a1fd4853451b85a61aaa28ac6a106cd0fd600f801d06024dc2191c323114a1d7c89388ac865311041fa4323864613cc3af88ad1fa61d7c4568329064e2202194c32309e61d7c45683290d1e1452194c2fd0ebe22b400f801d06520ab4142831b12210ca619184f30ebe22b43c69097065214568a088a686531d7c45680211f760ca443c43238ebe22b400f8021003a318c4888cd911020a1419188950c5a229c347851b113a410c28a887905fa1b5640a8fba8a373364440862d114e1a3c3af88ad0646225428d863318c62444142801f003a113498687ef0f220ab417e86d28c5b1d7c4568323112a146c631891119b22204142801f003a4a7c17e862d072622742268691261a1e3c156462d8036008400e8d13027a3772191cc631222336444082850ebe22b400d802107960c8c1fc87d30f6e1fa43c58ce319ce229c31686d50d2241c444e46d58ebe22b400f801d261a0ab444e82fd0da9339e00f80210d1e16aa671c01b00420f2c19183f90fa61e2c3db8c631222336444082850ebe22b400f801d0cd611342d582ad113a229c17e93dc86471d7c45686170c560c8c43c4cd98ebe22b41938ce298c7339c3af88ad19fa410c113831b00360074631889500c6146c80a8cd924b24b72631c75f115a33f4821889d0636006c00f8c631fe6229a67ec75f115a0c6c00d802110f2339c4408cfd113a1134348930d0fd61f547ea8895079618ac1fc4cfd8ebe22b400d80210a321b5428a929f0c2e225445383cb07f233ce8f58fba99cf1d7c456831b19c71d7c45692a9112a006c00f8ff327c6229c631889c998f11349864cc1855a42a411e48ab8fd21e2c986867905591cb684a872c8ebf1bb4455472d803e008434385aa8a1f0b1c287418b8316478a05cd159054a1d7c39680b88a6b1a641ce86450a6a0f342279019083532fe1f68ce6997b08141088f28997708d41188cfc997319fc9c98006996f1a1c8154349820e0d248244cb58b221a3c141884099670cbc9574cad87ca4b92654c52d26352ce62988b38894b1ac42524c99867243d20cec0850339010e04e804297f30a145fc46958602507a29bc6950a6d324e34192ee8f63007c3d84c8d89ea4ffa645c6b127f9320e3459382863f13d418f4c118872304209bc023026d090e10d824298fb0bfca1c4c798d16510a206c43508190156314805498ef1824a094c758a8e411a632c68d27f1318e311931898c314e48b44c5b865a4df2615c2ff1855315e31192f68173037405c4c478106494a61dc6b11ff520b6346882c98730ccc987493b8d6224ea618c6b125fd30be31d90b098571a3c91f4c298d624c9232bc6b10cad309630690748937187498e40b9812e02e2002c17501ba025c24d80052485308e3ef87f6983b17f4301842e887733cc76b83ed1da101ae1e4843b00d610723e5cce307de392a390c16102ba34ea2bcc5791db11bde40891ed2061075688690f321ed06e60dc81d48a7712b406c449d8c9214bc22783cd0a7612742bc841a8cf714bc291894683eb009c37b81f4873f113434b863d06624bb433d91ef10ce41a436d84d105d901ce0a980d0800b1c843e58073000a0e7a60dc18d01a530661b4847124f91b2e3658eba982b115484c45c38b86206e40d841a973702245cd4c11879218fc20d4c0f84c2097c7994c0d9afa35c412e8d908473187c10c82730471302e17f8ba103a2189456982851f7a4cac51541bf849e09540df81e4980f1a2427e911d25e130162fe860b04ad300e6c08f4904c63c9a5fcc68b17f12fee180883b15c21eac32f938897f30c049c34bf58c2610225f9c27325bd2fc632986e097df47a40e88c56966b01bc8074ae1843a427254fc68f22f50a6e14d847294bf4e44809933093e307c48104775879a407499843e787ce0fc43ba85fa92eb0a0c3cf49498ba2))) (q (q (ReplayFast.packedGroup 6 0x12f44dc8b7327ea0e5450b891f16ae326456249b9932a47a43d686fd0f521e547f282ff135212f430f89b9138223da4dcc9b90ba64dba4e0d3f5072a44ac87d8b55123a326450a48f785fe2b2480f93f5268a0e54895851f11ee2afc55e8ac101f6113c8a084f309a926ae312912a9353449c3758b5f158a17bc4e044bd932a0a6425e828505fe47a47f289a9168e187c89590fb168926a64ca8299097a26a48f487ad0dfa26ac4e1912716bd270e99889c1a5462d3a4d5d1e91fca0bfc142861f225626ac4dcd0fb16d126ae14282ff23d23f9430f912b087a18fc3bf90fb1429269e2ef93de8eff187c8f487ab102620743be877104360bfc139883104722fcc33281eb03921744985902f16ca505c56044bd934e26a418a8afd1602281425e8af50a5222ac557877f120e0d1c59d907315ee1de4488477f843218fc59c806f072e0e74968891103d6411225eca0515fa10f49a189071f622ce43bf839720d6459c57b845d267e152430384bc9353192429786eb0db61a5c56249a7968e230457949959f96144e4d7851312c32654460c6eb0629144e7e589af050a26e417e8fd30d9e3fcc30b83e10a261b442c8868f1356269c4b089a50dd626cc9fa8395118226a47f6898692c34cc44018c8b12c126e67e589af137226947e5896127621eb437e89c1224e26aa4e0cfcb26624a8c4d349b98dd626cc80f93f5268a0e544b0851f118226ac4d493b1089e1ea44c380cd0d3a127c61c451b8ba2146a3d1c28526de47a42e887ab0f521aac84b878b05a61e8a4dad0970d66188c81889b512c6270c1e4821d262d26b6298852d170126768038b7a93273b342d28ec2931b3b142c4858b1f11259e79885891d45249629785250a662492479cdf302b6352a463c5a50bb922ae557828314b922a653282831565225e53082831561221e1e584f709ad1dde1e5939c8e870a3c0f143e187c2277c37589da87c3259c4c683e1112e2634463833907c222a44ec864f0e8627449a2854913722734326806f0d3a03343a383970b9e07ac443899d043a0a1c9684743915227644638743072a26e4326806f110e263419c899d0eee0874143884503d6433a3a1c4c9131a0ce44e688870e862672454c98d118e0ce41f0869b03e222a44e680cd115626e42a689d1110e267410e8287108a41dc80648ab8c8e01bc1ce87469153231c4c683e1072a15244dc89d100de2294443899c914b07c43238339043a0a1c86788448eef267445288c7131a0a1c196821d07c2147c32785cf072e1ddc4e683950a9226e44e8806f108a4f448664777931a0cb41f0848d0d3a033445489b90a9a27443a1c77701f6160c3a148a98c9a01bc3a348a5931a0f8444bc51f0aae15442ac89cd13a226e43bc89d9068e41ca3bcc69d03e20e74a13902087c326346cc89d912ce191c0f886e3203e1b7c1958347068a26e430488c7133a01bc10e828704de4b443bc89cd1f7e209442280f126aa27421efc3df07c1221e36b831513ba1bb44ed47458d0a120c1bb80068e870334227852d02f61d143a1906f207245bc88684d5138226b427c90f113b91dde4e689d1089e259c296821d0bce263228cc5d323390c5618791110eee0c549da9111062a1ddc893830f1fe63f4c367860513d60f9428c8896862b0a349548fd925460c5208ac295022a0bd22e3c6470b8d0c5618787771fa63fcc8939111112e0a3418a8129110d225e54e88f3151a2a8c55588a514f51dde1878ff30eed21367bf8de1054a3c523fbc9e5088226ca3bbc299224e44441878fcb1fa63f543678605112e1fdc4eb8b6303a21ddc90882f305ee4a8c0f382951f9e2e741be8f0713d6048c4a380d31d2e05747084777912e3f2c89391110fee275c187832b0686251c3bb92a317391dde36785fd17aa28e434781d115be32245e888ad0fd63f545b18fd309e60df47f7880f0eee3ec445493f7170e41045da47f7912e164418786cf0c2e3f547e591110d621fdc4c98aef159207441e58a0304321904380880f1fde4a8c56947f7a546225c18786cf0c2e17f47ea8fcb22221fdc4e48b53079607445d586b10d1e1644515884d04324b6c644880f1f6a2e9c8ce8779115528ee367860513d51fde44b830f0d9e181430b85fd1fa613cc7ea8fcb222227ac453868f03a2227c3fb48cd8c821c023fbc1d10d1e16445b98a1b12460864139864119122dbc45687f7100623324f5c34326f1233650d83390a4e30ec5a5916f22e64d445ad48ada12e1df48ce88ab9152450a453c9e513662334452c52727dd225e18786cf0c0a185c2fe8fd51f96449c88889df112e2f8414192a317421a445e58ba1089a1ac45b48441114e200c3be8a3f0c8222a413988a4915307ac0fc883106564842453d2f9102203c429382f70686253a452c8031002204c8c3866522862f7244fc44d07960df47f78b09113e205c2b687d707e5227e1be90ff1fdd227627a852709a921363588b5314564b6c4264897a2222b9a44ac321028901d602f822900e922463768aaa91170cb45fc488992f60c0c5324887863a3f423cfc2850f3d22167f184848367089494d4101813a037c17081010365220e9de8331067627aa440c2b7051e07e243ec097249d21ee2c9839d10b121e663a8fc4820702740b3810290ef1664342486d840614948b147f9840614949a747378612) (ReplayFast.packedGroup 6 0x3fcc4ce87f68f1f1b3c3028fd3062a27ac37584ba8d9712f47ea8fcb1fa604b4353842d0a3e0bb4219846b1fe61b2c5c189d3178e4e441be8cf28d973f4c7ea81230d9e111c36584bd025a1a9c216851f05da10cc2358ff30dd63f2c18a878f0d660bfc1f089b70c7e4e2c7f4478f960a2c9c89493c288673fcc8ba8fcb03d21b3c2fe8fd512f629d45298a9515322a0c220837d0dd61e3c4b986e1088e3f3c1a984331e9525ce7f99175152a1a342c88a990d9e17f47ea83150f1e29943708347072a23ac6548a8e85db10b428f80f122ea3fcc7e582ed12e60f842f6898912ee4fbc4bf49899fa613cc2f683cb09ae1bf47e58ff307c212f434782031fa613cc2f683cb09ae3f2c7f983e10d9e17f418a87f70dc20d1c1ca831f1352230c4c489bd132e1a749bb497385da10b428f80f122523f4c27989730796135c37e84bd04063f4c27989730796135c4039069100241bc401909722ea12f436785fd1fe60c544d5919d23d22c4c55a8b370dc20d1c1ca890f136b45bc58f49ab935621d4530831f14cd26ae52a86f714a125ce8ba84bd1fa613cc7ea846b149e29c4226917310da201c18a906914ba21d610d938485db3f4c7ea842d0a3e03c48ba84bd05da21d41e583cd08d629ba43ac4f309ae17c637e820289ab1bac4e242ed9faa3f4c216851f1fe645d47e581e9025a03c425e86cf0c2e17f4279831513561b841a386a3256a15742e883b90b5a504c25c844909aa200c4039097102641a42f882ed07c217b437b89b5132d17b68ba84bd1faa3f2c235897285db111c43a89c30bda086c8f489c105da0a1c52849c38cca10ce65d84329383086c8f482ed0cee0a1c6188a4e90eb0e348b5887504360bb22f8c5f113820e348b582ed10e92706320863f0c76287a4d5c3151fa63f54091842d0a3e03c48ba84bd0d9e185c2798ff31f96241490087f722e60d8c401880704e21a8c84b881320d217444dc878f135646748f4863f160d26e63fa8b7317c250ec44f49ab8f1e19948f485ec8977087c4a1442d89761b3c2fe860308591fde7e58ff307c245d436786171fa613cc7ea8315120a1fdc4d989d706fa4be41e5909a9353113c22689bc934f1bac4e9442d8d460ee4216499d97961e8c59747f58d1a1a4455147658eca0d4c3fa8f768ecb34343b28231046e34123b2c76519fd12ee7e981231faa111c4d389a91faa111c36785fd0dbe12f435184bb032615dc76244bb897626724d4c6cf0bfa1b7c2ff86b523c626a4470899c93533f5422389a7933e269a3d1c2ff0f45269e2238ed90b0a3b7a4cfc58b0b123e6a4cad2d509ae2a0a4c3c6eb178d258634e93e692bf08dc4a3c5a507c117b62f6893f888210f457949399272198c32f8e90927339ec32e8e8088673c041198d0a886310c41da8432923f197c7aa44bd86563fcc7e98fcb097a07a416e8361026a078c0e082b88f1f2a8c54e93ef14f50c3e367860513d6449c7e9861709e63fcc7ea8fcb123a0c3c5338a5d27de2992187c6cf0c0a27ac89385fd0dc23fcc7ea830f123e1e3a187c30f16011e3e593878f166d247e9f79428923b2ccc5958805133e29a457e81d1113d241e3758b16920b2a344e48c0b163523de47b85330a5a149c5da48f791ee251c290893e91ef14ac292893891c312ec35144bd8d6a3f2c7e98fd51fe61b3c2fe85ff0c0a1b44893827f0979233e4678f7f0aee3ae2467c5730b163afa349c51315760cfc47a44bd86561b841af836305ba06d4091813923c60bdc2d69413097a1a4c456877f13d2257c0e889fc915b2844468833d13f11dfe19888e08d27144c349833b0672245a349c38d0dd62aea289c335065a0ccc48244bd897a0cac7778e771c1e3b9c7a1816904ba233a25ec4bd0a260b843bf869312211dfe1708e0b19ee3b940b48235117d1a4e12e81f11c1a05a447a45ad83fe178491185c88a2739d412e82611ce6350492b81f8897b12f41708e751ce633a46f482c9046a257a25eca05141628245038c8d11a10c3e235830f06621bac562430f8a260c3c25e4513947612f63758afc88d73f2c25e88671f7e11ac8f4851288d712f4435846b050616b45579097061e1b3c7f98ac513f617f456088ad0a322b0a2d6cfcb130d11ae7e5846b12c226ba235c4bd0b5a11ac34988c112211a4e25e85ad08d6230425e886b0b5a11ac3be8aaf263e1dfa235c86715fa2dac18a830f0d261abc7f98ac516ce32d443590971fe62d9c8ce85d11f76074434788690f161a9416982ab0da211ac5a745ad897a21a43ca886b212e16b447b8afd16ce0c54187919d0d9e2b142e885fd0d4a172c16981eb115523de47b88c115f123de25e886b0efa425c43189ab233a0bf42e886cf0bfa172c0f588310eff1bac3bf48ab8d2e0b323bfc315140912f614c8fcb132a12f44d48315123e19444d3877f16022be480f93f5268a0e542c8868f0a3e241c57b8af50d62113c4558aaf0d3a1e743dd84bf212e44a48ce477f9f960a6432889a7050a0bfc8f48fe513562d9c5b4901f0a3e0e549a293f523d21eb43a486fd0f5241bc7f282ff050a187c89588f716ba285448e8b55019a3184320877f01f6161c0bd491f935226544dc8285123d26e618a8afd12222814139821921f62abc6178af8923f265417f91e91fca247c5b5861f225643ec5b2491f932a47a43d487951352)) (q (ReplayFast.packedGroup 6 0xbb613c86cf0bfa3fcc1b8830f05da2cdc59986e10dbe0d1c5058ab50a3e243c3688b13088220445908801160e41bc1ca89b485db0bb425e826923d21eb437e87ab0faa0c3c1b882790796012c8ba86cf0c2e17fc2fe8fd309e63fcc35a86d108d62f8482f8441129e0fdc0da805709ab4fac0a2446b87961b8436f83470a3e204449884d6861f0bb413484bd0d9e185c21882690d1e16441b882ed04f245d425e86cf0c2e17f47f98fcb08d61b441878b170dc20d1c5038ab1112e242c13986410432258461d8b0f072a2c0a235c2ed04d2074434782790d9e185c7e984f3113d0dc617691750d9e185c7e98ff31faa3f2c1b892a30dd610ce279891d162d0dc695184bd04d209e436786171fe60a143fc86eb06e22e7a176c4bd04f20bb42928fcb25460e7e2f8881109a90bb67e58ff307c209e436785fd05da268c36f851f063e4a8c4cb42ed84f20f2c13486cf0bfa3f4c2798fcb050a0bb44f286e10dbe0d1c4b4851f1192464407d8ff685db4a8c13c82691f963fcc1f0868f05da0e7c2c883cb0d62012c36786171fa613cc7ea89c9114e25b410e884f0eae1fac3eb81b5239d0e7e7e5864112d90bb67e58ff307c209e41e582690d9e17f437086df068e147c18f82ed0c824a8c4b142ed850a3f2c7f983e10b221b3c30b92a30d62258c461821d086509a613c91750d9e185c2fe8ff31f9609a41f0897b12fe16441e582ed12e20e7c4c186e10d620d1c4ae896f1176087432082870867406c8c8439fa2ea3f2c25e92a30ff225da176d1751f9609a4460897e84d309e40259175097a1b3c30b86050bfa3fcc1348a95153216449518a8305da0c5417b91d906861abc31e8a5313de23ac0fc8273043230bc54b85cb0ba240c4407886326da507453e9353151d0bb6176917504d21bac54c42eda2ea09a4532821b0d664a8c5418a991fe62a5413c86cf0bfa2a7436f89ef14a6147c32089731fd229f2134c279009645d425e86cf0c2e18147f986b107964a8c134831505ee0d0c1cf863d0ff22a1452889ed05da23a21cfca8914ae27cc4778697223d09a6951827922ea12f436786170bfa3f4c2798ff31faa3f2c1348a8915421fe44dc86df0a3e0c7a134d2a304f245d425e86cf0bfa3fcc1348a6714c21fe49f78a6d0a3e1b7a134c6eb04364a8c8ba86cf0bfa3f4c2798ff304d22a8c54286e10dbe0d1c2268a550a3e179c4764269a5463f4c13c844107961ac48ba84bd0d9e185c2fe84f304d227dc4f686df0a3e4fba134c591043609cc32093750bf61c043eb86ff106e0fcc134866506fa07ac2e885d3151a4c2c54342ed8b22086429f903c84f345d425e8fd504f211ac2f68a4f05da4a8c53842eda2ea3fcc7ea8a770b2229e435886cf0c2e17f47e984f3089a1a344608a5d04360a1c1cf8a7b0dc21b7c1a3851f0bce239a13cd175097a3f542358a74809710cc02582ed01e245d425e8fd309e63f5413c8525040621b437e844f089a135c4ca83cb098629ca13cc04b22ea3f5418a82791556156c53d427985da45d436785ff0bfa1ad495182788ab70c54219804b05da45d436785ff0bfa3fcc7e586b5254603c413c8aa3120a29b497c8803279e195a219c04b22ea1b3c30b85ff0bfa3f4c2798ff31faa3f2c35a897b14ea2a5454c84410dd60c5454e8a6504364a8c4f78a650d661644541837d0dca4cd453e430f862a24120ebc1c103cd012e18786cf03ae149402584bd1fe645d430b86051f9627ac21989870ab61bac595455b86e2269a219c2851151012e0eb86d70d5e12f47ea846b05da12fc36785ff1fa613cc7f986b5009610cc178830f0a4a14cc47b894111f6130c14186970d0a24bc224882c861f3f2c7f99175061d10ce0eb9175097a1b3c30b8ff31f9610cc187c1e9061d10ce2928533118a24344a08431850a0dc617f8bee861f3f4c09186d1061e075c0948fcb1faa04b407884bd06e23c146e982a30dd6233c2188f6286e33f4c09186d1061e075c17681291fe63f541de8fcb025a03c425e83711b7a3a7414f86eb0b163bf442684318eca111c4c489d286e30a741528dcd19b6377c350895f1bc9012e18781d7097a3f542358fd305da04a47f983bd1f9604b48ba86cf0c0617fc2fe86b506e207a4058811b00960f042188f71124a10cc6eb4371861e075c36b84bd1fa604a48ba8ff31f9648440f3837111ee375c7bb8433854a3c321b8c4c505d90c3e0eb86d705da0c3c51d84c50abd0c3e95181d70dae0bb436786030bfe17f435a80b1061e3ffc342855f0ab6119c0cc83710e7e10ba187cfd31faa147c0eb84bd08d63fcc17683bd1f9604b407891750d9e185c279842d03360f047b8843307c2164418786cb137e258c1e592d88d971fe41be89d308823e1a187d1751f960c3c4cb4433a2ea0bfc1878906885b445c08d41d785da03c48ba86cf0bfe17f435a83150da2075c13cc6e10dbe1b9405883470aba046c88b8ffe83af0c5425e8fd508d645d47f98fcb120a1fdc13c82ff043647a43d59097050a4b1c0eb8bca84f32cdc13c8b2e85db4a8c216851f0d4e3f2c7e9812d097a3fcc17684330d9626fc5cb87a30f1e2c42365c4bd1f963f4c09686a7085a147c176843301e245d436785ff0bfa3fcc35a86cb0f1e1b944ce86a30ba21bac4e98bc726de2caa372c6e1068e0e54058811b0022003c372499d897a) (ReplayFast.packedGroup 6 0x103a4fcc95f1de527dea1f84e70ec927be270851c93db044c9a04817857e04fc42b460d8dda240a15fc5ff0c1a101215cc2bf05711d0e9088115102d0afe3a182be93d7098c79140b38d0219fc05942a385460a9414f8eec93d33e740af8e5480030b1c0004765822213943b28684919b009446649b7936e057c0a98e7e93bf0f0420447118e22400a4eecc0f18191b2e1db86ca800b3d546e08d791a063d440028e268f4303ac3d049738bfe183c12b423f847e092430a46038c0645b24b4c5fd26cd24b6496897285473bbc79d82a31b7d247673d89691af1093621e8acc8483093412041d39cf635e4020891d1ea639ec7a88e271e7a3d5407381d2917f22fc18088ca93b73d2c7a98f511af23d5468184192571276600e80e50ea501c6038825f04c23cba4dfc9d9137e373c1518f00848f051c123814893b326fc14f829d1b71275e6e08f3d05463bca4e9c61b0c3e4eaa4e8d3a107c106e60dc8db0937f3be46e482a51ebd265e00789be91ff4a1c8e0899691eb23fc47a48cd805223324b9c9731b4a03846d749cd939a3b4c7678ed719e23ad4700836907e208440709144939b00a40128e50928f10f49c648ff811e251a47ac9470126022c67843e391ea0f8a47ec01d003e006c66b48f580224c0a471d23d28aa0f8245ec007049e2ff463d8c8512be3162080ce911cb2367c7c081011f1d090e47188ff11ea22f447e85d30485272e4608d9e85930b247b38e43058e3cba164c2c91c620b0470e42c985860b2479449c59c9a39842d28e1493870b0c1648f2a93830b0c1648ea08fdb49242ac8cca8e831fb43a049bf8026046a497c941125e056c0b18e56928325046ab49bd803a00846ed459d89ee14144a240b3816640d200ac59d00292026404815302b2395a4cac025132906e67528eb51cd606e474c49bb82c63492404ce8f02be37c23e6c08f10111d063a087cd1a7e05cc6f349b9858237da476c8ed101126de6f581591c5926d60a9815d02be3a1a496c0e5125926ae69a86611a7926a6939868491db024c47649a79c0236c475c8e9901723a924cfcdb108fe3b5a4cec1d703ce265e2cf8684841b08c41f040bd841a0a8c05e4995804e008c694499393263a524c5c44f262126267558e7b02a6389a4c3c9871cf205cc6f5498782da059c712497b8aee267a104c20f04123ba24bbc1671c5d0406020810092e7039c07280dd1bf5143e2878dc08fdb1f343f6816102ba34923bfc77f140525c616e83668a1f3cf4713850f1e4125b632e8e2e92d3059c71349659af219746c049639a0e19746814947928e02240488d02928f33ac0468eaa810f251c04389629233110421e8918810f02340438cd092c733c40408d56928f0224048808319a9250670081751db124c60ad815f1afd24be6cd856b1b3924b607580df1b4d24766e18dc10ace3712404d195101235e2487ceab0cba3ac2486cdc70cba3702485cd4f1bf205d47574907889e460247dcdb11b56056c69048ed810a355a475cd4911d3056c6f848e78cc63c5a466c0231a6523261198946918b058c0ad8e629187058c0ad8dac9183056c0b08e488327064c82548a98966036a453c6631a31225e3318de2817b039c05e488192b61bb44ac486d8a4e501a33dc67b1259218e35b86b90abd215e2ff860d081121361228064906f3adc1038ea6860f0a7c1834817a2c200623fcc44d10d91fde6a98e6702ce37f23f6cdef1cd2056c6a347cd8f9a05b40ab81691a4d1f363a0815502a634c2000c25f000117ee3a885fb02a6056469d47518f9a17ec3a847cd9a7e379c0ba8e6e8f1f358c05c8d86800b1064002476586ea0a42125c471049509a627a82688eb713dc42b473f843a2332210c1f10a860e74210473583e235aa392c44f226e439238cc0fb0e691b962cc86310c291b4627e93272022446a210c06f0c9a416c96887970bf21082002c08100091b2e3068607085d1ad620a928f0e4a0e8232bc7cd0e31185e95888808bf705543ad45ed9a8639940ad8dea8ab70e7442087f3202d09e6007827889af3b3c1f88cf0897b355c752825f1d5512ee2c58de088d72dcc50d89b314f64dcc5b44433850a0a1c52d43f7886e26ea1cfcfc125650dc6745858b1cd90c3e2af8bf10ab90bb6192804a84f3003414b42698a4e03ec99d918a8097449c1768ff300962f1c13c8441061e09a425e86cf0c2e17f41b88b2723d21eac3be881314662b64320827310624c7c33281eb22862f121b8c2ed1fe6012c4608bc680970c3c176826904f2012c8ba84bd0d9e18147f98fd31f961a3c0e886d1073e0dc418a91d913d6079c7e786eb09762e644a1837d0a663c421cfc1d105fe086c8f4936f0f56425c3b88fef2186197c5cc43718d9e185c7e984f31fe63f542198b1106fa3fbc40b87d70fda4e449fb8b05163a0e54a14430f861e09a47e58ff307c21a3c2c882ed13a609e436785fd0dd60c544eb899b0dc20d1c3598965118a0874320837113960e5459a89b686e33f2c4c588c519524a8c4df430f85da3f2c4e986cf0bfa147c36f86eb13ad0bb617683150a4a3f2c1768315061e09e425e86d1073d0c3e18785910d9e0bb418a8279097a185c7e984f306e20c7c1fb86d10dd6289a1fbc3cb0c9608643b9880310d65034269437185da149418a430f85da0c5413c84bd1fe61b4437587f9173d))))) (q (q (q (ReplayFast.packedGroup 6 0x182c2fe84e709ca41cc176926b0d6e42d41de90b9224627b4090811f0222043400c81ff01aa0d7413f81c7053e0b243768ac7159a2b445728afb15ad03561af8255064e0b744ce831b08ce00ec4b18f571e9627e47a040018782131c00086b711da090c3f6827b00c609fc06a91a305ba0edc9f583bd05460adc0a1851106c6157436e842e856f4bd40a4834d0dc10a8e1aa8139056d09ee1eb912c8487131c47680010d6e246c2ae936b07a609ec06a824306aa0b741a684d484f709fc31b83bd0811090e00088ed01b20f9412188d906ce050449682a3078a09ea151c3c500e109ee47a890f127209ec193424391da000448d936b065615741e9865322ca0364176851f097e0ef41a883b722320f144fe84070812414c21781ff064e04d431782b903d2019c12187cd1272243415188e51096294c07d8a4c9097431c11b884a91cb3bdc32e8ef2909725741f0884b12f9090e177890d04860a8c86388bb91e222ec18188e49237144446c48ed8d6e23b43f683470dc2181c50a49078b06000a476c001068e1b84474c3bd081d09ee13d8b9a91b30ef420347cd8cbe1bb45ed87cd13a209cc507936f13e9225e24084068f9b0f844c88981134227544e7868f120d10c637689151196253421888f0829b051c1a8814c8b631bb446f42b7a5ea1b82125c63704a909162fe939e82031f3447640b99ace105478f4069848a16c2025c2dd056d00061e284c7000201a402580b901b2092c2a6807d0782225c88c810111b2246c0aa88e8923735240a98d348203000426380690172012c06c824b0a9a01f41de827f112e0f041db88cd03fe04041a986a4820308bc35b86e106c2181c16e93eb028a26f412289a70412367c04181008413082447380df0ea6020c690878f1ad9239e7218e1d1b5634d4709826301ca020c83d489792362462125d36b04830d4c8d1404b80961adc2a883470a3a1b841b081490c0e0b749f540b980d2131c1e080010096459435b80d506c60d9c36e83470d420b7406c85ad121e0ef449c93eb0292051428e84dd09be49242a686850f9a248413c89bd00ca08bc1208a4f0cbe43244738f811cb202e444b4069878a01a412548a7914e37c46a481731d09229e45389d71a69229e0b681671c850a7e48c865d142624fc4a38333053d092e2639119036a03640ff83c5076e0ef41e080010096459447589390992153403e892108ce092c453891c849725b419381390262000c4bb865f010a432472c8f95112e081412549779e823d2c48686c708e224d24b6c0410102258c7138f571e823d44790809d0b8246d44a983031221258e32f90c906323e02490c9190cba198c4bb8d80923719742c58d5f1ce2059c70448fd8d4a029c15748eb85da0f140dcc51d03710a7e7b58f79053e3762468c60723b9229e32f81671cb1143e28a8002897b26c427b89d480e3243c49c815300e20ca6331896c80e3243c4c4865f00e10c9e4b1865f114d0c9632f8e588637198c4f5413b82763b5a123c90d0cbe225a000c001028206941e0824685df1bb458a424780020f1409981fd8006070e2c1890e8087000c4cf8cc31caa3a34350868500863db417782c7052e070c79a41b9969a000e0018a2a803723d44878eab19e21a8400d89cc8277198c75640118bda246c4908a1f11d500060088001268a4dac1a784c700024d1409d83250a3904ee1e080d5002200049a2936b0ca61adc1a88321028e011c8d883b71839000e3318a328003069400880010276157426e84f3088e050c0dc807d000501c650b893880070c7419080d900e2157426480d511ea1adc0fe824700061a843428365125a456c36e88fd076e23344c7902d197a1d4a001c8f501aa1adc49c84670046010418d834d0d0a4464194902d00050c6e23388f5125a30d488c865f04be07fc79c42479a06370482b8e7a83fb23d406a8eab1b6239ac6788685013246d48ad8a048373004448c80010276036403e891a81ab0f14206407191b20c9c475400186360004123827e8003004418d84470a3e0bb403e8a3f028e4594190831d00ca274c007800d00720edc1de81e101aa26f403886a106ca1b740fc920f03721f3450384470002143a0dcc8d9037212f44684071919a243c49c8467266e1a943e6832703fa0d345278003a19201c4102871b24de000c6d54a4f9eae389c104926e947f01f448c81470642019400680d51235281e2c18a069237198c2f644679af2197c6cf4327943e246a18dc3c506b61a92008c011034b0c8413f4011836a131c9fa85510d6e06943f681a300f61b84008800d0c0e119c0a3851d06360c9c13c8684834b06d42638551068e4fd437085fd078a069451dc2ed0a3927ae4f58a12834b069422386cd169a28ac50992c113b928ce32e8f5a94573d4c32f8f9e943f05540a986631a69248633188d88bdb17b448dca1f02aa054c695459d8b3a248427c891a943f353c0b38df891b70744a2c40018b06000246cce011aae059c73548d191a2235446988d911b61acc10d83c923f9285e0a98e588e53113c39449d782d23632287c9d70a1d28560da8a1493d7197460149dd93ba30344f58f46942b47740d2440da44e103432f8c7e921f3b6c4874a0b8a222cf2504ce0502e6356a503ce8d02a63952502c2331d31000672a8f6d1e6a366c070800093fb18145fa49fb8272) (q (ReplayFast.packedGroup 6 0x23e0478752830b0ca40c24073813a01ca177c27313450b6622e8fd685931bac3768b7483b7145c0ed42c39a5a360a15cc4f50ff10ade07885fa856b0cc438c42b18a6626b214ec0ed092501ce06f8072833b08140ce42978c560f9a13dc33925a109d63268c3a848b19142e142418a4e1d820e9c61307a907166bb8d2b02d2350a0dcc6ed168506ae3758cb083270cfc19b88ac829304f4492886c827b249433d412f8dd65182095c12b0a5e149450e412b9472148c51241038082040a061c2c30582387a05ccf5d123e3e82051c55f0ac60f6c941404380863e7468d83ed1f2d01a65d7852b2879006e00d843a8087010c68a83eb1a2d010e1f783f11f25006e13d84d6802749cc14b81c504a100466e88dcb053a36ea002c01d05b10006000901f000a000412086e2800b000436f86b7000a181c008813d026225c405384c70189004600086df0c0e001435b801108fe050409a897127d5004600280130002004400d80a3024e010c4b880c480871b7c35b860701461b8c304847b22121a1406182f10859006e0cd80010dbe006c30484ed0bfa1b341e281b88037000436f860909da00442fe86cd000a004c97186070dc60edc05a86b708d2120423d8245014e111c47a80c30296010c15888090035010e223859d1232010a008c005023a000436f860909da131c09782b8800b001400086b711a21b7a002c0010dc609041e08001203e001466582b500d2004409681930cc624ba034c2b50002407c0028ccb020236641db88cd0dbe181c30485fd0dc606ac35b8069008a04ac09686cf068a0d9c28786a103fe243c12380b1003a039408d91090c1a0ef43a992f5064a246413a81ed1e4101a615a8001203e001466581011b320edc371832b03560bb41a2806902860d9c350890f048e24e494b80b911aa249c495890917f623e205cc2b50002407c0028ccb020236640d586e3076e01a40a183670d42091c48780e5003a0bb40ff88cd0c1a16c43a9827503da02e4790406985da05241a6832105de01a40e942b580020ad41ab86e2856b001400086df078217f430482b502720ef420242b580021b7c30480050782047c09c84ed098e23aa0d5c00503564fd466541ab836a00041a381aa85473d3c3318f94800b46940024257971a0f345e7400580021b7c09780048487065c887419387a6242a097c6090bfa0ef44ef400580021b8c36f85fd0c160adc002812f098e0bb41a2834f0d6e181c28e827f021a138c4d48256825f0004371800506ae0a8a002c3510002407c18d8447056e1b8c1a3910f056a064c1db812f06ce1a844878243059200121a8c2b700021b7c15a831b0dc60cac1a2834705da04bc1b3860b0bfa09544e986a1077a3f6c218431b80021b8c15b8193203e0edc1a3910f05da0ad41de814f06420c6c1a88d511c56198c22389e886a30adc000901f0dc60d1c88782b5076e064c0a782ed077a0c841a8831a87a724c47ac8e2c86a3111c2c1890b0cc6250218dd01f06350c9646f88d30a0e235a18dc44712320bbc4ed42c988ce197c46241b9888e06e215cc3c111d50ade00082b5028a1b8c1a691a2856b00043718183878a060a158c9190cc604464db8e34802700041a386e280030004009812502220004009812903370ef41e084068333504475441118002004c0928001022206646cb41118026000405184c70d6e0444329854d07820edc1e286cb085e0dcc47e41118026000405184c7018a04a435b83bd076e27dc00081110336157213dc3ef07d633ba088c0130002028c26380c5024e1b841db85fd0c12181c13d80130002028c06286b7077a111c3b2827f078a044213dc6e10c1617f412b82b51add082615891c0830b0c94713413b8cba198c7a240138782004a06ac50509ee28da009c3c5002501a62bf858b0275004e000827b025a01a4009820901aa061428582b683fb08148644185868a1b7400081850ab9004e10486dd057209ec000804505da035435b89ef077a3eb400984e509ce0434a1f83b706ea00641128615049207f2009c27b057200047d6822f02560bb44f78209068a1fb4022806901aa49ac08d81b9169a004c1a9884d03f224b416489bf134e366c7898f3501061ec2164c65d0b163b8a104c27b0fda01a406a800124d641cc9b586e103fe153427085fd04120ef497a4209808a0bb41de812b1f5a3f6c8ab8363045e213438282c9134e082447d89cb11ce05740ad878f1e5d08264ca85b104123e3c79c82631b3d0b2648c893f2732284c199865d132623046ca42b98d4a09ec000806901aa0ae41a9890f025a241a121c90f0486246215cd36b09ca138444242b784fe07f213dc27b0002035427086a5029e0d640fe427b80d209ea151c34f029d0a7e19c842084f700042ae936b0ca60d140c242438cc6259432e815b1c5d061661283b724c610ba034c0d50002066c370806911d204ac031940e80d300040c2812d05da00040c2804524d606642ac819b20e60edc46686e10bfa15440a880d5216a0ef40888b4d02563eb4034884d03fe0d84117870505ba090c4d382091f3d090e2219399128e271426680df0ea6175c0e78f18830b00040cd86e10bfa154406a90b502220bb413f851d0642053a088c1b90d9e04bc36640d58002061c08f80d503064dac37084e1239903560c18001030e4dac2a681850dc2) (ReplayFast.packedGroup 6 0xac09a81392346183c2ff8255069e00ac30386810d42235c3678060824b1a9c0038377024a0afc05985ff0da619f43a2943f169a33242c28cc2824b00ac1ae802b016617fc36786070c1e1a042cc859f026a04e412a834f03c6018615e83550dc20182059c12501661a92092c3c50d4e02ce1ad802b805635ba030c55913c100ae47383c111ce00ac1a986a103f60edc30386e113c2166c37588d51f7100ae4738125000e0ddc01583c1057d00ae47383c111ce468c0158125069e239c350806100c6235a030c253000e0ddc3408817057900ae1298367024a001c1bb881704a648dc47386a1081a04941a7851100c204b41b184c5076e1b6405980d9068e06844f093d70055075630785ff04a2001c1bb8599194232046668c67286e0832092c8e707820acc30785ff04a6075428a86a5248a0944367812520ba119c2c184bd188230f2092d245024a119c2c1867e8567183c2ff825303aa1454352924504a2239c2cc813f0cfe22f4464858b0782001c2cc8c092456257c91641d591ce0f0412985ff0d9e145420681d51972124c23341d58a2a17fc129800706ee183c2cc81d504aa235c47188bd0b16232465d82b307c1075647384c50a2a1a94402858f0b36239c28a840d0bfe094c307859904a246c4365850d05662e245db8bd916ce07545e3458f91ce14543528253254e163c402c2dd246d163e20685ff0d9e183c340858f0b32166c12882bd23621b2c1598b9f17122edc5ec8bdf16ce2ccc55083e1100a112c32286990d5a0a146c4451584a61454473425391ce0f0412984670b0615fc626425384a61a941e288e68ab3001c1bb85990dd21bac5b889e31552236c5ef42b3800e0ddc91e922b0b4a48b2129c8e70782239c35082b3076e050c1ac88e70d4217fc00383770c1e16642cd8253081a238c915922d0b4a2f640fd88d48057001c0108c53198a333c6138c69005619742ac467f92e6001c2cc88d28567001c1bb867f0cfa166415988fe9193001c2cc8c0118be232465348e78e72313a46cc4b301b1235e00383770bfe167c95f48d59892162c61f48d3987a31145fb895f18a9234683e87ed2119233603e8740890b12148a8838c890b0e349e2891288b3116424242d98ac20b642b1478192d2093c301878103c918a64668eb286e318a41b848cd858e3a8a463cded02b63512462c4c5000123060e28663114d1d0e46e895118b6244a09dc13b1f02197c7a04491a85a0ee460a41178e86045c00c426184c21242177c2ef142122fe25c83b30905030e4e180c31c6522ee22a84b884c3097413048ad9e5a3cfc12f8d84914b177c7ed4885937237ea009c0a7002509861308d6889233c746ba41bf8c6e06fa247c48f0921220e0e88625047909361268aec85f71a6417d4725886e4ea2333c3cd21ca1c9440185850ccd21b637588578dd22efa426c6e915510e3e2f1838e90970d0c90543918bc60e4490a47f98d3a25d23f6d07f08fd0eae32883ab13fd098e13190cc8f9b07ac63b47b19746442c5b5479f8bbe1e7c89044218b2210822dac62f0b691d76345875c8b6b0e4c2da448788ae121a3cfc3b324290c4e1a183128f1f1a741438842866b1fbc7e083348ab303942ac477f8d1624ec3c345fb9cce05ac6fe41578bf6055c76543198d9a39a40bb8de6807700ec18c434f800e0ddc42b433f867e140c1a747458d0219fc3a247658422084c7b2433f867e2ea2382c7050ec91d863b0875302d234ea314c5890c511c164bd87048ecb25ec76f85731da91d860b687528c23184445d45fb82ae17ea3a9cd931d0e059c72347518af6508238ccf8f1e123dcc687895f1f0d1a4e19c869282af055c4da8df302ca37ba388c24f0c620822382c5850ade3b62366c16b02e237fa33dc5851c0118a62c28e6a82af055c0a98e46847f05540a98d2e808f08fc0234611917e0bfc18289148c1b230c691438788b20e1c00c46019b26391c0ad8eca82bb05745048ec88bf739bc0b48e068be3359470b815b1d3912f69d384bc811302243884335866a408a009c0130d09170e31484468b63115c24243298e72139a102c329040916762c8868d195116069cb89908af31dfc45645759106296a2b5d44f27822eb2292cad709822b42280c6890d0e1a2c54244ed89da1402283c6b30f3d13ae27784eb07b6158a273c5072861135e26b84e68a03140429285710aea3e62280cedd1dc215b476b44ed8a0213b22b3c2130bb9139e273856f0aee3b722acc20f118d14967ce85871f45028e22b80a309d5143e2c1857b1d8d141e2bf85830af63b5226bc56909ad13b627685791dbd14062b2856b0ace3b52276c57d0b023e6a273cfa30b123b8226bc57b0b063b7a26ac5f1221913366ae81731c0d124e24985030a0a2d3a249cb710a022ea223fca4b21062d0a102cb73086e2e420b0c21304160814775415d82c205740ad8d9082c339140b08d3888cf330c2c58c5087ab14cc1ea444381e21b4221dc44d216d10c621885270a622e0a218c9430a4624a2217c3971661108665b862119162172202c44d21b24cc21f7c5df24290f9e03788a487ab14944a1435185da0d421e9c6490c56086c8f4894b20d219bc86d4351967e0cd4523434f89ea2f4a19fc4f917310ca6220843d169507164c381c4864b1804308840886370da41d142b7856e1d44479815f1375))) (q (q (ReplayFast.packedGroup 6 0x22163fe844d0d1e164435884fd0dee4bc47d989b301e2434c140875915921a6c5b7831723b23f7449193530a7a2d2a39fc6190b221ac439f8a1a90fb1ff443e44db8a72136a43ec4f5106500ce15d83fd0d1e0f2c43e84fb088200ca43ec2bb10ef0bb43768bac85772eac15d8b728def50643c342bb889a0ff434783cb09f61bdc15d856d006515be22684fb06fa3194074847287fb2a342b78a7b0b421fd427d908f0ae60ff22b7c56f151a0c7c53d4865889a086c1428c2b05d61eac3d690970dfa3eec23884d890830df427d83cb10221bdc4018661265912a62548b22907b283437682ed141d156e22585930d32156a41bc527126e248c62b894e905f0c7c2b783fc9053029c05881448633162418c4817a7ae2f542908bc08fe32d3c17686ed16a11de60da867c8c531de44e086288ef322146ff467b8ef2162433d47798ef2394a3d9c1731be51d860af8d548e570d0c18843fd8c460ff238ac0cd1c811c2619091d2881718bc20546ab8ac241042af45c78d36171a2d8c45d0d7221da2ccc14b2612053a0cbcb1512ad063e8d8818f032e051225dc3b1224112a680285211655129e59f8aa905fe278a24ec6912651122e194811d0b6110e62a7933c880714342a88402880318fc1e484390839098e10e826287ff25bc1818a5887fb11341e5914a8713142c1dd8d8e866b0a1c34b8334870f03ec2278287065e1d843608708856703ec3ad87af10e9064e0c982b286af39240b38d94860f1ebc3ad41db88aa22fa0e9ce3b02a63afa0e0c4c3000104de28b838681af028409b80d6827b476c6db413789520aba02ec05d0a2e076c2cc831703a64764083921120aa3ea4031834506ae04dc2b0814f112e135a09bc05d0a2e076c2cc831703a647640839211044e3ea403186bb07fa04dc245811d060e135a09bc5170335021e14191e480bb074c18b91d900ba041c836405d862e3ea40e981db0b32003c11391d9020e201431b849d071241549088063026e04f41ff81c102460d142b08063062e074c8ec81071b2e021c1f2822f05be1fc41618cdd0802017438a8d1e87ff4154031831707fd04f618b81d303b6003c11391d9020e201431b849d0712484482a8063027a0ffe1ff81c0827b0c5c0e9838924224154031813d03830d5c0a7413d826e0c5c0e991d9020e365c113882f037a26547d481db0b320e24908806307ca08bc0918087080224b41a28561027a33d441b8864826f0c5c0e9822720aa20bc0e084a7026d100682a8227062e20bc0e981c1094d04de18b8fa903a6076c2cc800f044e476408388050c6e12741c481ad00c6053c2008d9707fe20bc0de9211045e0b7c09b8307868a158209bc577035a24b425d88cf0e561aac1838e211a76395c72787b3040e04da395c58b1edd1aae183872b10f90e2640280c483b70c5c0e99055044e20bc0e0806303b6103c1df83bd094e1aaa0edd055044e129c1e183c10d55074e18b8063100a089c96e81d303b6205c0878019071218dc20483c31fb51c5638a8306902f41544028063062e3f7c1ab80c50289201614a810b21a5076e113831700c6076c96e47ed8a1a455a3d3c6270a021b223cec69b0c8e07c481447798b16380a129d3590a9241b412947618d3a262a3a2c2ed15710d4e1a98d6e8e6b0004353443b8d1210ea36ccec11b16056c71e46d38da62224182830113351b4e59689d505fe2a6a367c36106ce0cac852443b879a13f421d46cd8002465a365c5431965098e34c826285b34b2428882d88d4b08741998ff50f4e4412255c5df224212ac35146938d664f52342c45d07be40ca340c06f06721cd22f2c345061e0a2224dc2ed16b21bb45ab4313820e0c4a134c21b050a0bfc1344263873a164c359844f079a210493691ef0fb6098c2f24403821249d21fec40307fa126a2bccbab168218b4555451386022a42159c5790a260acc48b43e18c4e18845b342bd8d121a1c5cf415782ae0f8415e467fa5a606a21e9c2ff07a519f6083830d06863faca074679864225a2316c0fb0d120a1418086c9180e21542fc935e893f127c400439f873e190a30ac64b235a08647db460f843a464433b87728c1b177c35144a786a60d641794007800e129a009c0070025011e0038046815b001c0564607800e282a2ffc00723b9062e003818a8bf7001c9f5459f800e3fe22cdc007262916660038828809f001c027458f800e2402058c00701610abe00382ae8ab3001c8ff4515800e478a25ec0071079029e00380a6896f001c7ff449d800e3ff224dc0070c29119e0038684885b001c35d91e3096d109e10e9104881b09cc13544058792126c21c87cf0fb21072092c6790249045e908811687c7183466e4319863235640b1815f1a6d0c666d08ede83271b5c0c941598bf605640af8dec857b055c15e8319136a37ba1f0c16506310d3e16f87ec85f303c43b042bf89ea10120eac4f503a90af60ac86cc856705443494255850e4f1a129c4c511c109462969090841b1a743ce41fb8a521de20f1c6890c590756346889e824b1a64975405380a60f8a057c0af0859033e34c849c8167193c0674061884e4b3a015c30305f1001e00383c10e72001e09283c50d4a00ac1ae812523460184a1f800706ee0afc05985ff0da6049435082dd246e131c5a681d480c302cc0928061078a1a941ae802a80c3) (ReplayFast.packedGroup 6 0x4674a0282ad1172175c05b846a8067002c7e5801f089a16443588059006602345568beb050a1864525821d09ea026c3be8c8b172602ec07881050f52129484583ab17d104167e58a4b155a0b7c9b18825193902ee7e58beb036a0c8455680630b421fd42c88145016a02ec2aa8bc3235e1f948fc8af08177018c0da8321028a402c7e58a4b0c82168433f81a70656019c1358271037d026e00f8fcb09ea06d4190800b155a0a140318637089a16843fa87ab0fd6200c9988b9300ea026c0a280b5201646bc23b847517860ddc25f855526724af421281a681373f2c078834f24710236448801f09fa188400580590066018c2d087f50b220a1418086c910ba216c42a87e91fca023407886ed064206d4524814519162fe405a900b17220cac8d79425178102369898c0680b33f2c16f801f00b2007c5f5862109fa15e202cc0fb1f9611343768aad14960a148c887ad0dfa2272019cfcb1101007e43b8baa8017002c5d5887700170ff4347809b09f611341be800b0066007c14d8317044e3f2c27d837d0c460f2c226822f0ba21a3c2c886b10fd61f9484b87d521ba1ff47f7863507e617f497c81cf007a0234078805921a6476438982810f921d640fc85cb0176174c34d8aee81772fa488185da803f00cc7e5809b003e2d0c05d87eb212e1f548818b408177026c1fe844d09f600cc7e5801f16860414408837d0d1e168423b847303961f4c3ea87b710ba02ec7f741cb89f60df431183cb0ada0fca082c37d0d1e168440188010dfa425c3f4885f1fde11dc05dc2a50f4d026e01982c916e500fe1e783d10ddd007e019800b07fa1a3c264809b0b4602ec42a801f16a63f2c5ba913906021b2200fc0bb10aa1f943e7800b013616941fe81cf0b46007c1428033045e1a3c2d083cb05ca08f427d863518ca15bc1f9808d054a041438190811842016401f92c6820b3f2c45c40bb8016026c2d283fd0396168c00f8033045e16843fe80bb0796041445181d5047a13fc18082e50eba43ac42e80fd01fe114411041d5820a228c1fe800b0066026c05d8fe50b4a072c2d1801f050a08bc34785a10b221ac40fb81d50eb2114422984cf099608f41e5828506020b94175885d044608863ea86f307e60fe4389808d00b1075645183cb0ffa19c411e84ff05ca136442e80fd01fe1f541f983f9011a075461041f7820a228c1fe800b0066026c05d83cb0ffa16940e585a3003e0a14117868f0b421644358844f047a1d6427f82e50932136442e836d01fa03fc3ea86f307e60fe4389808d1841075638987b90de60db420985bd074904161fe800b013600cc05d868f09f60aea05dcfcb050a1a3c2c88b53089a3f942d285a30b4213245ba9139060218b4364892310b61fa423980bb0bf20f341758b4b09a24fdc5a98b7522722d6c2aa81050a3a3e5a05dc2850d621134264913906021b2442d87fd0ba23ecc2478b5b0d622b248d38b6f22ee148c5a5409b8176087450d82cb0ffa02ec11082230bf217ac1fe82850d1e16840ea88a3114208f427f830105ca217442d90970f1616ac15682a706f2039c0dd809b013213620ddc6f5249502ee1fe85a1037611343f880bb10aa0c5205dc1bb089a1fc431183cb1142228c229845107fa0a14005868f0b221ac47f28701047a13fc18086950d920bac42d80ff0f1631e4156821501ce02ec39387630dde1c2c2dd82c104ca07da0ddc3fd050a1a3c2c886b1059606ec3ac42cb80660ff42d0880f10aa0b2c7f78315847a0b9627f83010f4d0b2e5a9825d1f962dd212ec285060242aa0ddc3fd050a00cc34784c91fca06ec5a98fcb16ea0c04310913905ca1b24564885b058a1e2c63c41bb8016164435883cb0c461c042dc81bb03aa08f61768bac8377188c358859107961c0431c83fd0ffa0a1400585d10d1e168427f83010f4e1364396885d10b603f407f90970f163fbc2d582ad054e228c5d3837901ce02ec2e5872703d606ec377403380160ff434785a10b221ac40198905089a0c5444d889913662c0431281d1050a0bfc10d85072186501411e821308d60c7c02d80b70e260ab461587670f1a1e2407e90971fca1d642d591e906f61bcc38582cb04ba16fa283c2ff050a07442e8868f0ede1e2c85682a688d7086c17f828503a21894226868f0e0e1c4c2358573047a1dbc3b6878b0a0e3f9415391e9058a00122dfc5bf03ed15ce18f805a88d7086c17f828503a218943478c2b198203fc02d431f85fe00f41e88864862b1684019890507fa1a3c235831e80670ff434785a1099200cc18a830d09ee147418f81d108d62eb41828f0303ce075c8ec933301e220dc3ae446b83a2188c0ea431f89ee272415dc82f0ae60c7a019c3fd0b422d4c4d981d1062a2dd418284fd061a0c54264851d1e06079c0eb91d9266603c441b86d0801700cc15d83fd0016203c8ce89b305933f2c164400b80660ff415d800b16021cfc1e68b4b078e1ff45a9844d0d1e16443588ac9050647e43ac8b5b0d362dbc2358fcb062e2dd49a9800f23b203c408393270a3e3e92235c5a1136611ac182888880171cfc1e883cf0bf23f945a9844d1132226c30c868f0b221ac4142875905da2dd427e83010d920bac42e80fd212e4b840e5800b0d3e1a74564469f8d3e1a6c564469f8d3e222c50d473f96a621f45ad873f16022214444c2ed16e9)) (q (ReplayFast.packedGroup 6 0x2ac2cf402d9e66030c72282c71ed100a6058811a804718bc1c990f90a2e0f0c81b402182a2365a006c00d19220eec0068c9101ba161464b400d8b2a16440068029193602441c08c1f005a00a464d85910b2a00341c1846d193e024460f8023185a164c0948c37013a04d462180210062497439d802e80630ed464a4029805200c2010c023004230b2014c029183e00342ca859107060e0423883ed193e2ffc09c858b188500a62ca8591001a0e040148030805b325c014c3ed07d62ffc09f8c9e8043054c0ad815f186e304c95d8ca2801b00a4621802d193600d40118c2d004a00343e18021006e00b464d87bf078a3294a31820f18e24ac462e402d8052310c3e18731004630b40168c1f012e11bc965402f892a0c6a016c0210f7a00a4621802d186e00a462181290afa327a016c733004630b401285970b2a01cc04e829d092a1bbc6518c9500720104609842900f500a63de8021005e00a464d846f005a307a014c3c1192e1ef43e28021004630b42ca8593076e325493d83a11946104420a802900fa304a017c7c30e62008c616802f2386307a017c7bd004200b60118c2d004a165c2ca8131023a2ffc61b803d013a1bba014c023185a00942cb8595030e064461b8c13013a037a011c0490106328c0118c1f014200a464a91bd1936159409a8c9e805301240118c1f21c606246099277091a05440418ca3015230dc2ca802d01020412011c049015230dc06b8c910042165c2ca8099005205440c48c130046010437786f10f7a1c740488c9b07820edc64b9267192900a602480a9186e026406b8c91001a164c06c848d00521f1c18d8c95095e326c23791c9012100a602480a9186e026406b8c910042165c2ca87bf0122326c257802f192a11c40148c9f0de200f409c8bfe8107012406b8c910b26063446c90e301b214ec64a8c1f091a326c18d92610121012606b8c910042165c2ca8c43009205440718c1f012a328c0cf8195182630dc011808300820264377874d285d038e02481511886035c6488bed0b2a164c2c880a124ee123404a8ca3033e06840ca84b10966304c6478c37192a020c020831b0f8e1ee43df871f070649a42348c7120160abc30b40958aee310a024cc4321c6307c06b8c910b26038c64d857108de024465187bd0f861f143988049259630dc04a904b1152123418d8c9481c714ec2bb8ca281bf010437740d78776035a06ec3bd1935035e64b8bed0b2a164c1d983bd192a035c62180a9031630dc64785150d6a062460940d79936161c64b40918b2a16442378382806b0244018c3c1192d00be2ca8591070500360068c4301be30b40728c1f014203ac64380ed19362fb42ca85930b2249dc06b91bd091a11a42408c9525123242006c00d015230b406e811d183d00360188595186e003464380ef01ce038464d8c1f185a12b48719277194605440c4848d095e304c64a802d883204f2006cc3701c6307c06e8c2d01d2326c04c802f005a165c2ca803510461bbc0208c130312003201ac6a1194a00d42c985910bb1038e018802f005a165c2ca81350262327c5ff803d022e30b4071809d19361bbc3879271077a324208bc1b521c504160988bfe801b01dc00680d281770c3c277860907b61b842b140b78ea6026e04d816f02d634c204dcd4702ea37ba046c345268d022e31e863f1725016e14f80cd0a860e74092405986fa18744208f4c803f0ccc1e6853d01f620fc33a86690cde19dc983400b822a045a002c2ed003e0014005805d1651007e04682ed0176007ca248bea803f001405d81a7061a023402c8305000a02ec0d381050f0e21743b8909710b6007c37b82130ba21d7c0e8844d0b421fd400583e50d620524781812b024604d409c8e771b6a33e404d80b7007a022c02d87130f921c1c2ed823910fd0526182844d0b421fd435881e703ae4764999809b029203c44aa85270da1069e1778b408293132480481e703ae46ec8ec93330292110a095c6f704e20d9c1698c830506197c57740bb820a0164046801f089a1ac426480bb060a1bdc3c385d110ba216c42a87710ffa430c2fc821909a629242e98a4514061fe45189177025502ee08282ed00b202340e880050b42007c3fa800b07ca2d0c5f58a4b01762fa46448af081770bb42c8862517d6190410c81bf172602ec0d38af081770bb422686b101762bc20dfc6b10ee9069e10c8beb0c8222e445b81d10c4a1644358876f0ef620043aa823b0ef2256c293833922e620c420680f503de4a5401f870e820b13d400f408d800a268c4f2800b20a2023205dc7b70ff246749978bc2813714648d38aee80b32aac376803385da2ab2002c01f001600cc0028aab21de260c30c82df089a16843fa85910d622ee455684fd0d92216c02c8433108501662d087f509fa0b7c339857500550016019801f089a16843fa85910d620a1402c89e5287622d431282ff04360bb45f584fd0d921bdc641802b04ba217442d82150eb21dc43c582c5280a0014156405980660b7c00f85a10fea002c1f282ed17720164046c6ed13cd016627a8285089a1644358826900b23f943ac91e9011a1dbc3b8878b10ba2a7c88d82c515e1023602c8fe523d211342c882850d621d6410d81d10c32220c5f994050ae61c5c3da8341058a320c52540598436074430c8285101e1db43c490ab19ce) (ReplayFast.packedGroup 6 0x37a015c6ed0dd20054577832d050e0b7c35e80ab060220ec3d587df00560544635834b17aa027c5c8853100de460c5b982d90a2203c488782e90b06364204fc6ed0dd20054577832d0d7a02ac1808287005631ac5ea883b0f5a1d241ed809f09e6140c2b485831f8e2eac0c98fc92505027e37686e9002a2bbc19686bd01560c04143802b18d62f54345888b07f6189c1608b73175632a49808bc080571bb4374801515de0cb435e80ab10761eac40e877d0f520c04345828711661ab44ac809f17ce02cc5c8865101a22f5427c888b005631b48a789e481a31ba4376801515de0aec21c919f111502ce35e80150dd21bb44ac86ad15de0cb4055883b0f562074180868b0efa1ea4459809f17ce0a1c0598bd50576222c015862713ca0e245b940b38dda1ba400a8aef065a20ec3d686fd060213e429190e70842222c5d58be10c4e11f45b94015a2ea005204ec32d050e087432391e520ce42143ce81f12166038410882db013a20843cd86ff0e361ccc39e826f01a202146db81fb0205005600a85b701c5005600a86ed0166191c1548b3b26864fd40c582b30d160a14180826d065a2b5456d826315950ace52b8a91153207ec53f426d8d5a1a2c142830110761eac3d4877d103a1e2c1fa809f15aa09b456d409f8f2a0a14323821d03e21a6c62d8ae1230e171c956826f2746084416a809e8553191c10e82df0d5a0e34242887110e623bc14381f10d361a2c180883b255a1d0c57087ab0f520384108877d103a461c13785c7013f027c04284972225038e89a80b3802a1bb45748951154a0cb459d934327ea20ec5e68bbb17161eb427c86fd21c9005689a80b3098e00546b782dd05a61bb40a8838d050e0ccc35682bd05524ba4962827108920b1c07142a98dda05441c68333043a0aa200acd6f01661a840a882dd05a61bb41c68333043a131c00a82a985ca0b2200ac2870d6e0b7c3568c5b0d820c0418192c5151225fc224844b089a16bc00a8a91153248649ac40b3816635bc169868b06021bb40a8838d050e0ccc41d87a90f160aa405a821d05ba1a8c2e881170592147c15982eb226a2f341df848681670bac6b782dd06661bb40a8838d0d46174408b82c90d6e14540598aa50dc20d5416583950a920b1454c42cb8a3e1bb40a8838d066608741658a911532033425e867b076a263a175cd6f05ba0ccc3768151071a1a8c2e881170592087489a82e58a3e2e8c55285030602435c3b48bcd0a922eea163c6ed057a0b1a165c6ed0566098428942c99b321bb40a8901f171601bc29886df066602cc162883b179a1eac3ef918316d61ec496485110a06443c6d142c78dda05441c6821d0a3e0b1c27c85e7058a0e548b842c78dda05441c682c706022a645448aa10a9216446548a90858f147c3768151071a087483287a920d241bc43082c9058e32dc5e38b9f0a9209445db42c78dda1af427985030b060cfc249934516ee4fc435240e38dda05441c686bd0dbe407c30482c5058e038c27984e9067d038e10e906520d22184143833320c632dc0719203178d0b265448aa10a0632da163c60906020c0c54c897f0cf213c409684e8858b0ccc376821d0a4e0acc3628301003e29fa160cc6d0c4e1e445b942bb8a06141437686e916762dcc7d58baa856713e486b42afa2522122156c5930c8a06fa01fc64b0432074431285910d5e0a0c34b833b0db617bc435886910de425c3b988270f2a25d46738fbb06d64e8c229837f0f7a00fc0f7870c8397130c0e581da854f193ca0942398d6208e20a3d04b25c6051a14fc26107190a7641287af240d099619c863b04c90a6e21e826a84cb0a1c132426b8d3203742bd853484cb326408b81f104ca1e5a134d2fd101a1462132c65f2811098629c869d0d5a0e1c35f823884bb18dc0318321029601cc3848603270108e6143832f089e0f6426d844f26ed088e13088ac84430ecc1df85c8816f0be405b87b31a950856489806f1615083e3b890970b22086c17f8fbb233a430c441865907d24e6a106c2ff001a4e6a0fbce891d0a198473c41e788820fda0ebca370a46288a0eac2190f39073e012801d2195072e87190de8373112c87b839d098240620d3cbd5000a2f820b8ca4b00de2e4a04dc09b02ee05e40b88d24833f35d43318d86833b50cc77d82a51ec1065666e88c31a3a057c1f1419390ae2f020c6d44528962dd20c5c18b170614845be418b8a52148c5d8418984be311c391819c830f0c44908878082df38e43318e2282d70cc41cf4167873a206c4f8414989ba118a095ce7d0cc63a32094c44b01d9049603e8d6a823714cc7f84117850e087432381f1216642148f2882102ce4eda082c3c90d6608748c1864d105503be468847e81db1acc3c740eb865e0aca074c63f0809039e0a8819281c7186c1f040df86be01cc1b040dd8a46199a06bc6b10419030e06185830afe3ae2061cebd0b163df2050c14513de053a041c083014100d601a80908157213455540a983560e32041c6bd01060c1418089848143264455c82ff14b102561d384b88123240c55c83331401020e1ff8a4c808301044404031815200c2040cbb90dd21bac253407b8dd61bb45f4407386ba35ba024c339065e20f2020c6e90dd600f61768956806f1bac0dc40358dda1212016c0c3005900c617a829501a500be06980d908c2)))) (q (q (q (ReplayFast.packedGroup 6 0x4d64816832b06a6090c20981d918de40fc79284171acd09a601e822d072a108421e841502ce0ac430f86410b2209a41cf85d30cca20e481390b3082509a61168395084200f420a81670562187c320864f23f64cfc20983a107fa0f343499175099d08b601e80010886059c15886cd05d208b4210824504c609a41cf864f20e647ec19587a30741091601e81670562187c20a86410d46177c2e8839f082642cc813843d244908b617481670562105432986e123f6104c19583a1099e1e8c57082630c1a0e7a0b3c03d02ce23143514167807a23142e8803d082a1904209802f07460d148fd8289045a41cc329851f0d060e7c21090b30d3610f481388390cca17a40b382452276110a1d1c6a705a6104c20a83a125d217841cf41b787464b343e381b70de1108621086ed125108fe3fb823f118d028e28680a28a2714b482643858bc60e147ed414f829e181c0a245078dda1bac019450580e6233204fc591013d13fe2e08664896b308c7f34411882201f43d2447b8cea19c4357861482f71eb43a486fd0f5241bc63092310afa05ea1d7c44d0a4e12d2183c30710890d5e1e5942a82f70334296817a86130c2406f402d8c52160c0164317a0da4fa40694187862e061a185c36d071a00f41ae835f00b60be2162c35f03f60c3a116c345061508ae233921522b616ca02dc1f10c8e016a0c1cafd0dda0b1209ac22b05ee0bd4305822d052a0eba099c0410a4e2f52081c10306fd04c672a8cbf1c9902ee0c18133026a06d408e81310d6e1b8c06f80bb05ba11ec2fd4131826206d409a813300e6060c1de80df05ba131c2fd86b910c623dc1ab44fd9226237400a803c878b28d400a830e86af0f041e2819b008602e40fbcb730dd20b520e9c6e90dda00ac5a041c5825e0d743748a4882eb05d43b0417385064dea0b6c319050e0daa0b4c8a7038a19840e9816d1a9a05a44d5416d82e605b46fa41d3838a229c330835703ed05660ac81d31d0513ee323869b25cd0bb6356919a80f70bb403d419385da064a0ebc2ed03ad05c6176817081030bb4040408b85da022a01bc2ed006d02ae17680aa81430bb405040a985da02a2048c2ed012100d6176803481070bb4041404185da01020cbc2ed032d13be17686d289d30bb499044d985da1c92126c2ed04991346176886c899f0bb4308433f85da0cfa265c2ed25e503be17680ee89670bb42c044b185da15aa257c2ed0a4904be176812e83570bb40d5425785da095a06ac2ed01a90636176818c895b0bb44f744a785da274a004c2ed001112961768bb889330bb49dd449785da4eba24ac2ed27b1124e1769394891f0bb45a6448785da4782240c2ed218111fe17690c488ef0bb485f447585da4222239c2ed117111c617688ae88df0bb45f1446d85da22da235c2ed15d5118e1768adc88c30bb456b445385da28da224c2ed1485110e176893c88670bb4517442985da2c32212c2ed16fd1086176892a88330bb4540441585da237a209c2ed120510361768b24880b0bb453543ff85da224a1fec2ed12890fee1768b2c87f30bb45d943f785da2f3a1fac2ed15510fa6176893487c70bb451443e185da256a1ecc2ed14010f461768acc874b0bb457843a185da24521cfc2ed12a50e4e1768b8c870f0bb4511438385da292a1c0c2ed17790dfe1768bc286f70bb45a1437985da2fa21b6c2ed177d0dae1768aec86c30bb45ef435f85da2e3a1aec2ed148d0d3e1768b9286830bb45f5431f85da279a18cc2ed167d0c561768b8486230bb45eb430f85da2f4a17cc2ed17c90bbe17688b085d70bb452c42e985da23c2172c2ed15250b6e1768b4885ab0bb45b842cb85da2862164c2ed16c10b1e1768ac6858b0bb457f42c185da2db215ec2ed12d50aee17689d485670bb44e742b185da232a154c2ed134109be17689e284db0bb45e4426385da253211bc2ed147908d61768ba884630bb45d2421185da2a2a102c2ed138d079e1768b18833b0bb45bc40c5852a0062053c6b9014e14340624011833a00420ecc2ed25f5071e2bf85851f05062e17685330a5a2f0a094c129031634041188cfa831708dc11a8ef082533bfc79f82331a11040e176895b019a2bc2071c1d10d1e1b52070c56305623b62068c1e7134a10f44d740b38a8e468204fc44b0d1a03b204ec3190e5d00ae16f801500560b74059802b063a054437686e9002a038c5ea80d117220b7c015809f05ba0a64577832d050e22d4459821d02064ec43d590690efa218465b8be10c663ee432381f10d3602745708c5b255a09bc2e8876501c202142ee41038a9e0f6c16e86e90dda0c0c4f2810900ea118c30b81c681c7005437486ed01a22e4407183ab17cd038e37486ed002a2bbc196802b05ba038c0a8829912920272071caef050e0b7c4ac834b18d60bf406f40d185be0054015809f05ba1bb43748aef043a193406880e317aa0c740da81031006201c3be90690d9e42840f886c517ce30a43198cae820743949988bc121762eaa071c6bd0dd21bb400a802b01a2193420882dd15de0874356831d017e06d408486850c2e064c29480e321420c0c4f2934903b22dcc102928507922eac0b38fe917ce18cc5f040e38f561ea440e89f117ce18cc63b8be1250a164434381291755034616e82df01670d2c18e80de813f0b7437486ed09f22f5418e82bb0696) (ReplayFast.packedGroup 6 0x8d20aec36d007a0c641c6832f02da05749a2830f01f605ec811835c82bb0c2c6cc855d071a0c6401e835d02ba4d141af806f02ce4d642a4910f1b320be429881ff1ae5059e11a838d007a0db4185913d0b3a0d820aec31906ba087401e816d1c3614340ae835f253203c4326806f06da0c2c94287cd04f5057610e8e1b0a1a0d7c94c806f0d960db2092c1b10f41045e00a891281ff0d4c06f40dd85620aca057ce931ac2056c7074087a2ae044c10f920880db0ba406f4035832201f2013c0950dc2194c31c86e320e6021c01386ed002a28b45208a210d320e7403683c50aa200d2036c4f901b900d63708653012a41cc89f80270dda021c00a8a21145a29041ce82df0d6e237405680350e2a0e32013c0950dc2194c31c9073015e045c036802708c611841e8824d08d60e74135406d88661254229844905360e1a013c087065a0254057936b20e61b8432981170d9a11d400081ff036a18e4371851f12ce143c4c6802703e207bc0f684350d4e0c8c1fb839304ae0e04169829d21ca1a7407e80ff1006200406e87df0f2a0e6420e82cf0dde01b406586f8822f0dac1ae815d05f102be36b86e30aa2059c04382df012a1b8432986090a3e41cc185803500021b340ff8475015e045c2198495070e033421e80d91c820ed47214117824a087413280cd072601bc2088181098203c49428230815f1acc23083d108d60f641758411043a12bc2c4887b08ae1a9416380f10a123f5a043c0950dc2194c31c86e30a3e41cc36b80af022e15440b38087071a11841e8824d08d60f64000806f073a107c3ee9027055d021e043937f1079021e83980950dc2194c3718551061600040ff86cd0dae059c19c8087024b0e0421281f100de0492043c339019a078c20c83932252021a0f1c05b26fe24420aec2c506d9045e04a936b015e1b84329863920e6502c2068911063210a41fd839d053502be05786ed012a1b843299073022e20f44888b2b16162c8c0fd8ab6822f0254a05936a815f1b8c2a8937f0dda0254370865320e620f44888b0b1646244c02d838c812b045c8398095015e24442c982f3268e1b8c2ab86e10ca6147c3768b2b161645e41c6916b0d36078c58b84c308aa0c2208bd073012a02bc488883d268e1b8c2ab86e10ca618e436b8167063210a41fd843d00de0c5c8b387450fba1f8c0f8869b204e1bfc133865f0b8902be37185570dae02bc08b8167002a237208bd347015e0f1404a86e30aae1b84329907322f20e34242916b01620d7417c83e706bd02c6015918518d502be9a386e10ca641cc05780b10dda114c18b83f7062a10f40378463022e174c428826d0b863632058c6e30aae1b5c05840af8dc6155c36b80b10dc61b84329855722f20bcc18b815d01be02bc03e807301261ce446086e301261ce49a385570dc243f4091811f0ea247342478f90815f0bcc04a93470dc6155c37086530d6e0d8c28280af096e1ce44c6415d8dda45e417986e30a3e1b84329855708ea0c5c07d82fd098a0b9c3d686fd228e0d6c4c6850f088e01f48b9936102ba145c0ce4317812a1b8c2ab803485e71b8c2ab802e81631bb40b340958dc602542ab86e10c160c5a04ac30d24221adc88a80b1021e0064370860b05e61a0c04a43098d460ee425c4095898a025201ac04900690ba60d2836485cb11bc18f81d100650ace01b8b4085631bac3748318855b0c841374289863a0fd213ec6eb04dd09a6220843d05b5074e0e981c481cf06ac57786e901cd04ce1ea813284c720f45168a2711ba3fb451a425f897a14341df8488848b2eac3748234845b3ee43218340826308b409842238566266418089788273103415982ff05c902a602080a9019a064c081c4d10dda0dfa073c1ab06d503468d180938782024a05dc55f11ee02e2049c35b098a1a840da835505ba034406c807301261bac37681030309024e02080a9038a0ce406c80730326033428980930abe087c8a440938176039c71b8e251b52392472183b70102084c04983bd1c8208bc71f827d0f0a1e0c3e0908118324944722813919c1034616e84c50d4206d40398355097e1adc83980010dc61b849b581ff071a147c2a685fd00fa0c2c9bf86ad098e12148b583bd22461404122825f04461b1c4ee813909ba19e447f80d084bf28b45208a210ab6289a068c12901a21c6212dc379074a0e0c974837a848b27ec97a422d8f960fc41f58ce483b334bc70c825f1c45059e0b383e08383059c02041bf85ba0c220cbc50d091613aa009c48308ce1d3c0a0813f0e22004a0b3c03d032e059c1cf80010bc21a8a0b3c03d02ce065c36682e90002197c20a8413050606fc195913320cd06fe01e81670cbe10540cb85b7082642cc41087990dfe20647df81d908861a64320936b204a4dfc1d04197832e0e7c1ca8421007a059c32f8415082642cc40c9039037e0a2487e83a107d2421499880f126b20ff20dfc81f20d620640cb839f0b260e54210803d02ce198c32d84150c82147c2a483fd0d620f3412d8fb4832f0e54210803d02ce198c0cb865b082a190435b864f1b3247ec99f851f229e0e8423f83fd04c608741e685911f6a06fc3ed83e90836070422a85152275059e116826904c6059c2558d9882cf00f41168395084209a4131824503820fa420a81670562086430f839f055a0ff42a485b1268e)) (q (ReplayFast.packedGroup 6 0x3343f987fb0bea164c2ca85971f7e1f9c3cc825508f2416c16780f301ee005410381f48133009c1c68345013e002c34484690132098c00a800b0a061a2459184a91656130412887f320721f9c37d8833235e17a42f980b50d92035c17e82811fa245aa04cc027071a0d14195809f0016140c344848d072a10c4052883d111e22345958b0b042a1134991864d166243a44018801100e0e5c21f877d103a1d2c2c5858502fa05fc21d82bf013203e40648369016206dc48840b183e242cc17682670426073a052c02706560a1c8bc800b01620f1204fc00b010f23740138345022d021622591f8807f0c34043403d8dd2002a011c345004d002e011803f001603f4261912480170214187800b0632033c01e80fb014a08d419f809f22e503f6067803d010a0c3c005831905aa1d6c04fc085061e201c834800b0632033c01e80fb06d620941ae403f86c2033c01e800b06320214187802308e20bbc01f834106ba06bc04f403f807e002c06786d70695033e01f832b00160c640528085061e008c1a3834106ba0dac32593fb10d6033c26180fd06c21ddc16a851721c200fc0678023098606d41dd84ed0342076a07ec00b007e0d1c067802309860d041b580a506560d7432593fb10d60c64042830f04061bf410e912505aa4e3c33a87730c560e4413740cf807e0d1c1a0836b014a0cac1ae864b27f621a43ca886b103a219c0058319010a0c3c19a80fd04061bf434b816d02a2008c2468235067e11349a684d306be17cc1e792ed0d1a0d8425d82f903e2171c42382d103e604f204aca3b09b23e7201fc00b063202141878023012a0d0401f803d01f60cdc15c90fd046900fe011917907ea02541a0800b010a0c3c0da836b06a217bc11a84c3285a0f0c4c6400b801600f4011830d007e0d141b5855324220d7c06782f7026a0d74100804d0d020be2067c03f00460d142a9835f001600f40528085061e03c406782d5110e200c3ef80fe819f00fc1b58023068a1cdc1fa82830aa60d7c042830f0d62033c11a844d26621a4440091870931033e011803f068a0c34908810f0216032a01fc03f06d5032e2618136807f0c34011803f019603c47bd40cb851a0d04042830f061a002c01e80cb05723ebc11a403f801600f41a0835d010a0c3c06582030dfa1aec052802307ea17bc11a80cf01e2221c16a805d007e0a4c2ac40cf810a0c3c005803d01960fd42f7823505060d74325811b10d21e54435881d040641ac37e802323b200fc02e82d523060d7c9a982f903e242cc45585d105a6130c354403f87ea0294042830f04de00fc1b085b505aa0f2c9c7862b08f5002e0528085061e008c083836b061a0d0c1898fdd06ba0d24908800b05ee0fd413783410c0a00fc19d83610bde0e2c11a40cb867a0daa052c085061e029401e84970a460d049fa835e814b021418780230a7a14fc04f8340810b032c1a080a5010a00f40118531013d032e05280850a6600f2052c0cb01e202941a08085071a033c18c833506b9033e08980cb814a0d0401180cb0a8e0d7c3248085007a0e347f8886b0fbe0d748c182d905a9032e0528341010a00f4011845d01960d7c324838d1fe221ac3ef80cf09e20f5c16a80ffa3060d72067c0a50682032c1af8649010a00f41c68ff110d61f7c011845d2406043416a91f3072e324c2cd40cb86ba008c7e280f10196044c18c40cb814a0d0419a836a814b008c1ca8085004615241ae803d08ba0d7c037920326ca111c26c93d2813f0e541af4085804604249ac81090046152c042845d23660d7c81d82d5086e111c74792d706821a141fa884b063206d476c83c706d61a5c1a883d31f1a1f8413782ad06a6471c7aa92b103123cda042c02326b6008c22e83410a5e46cc1af402386d6008c0ae87790079008e1b681e306820c64198802305aa1354187852b02ba00f4067886b10d21f7c40e808506be029432484d9079243dc20d8235229a0602042d06f0a561a7423882ef27e608d422d8fe7013e032c1cb836122420d7417c81f110a642cc42380850acd033e1a0852b06321a740fd40a583c60d041b6852b00460b5418c833102ba00f41af85410c9213641e4886b10ce1f7c81c90f70836443417c8397061e115c084850d250612f430483df18ee172490b80a504bd008e0f183410632057401e836d0a56008c11a84c1019e0c3c07f843906bd03fe22583310d3a1504434906f013e0bec1b0915305f1033e18c8341066217bc0da83f505120b7407f897080470d04295831906623eac187823105f208b406781ed06be008c1b0423188fa0d8429583190d3a07b40fdc7ef06b907b618c8517089e1acc43488670ff20a2418c83310d6605b434e81b51f560c3c2278537196a03c47e183f483c7057401e8191868e009a0b3c5df224245f43cf83b3242616ca0aec15102ce0d040ae8345032106c6702857b1c05064683986e10ca60c2a0b3c36d0a8a1a741ae91ad10d241bc0b38251046a0e6c1b685450d3a0d748d6886920de094411a88671f7e0cf436b8151063205b415a9023061e03c4051416786da0fd40d88235067a151436b81510d3a0d748d6819110d2219c227906f1f7e0c3c3f68167063203c421341b188960d740c8c2830a8a1abc066869d235a21a43ca906f0ff23264251818186c20e5c89082f882cf0db401e82510146) (ReplayFast.packedGroup 6 0x154288800b000210d4273407780aa10d400580010a224b243518077023e13b203bc3bf080d01569a2800b088210f437682da807b1b9c13e40318162008601080730062053c011830d009e044c091811d023e002c908929d0152061c0f08129090e3dd46ea803d1e1500860108834807b0a9428340218046054401881130042157c0d2804f2422117c085801920da13140524021804200c40a8906d01b90086010803182a20c34027803d00ee00c417a80550046034c0ab830d007a01cc02780d302a201dc018809b08460ee405b4157813605441d3856281a70c340a8803d0062013c03b807305ee184c17a868300aa0dd406983bf016d034e18682f70c26013c17a868300aa0eec1ba403d861a0bd414a8151007a051492480d30e8100f60a8830d05ee182c871803c829f0c340ab814f06563f7ca07414f829e041c063414f829e002a0abc00b036a031c0a7c023025e0ce40d541498292031a06dc0c70902036a098d3f5018d010e2e891ba8037006c021815f026105266cb80dc827b06742608424826f194c36f854d072a0fe4231826507560fda099d16727a2464208cc0fb02f6095207bc3210c9e4efc8e3920f25620ee498540dd81ba0462070c80901c1037606e80f71a62058c6ff40b782d2002a04dc09b016d046608c8600823713cc8a4818c82331c84266409981320c8428b806300e6092c12e8225045202a204cc5170131045e0848a3a821f055c0d480c6821b337c0ad8cd281ff25a412786e503c9037607b816502f2349a06dc5270621035e89987fe819f0c7c1398382810f031c16e81b5010d031e00586ed0381031625b855e8157018c0a740a9824604740688458814b464c25c83ad0ac1015614980c4809f043c8b0403d8d760bdc3a08605009d00ae21e853108390056376800a801b1e7428d84fa80170034011802b02a20054005838d014a098441e80a50056054400a800d00aa0e34066800b04c200f435b8027015a13e405880ab03fe24440f88e1f1bee162405440b186aa034435340ab902a00f2054c53918c21fcc28b903921da060a052c05516460034058800a80ab00f400686b70056054422a84c30a2a0c2201fc32b004d00f6006800b0056005401e80cf072a0294063853d007e035c00f86c50d86128201fc023001900f6006802b02a20054264800b091a0e3413085e501ad00360058015001a13e401f400d8016074c00586c1001a09140158151002a015407f80ab060a00f4402805d071a07dc141810d01ba10b406d8193015230cc4b0410d801603fc0558305007a20143638055001a09140158151002a132487e855f01b602a472f40ff801a0e6c12240fd8a5206e207bc17702e9039e27b835681bf138c0a440dd843e00aa06bc00d162d00f601e89e4819f00345ca40c7801a289a052c00d16ed027e00e81ba811b08ac47f403f807a00345d5802b02a243f40158151002a1324099803d007e00345d5800b1782157c04686c9233221540fb87fd1fca145c1208f85061a2d02046c03d0056054400a800b011a0a7c5a0403f807a002c3138621007d0236006803d1756002c345839b155501560158527002901061cb80c7117500ae01580550081021e18e8085814a037a02ac1b50cfa4d0c04f40418016021c020402b80aa035c01580558322002c00a84f90992205c0c986e9089e027c7ee933306262794073828115561a743bf403f96e60e3c5f04015811a015401f801480ab023400a80cf001a1fb4499402b8046010200ac09f019e021402a800b004e0cac06e802b05a6036416e8355069a45ac00a883d145a27cc34e80cd0d160c041678dfd0f26160c8c74015813e03dc00a800a81ef037404f8055011a4d14042800d16462c5c58584bd00b60ea415389108057037404f8055011a4d14013832b010a00340158b23162e2c2c41e869d019a12f4326806f00b60ea448880f38c9e173c1cb87468057002c015800d1af6289a06ec0cf01af13f404f40cf836a0644046800d048a143404cc4c70651023600586e917aa008c04c4085811a021401e802317a90236042808d01330f14595408d810a00f45ea4085810a003412284c30d4614341df915e810b02142869298810b002c046800d162e0054513405595b60e34006800b159e100c868400d8132064400586e90132002c28186890d5a015455580cf16820d0c7ee830d020e27945778787060a216c42a800d010a2f0409a81191f722f5422682ec80ab015404c872b013d015602a91791781015604c805506262d0202ac00b13ca140c344830300aa216c005868908960c7400680ed15dd033e16f809f83a6002a04cc03d0132002c04f802b1491027e04c8041013e0e32052c35306cd027e04c800b0a061a24234809f014a04cc01e8bd5019e2aac0d3828301ba2f04260825101ae1fcc2f993c881bb02645558283228e0b4c0e2844d0016140c34486ad06724b147dc84bb224210bc5c840cf861a026401e800b0a061a2494e80b5019e2f047bd9001023a0d4c4b840cf84a20a2c8d740a5807e027e06e80998016140c356809f004e0cac1a98345071a02649a28253014a20f459184a91616085422582510d3a033402d87f30ff6244437d874b227a05fc59981ad196e32d417e897114d10296005802706560294058c0151459029614385030d121304128869d1952))) (q (q (ReplayFast.packedGroup 6 0x152c01580c6802700241bd8797100600ec00f803f22f21294262804908aa50b402086b900a60efc009404185fa02141d2917900660a14169801506220634248875b018e1acc28f8555220e41841a786710cea0b8c17082cf00822162026d43109ae155422340498012007c01f84c51006005411e8049062228ec408851f09ad0126004801f007e45e4019823d0d2212c401d82fd010a1294262837b050a0b4c3c68053009201347e384472861014e004803b05fa007c01f8085098a0b4c138835301de096c4c68879088d013600a84410d66187402b812d1f8a0d3c045844707923f8438283710f9e1f5c28f854b05c61f640638757217a05546254049849e180c0e482d7055602d40a280a120da468201fc0150012007c1bd8803036a031c3ad831126d20d3c22384410c3a451c1aa809b070500ee3d5800906f60e948508382805b1f5484b846f20624e442e884cb22ee0d3a015c7df23060e0a00fc00906f60e94143801508820dfc34e801f065e03340c5802b096208f426082510fe61fec8378fbf0f32202c167858d05a606b40398085063e0bf410d9064805700248ba803306fe007c0c583a5019a0dec197869d050e005401d900d059e07ac169802b074a054435c850d08ae065c05680d1069600b201dc3a502a21e4c81c8fbf0eb60c4405180f1104a0e0a015c311031a08e41508728803f00ec015800906fe0e9434e837b050e1acc00a801f096208f4260844b105a11bc01f8383019e0eac1bc8ae1010e129201fc3a50d3a0d3c045852910f60de48908397096a47ca00fc00900760c7c01580c706fe007c084801508820dec35991750a1a4e9492f9285094a147c1a7808b088e182443d837918ee059c909846f04420b942c88f0f052e3c4a01dc02b018e00241bf801f02120dec3598015007645d428693a524be4a1428f834f007e21ec1bc403b8012031c1bf801f02120e9434e837b050e1acc00a84b1047a00ec260844b26ae46cc1ed8075105a1a0c06f846f03661e7c0ff402b801200ac1bd403f8c12143463b84bd0442485c060848880770d3c1d2837f0d3a08f407e8afb06f21e7c237401f802a00241bd8311031a007c015c21d0705007e30e83cb0882443440187d507e60ddc1bd86b3003e1dcc427859308de0de41f785df114a16cc2fe917d22ea484a00fc6410705002601f8745003e103400a80010056013406380cd00124d1422380490982079c01d8026809b4fd42a884030852079c2608cac807f064401f404981b2394a01fc0c70056002400f8001002a18740139345088e00ec058870509ce12b41b880d90cf6054c76a8c4b095e04f40668105086500ee28680b109cd00ae00f802b07f60fe401d8191018e00fc09b8452807f118c24980150882111c2ae80d91cad00ee296813109d100ae00f802b0a42148c2938131084900ae00f801500561184206828700760cb410e8307015100ee00f84330057005430e802b0e8a4434401880720d2009c1ec86410c1e0d1c063402b802a007c05483cb000200ac41e910d067220043ca86cd080a0a0c06b402b865e1a740668239093e136a00fc055072a09a4029801f007e20f4229838703ae0f64052869b002a0f2c143863b0c3a012407d875b060e200c40088070faa1f7c40992ab0f2a41a49ed802b059a0b9c01d84fe807f005430e91750322031c01f806b012a07c434d847f0c3a413c0378531043a100420281730fb900fe231805b07a1007e1ca8269002a013401f9175003d01ae063833901210136246861d107a114c06a838703ae11241ec83cb0c7e4744063875b01d6200c3ea87df27b64a94608802b00d631cc32b831a803f0e5402980150c3a4d0c063801f1b3241cc28f8353009a0256214831508ea0252026c0c708fe111c13480150c3a01bc20087dd0fb61f8c835878b0f2a40e43e886ff1f6201341ff83fb080a1d1415480e71642441c9ed8283064203e407a866b0ce2114402b824f059a0b3c0e481ef0192027c155404d818e01bc00a83c90c9e190435b861d08ea087409994151f6a0aec1368c17009a03dc372401f87260fdc00f8910812b0874183405380a601569a1825280a70e549a180c705a6014c1e88315070e10a485d821d075e0672029c0150c3a4d0c063847f0c7e14c402983fb08a6118c10e806f209e403c1fb913d04d9014e9a180c70a62009c00a861d06a6111c134832b05a61adc27b805b217628ec04a805500a620f459081e680a7005427b80c70c3a03ec00f80eb050e04ac1f182bd060e014c52f82170dca08da04dc3331956041202dc745003e0f6200ac00b0136005444480a901360054444802303060b1c143832f016e126c34e80cd01a60b24165821d0c824d1416d806f00b609ec16081eb01e5034e04d80151112008c0c1832f0232087416540b781360054444802303060b1c143815101360054444802303060e5416582db04d2111c037853102660b249ac85490ed502a60c880c6814b4d0c063409b8dd6002a03bc10d19d901ce190808480ab1b74013403d8bda00d4139812e806b00f4376831e802306ac0668102801301549e6800b0012119403b84dd09ca15440638001086a4d142738c1b00e600d405888c08013002c21a8055268a142c2888fa70136047c205811d024210f40008023038e465c01381e906aa00242bf80108137) (ReplayFast.packedGroup 6 0xc14c82dd0022004c189828d037e008c043804503f2001c1a982190062009c3ce81f10baa3c6c0928e9e8007000c1a980210ef2031a001c6eb0dda00bc00e8283005a053c00180170046011410c800d0c1a009a00bc30d0c6247d44028227260a017c1c2801880071de42628002801f005c00782dd063a02fc1488019037a012a000c0010235011e00080da808b00040674041800205c2002c001000900fe00086aa807b00040c6403b8002129201cc00108e500de000846e806b00042364033800208f2017c001074900b60008382805700041bf402980020dea013c00106f10096000834e8047000418f401f80020c4200ec0010065006e0008457098e065a009c31d03ba0a3c0254007a24219b400380028023178c0ef40018016009c000834d228e1cd2000c01d0002008c35b8085004e064416e8353018e006c00f8395268a004411f8199132e07e461280290072014402280ff00ee07840578233041647c40ec86ed096500460008013004e007400880611d75007e00d801300020644063802706a6007404282dd00461adc00f816f004a090c03c807f0296051413c80a70bf615642ae40258332067c331815b1d71007e00d80010322031c0138353003a01f40cc865f07861b6200dc191005d004e0008191018e009c00e86b7203e1454161824302b1004600e8001010a1a840138353078204ea000c02706a6000417e919701a225c2000c6ed00020bf405481510dae008c00480630d6e009c04c80110dba02c42fd80128023009c36f83530cf1000600080230dae1bb40048011279a13ba008c0230dda00042648011018e149c01383950656020c87e801b003e0aa40f38429107a36cc7d8401f88ea007c42283af0f560f8c102819d0efa190403782732311007e10d821d057900469a180018046004400086d70322020c06380cd0dda002400e80d9003e19ec222807d013a157428885890361007e011801100021b5c013819106a6020c06380cd0a5a397471486ed0cc6002400e8e531c0611142c1855d0a22396a00ec0b1004d00460088138803713bc27c84f5090e079c17f82108023088c182830314c5000e0688011000601b400880d1003d0046012801d0036000406386a111ee036400080111cc619741e08e56804b45d4234801d0036034400080c700e6021418680d9004a0adc68f8127132e06540f080bd11ee17c2012d17501a201b4195808500ce0c340398001006a141c01b91e90f561df49dc812e803b006c000855e8037034400080c7098e000c012801b00e602140d280d90079006e26380d9004a000c068807300564b241de801523620f0400d84f3098e000c0688073004a4b242538085034a000406381110cc60074070402b81a2131c001806d010a0c7403980250d7200042b185fb005613cc28884a7003b0344001806d0656021418e830d00e6000401a8507006e086c34a801c805749240a640258002044c263800301a20d2c036401f8016000c042800121a9006e0638147003500760688003003a0c34042401d80160074000834a803b153c99e83430076002a001c00b0782000404986a100061aec3bc85ff018e00841a9890f030a01c40af82f10226031405c400385ba000c1e080930d420ef400f8321003a1444031863713fa0c944148409241a0dcc046401d803e0edc001800101261a8451d86b90bfe00741a98025022e13840a4402586a60b7405386b9112a043c12484dd09be011c23383a90b9a1954215854f0e82031a00ec00314761ae42ff82dd014e007c19083bd076e0f0400080930d420b4c4878247030a0d8c09d80250656007405c84ad09ba24e4038808d018e09640d185c90b5a0404015816113b10076049801f06420d8c1958003078228ec35c85ff0d420614012890f05ba029c12380e5003a04ec00082d30a3e057c06381172766225449c8ccb075607fc01581fd011d00ae01b81ab025e01ec14382e309f5007e1de82dd00060f0404986a1005628ec35c80a70bfe09fc4878247030a007c05c815f018e045c9d9810f069a063a00fc185012e009448780e5003a007c51d86b90992005425684dd127201c4233808d04f2019419388f5275a0fb494b91b5039a09dc779402b877a0edc16e80030782000404986a105a60f94288838f03d200ac20783250b9217ec2ff802d04e20d640a280f108ee00dc0d581030a0e020401a807b050e31f485780690f5205ac24e8904805b243c19380bb048e23d40c2815101ca009404b808913b249fc0e6827711c900ae16e8001028609fc040813a80070004049800305ba00b437583c1033600ac0318359094a030a016c2dd00060004350805d0ef2508c1e0827f0175000e00a80010d4211041e086ed00060d4c0168f8b029e00ee3758008805b1bac258402b8d42000e00180930385007e151865f0cba3d2a009c6370155002600f84c50026002400a802b003e06d487e823d005a178c351402b80261f54004801508820dec30e801f232e00ac188818d07964f6c1f9805706ee00ec042803f1476166201fc2d30066425c1bd861d285a174401f831f072211bc34785a90392093c60282710b5a504c12d403f841e0834237863b0bbe0de201dc18d062200541d28321063e03ac063804d1476050492a402b8012004c015845d23663f1483680b2805700541a784470e0a)) (q (ReplayFast.packedGroup 4 0x47e410c876f0ef6009c9f387bb101e08ec9508831185246748db804103d6010a006c0030dd61bb4000802b089e1a3c2c8800d001f03b4017400d8dda1bac17f8003000f1dbc5f9802c8003000c37686eb0002007c003800d005245e400e8005050a026428b84c308aa472c011803b21c202d41bb80e2801b001c37586ed0002007c00186190b221aec0a7802f005a0034063802106a641540118045043230bc13a8027004a19449a990410762263c00785590009003618680070dd61bb4000801f00060c4c1a180052422013c08a80ca800f000c37686eb0012053c186802f005a001c7ee8343020e008c0228135043230bc0134007802a001c22080030dda1bac8ba801d0d1e000401e80090d76156414984c3005a00bc186814f003e0f2c2d080c7039600841a986a30ba207e42d3837707ba438c09f8209231a093c01f8023008a075401340078dda1bac00480150002007c00185a10066001418981bf0b1e45fc023835306de0162000c0030dda1bac003801500120c343bc81130fda48249f2802d0002031c019851f004a01bc1be80e8800f1bb437580070712008a003d03b018e1bb43759423005200bc1979301004a479c07888750f561df49ae802c80071bb4375803700060e3c00440038dda1bac01b8039006a1aec0a7802f005a) (ReplayFast.packedGroup 3 0xb22ea1bb437580010056000c00e8005003e001c8ab94230fda00bc279801500661a741418441089613048a685f71059001e37586ed000a007c0008009000e00cc7d5801a800f1bb4375800d004600ec001801d000e1bac376801d000200ac001802908961a3c2c8800e801b1bb43758005003e0e2400440058dda1bac00e8003000a0034011801101320022008c6ed0dd60074001800d00461a3c000802b0b220174017801505062582006c6ed0dd60004015844f0d62000c34786190b2208bc0e8800d0052053c017802d008a1fe4644869d0506))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28367 : (runProg 6 (evenMask 217) (s28367,get4 s28367 0) p28367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h91 h96 h100 h112 h120 h122 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28367 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R (R Z5220 u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1955,Z5990,Z1955,Z1955⟩,⟨(R u117 Z2739 117),Z7196,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4293,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,Z5371,Z1235,Z1235⟩,⟨Z2177,Z6478,Z2177,Z2177⟩,⟨(R u121 Z2943 121),Z7341,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4962 u91 91) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1507,Z5531,Z1507,Z1507⟩,⟨(R u48 Z2359 48),Z6820,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3341,Z7525,Z3341,Z3341⟩⟩,⟨⟨Z731,Z5086,Z731,Z731⟩,⟨(R Z1735 u36 36),Z5724,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u48 Z2469 48),Z6980,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3543,Z7757,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3792,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5264 u87 87) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2003,Z6130,Z2003,Z2003⟩,⟨(R u53 Z2758 53),Z7224,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4585,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1301,(R Z5404 u120 120),Z1301,Z1301⟩,⟨Z2214,Z6554,Z2214,Z2214⟩,⟨(R u124 Z3098 124),Z7412,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z681 78),Z5000,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5554,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u48 Z2402 48),Z6895,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3386,Z7572,Z3386,Z3386⟩⟩,⟨⟨Z750,Z5113,Z750,Z750⟩,⟨(R Z1788 u36 36),Z5778,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2560,Z7028,Z2560,Z2560⟩,⟨Z3585,Z7840,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3835,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1108,(R (R Z5303 u87 87) u120 120),Z1108,Z1108⟩,⟨(R u48 Z2044 48),Z6302,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u53 Z2810 53),Z7258,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z473 78),Z4909,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1346,(R Z5448 u91 91),Z1346,Z1346⟩,⟨(R u48 Z2243 48),Z6654,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u64 Z3171 64),Z7451,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u78 Z697 78),Z5030,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R Z1578 u32 32),(R Z5583 u120 120),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2418,Z6918,Z2418,Z2418⟩,⟨Z3446,Z7646,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z845 65),Z5151,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 (R u68 Z1862 68) 100),(R Z5813 u120 120),(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨Z2623,Z7112,Z2623,Z2623⟩,Z3635⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3879,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1137,Z5330,Z1137,Z1137⟩,⟨(R u121 Z2125 121),Z6370,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2878,Z7288,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z554 4),(R Z4936 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1450,(R Z5494 u91 91),Z1450,Z1450⟩,⟨Z2325,Z6755,Z2325,Z2325⟩,⟨(R (R Z3259 u123 123) u128 128),Z7483,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z713,(R Z5061 u87 87),Z713,Z713⟩,⟨(R (R u96 Z1655 96) u128 128),Z5685,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2451 u112 112),Z6949,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3495,Z7693,Z3495,Z3495⟩⟩,⟨⟨(R (R Z911 u66 66) u84 84),Z5186,(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R u117 Z1917 117),(R Z5859 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u124 (R u100 Z2700 100) 124),Z7160,(R u124 (R u100 Z2700 100) 124),(R u124 (R u100 Z2700 100) 124)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),(R Z5227 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1973,Z6006,Z1973,Z1973⟩,⟨(R u117 Z2744 117),Z7200,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4381,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1250 57),(R Z5378 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2187 u122 122),Z6494,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2952 57),Z7368,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4968,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u96 Z1527 96),Z5537,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2379,Z6839,Z2379,Z2379⟩,⟨Z3355,Z7533,Z3355,Z3355⟩⟩,⟨⟨Z736,(R Z5092 u91 91),Z736,Z736⟩,⟨Z1744,(R Z5739 u120 120),Z1744,Z1744⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6998,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,⟨Z3563,Z7782,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3801,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5275 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2021,Z6162,Z2021,Z2021⟩,⟨(R u53 Z2762 53),Z7233,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4685,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1311,(R Z5413 u120 120),Z1311,Z1311⟩,⟨Z2219,Z6570,Z2219,Z2219⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7424,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z685 78),(R Z5008 u120 120),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1546 78),Z5561,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u48 Z2406 48),Z6904,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3413,Z7582,Z3413,Z3413⟩⟩,⟨⟨Z754,Z5129,Z754,Z754⟩,⟨(R u100 Z1796 100),(R Z5784 u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2582,Z7044,Z2582,Z2582⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3841,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1118,(R (R Z5309 u87 87) u120 120),Z1118,Z1118⟩,⟨Z2083,Z6322,Z2083,Z2083⟩,⟨(R u53 Z2820 53),Z7263,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z499,(R Z4917 u120 120),Z499,Z499⟩,⟨Z1358,(R Z5453 u91 91),Z1358,Z1358⟩,⟨Z2295,Z6674,Z2295,Z2295⟩,⟨Z3183,Z7457,Z3183,Z3183⟩⟩,⟨⟨(R u78 Z701 78),Z5042,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1595,Z5661,Z1595,Z1595⟩,⟨Z2439,Z6926,Z2439,Z2439⟩,⟨Z3465,Z7658,Z3465,Z3465⟩⟩,⟨⟨Z864,Z5156,Z864,Z864⟩,⟨(R u53 Z1874 53),Z5826,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2660 u123 123),Z7122,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3645⟩⟩,⟨⟨⟨Z289,Z3883,Z289,Z289⟩,⟨Z1151,(R Z5336 u120 120),Z1151,Z1151⟩,⟨Z2136,Z6390,Z2136,Z2136⟩,⟨(R u57 Z2916 57),Z7298,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4942,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1471,(R (R Z5499 u91 91) u120 120),Z1471,Z1471⟩,⟨Z2342,Z6765,Z2342,Z2342⟩,⟨(R u64 (R u48 Z3267 48) 64),Z7495,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩,⟨⟨Z717,(R (R Z5069 u87 87) u120 120),Z717,Z717⟩,⟨(R u1 Z1663 1),Z5697,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6961,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩,⟨Z3503,Z7701,Z3503,Z3503⟩⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R (R Z5193 u87 87) u91 91),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨Z1931,Z5868,Z1931,Z1931⟩,⟨(R u53 Z2724 53),Z7174,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3776,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R Z5234 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1977,Z6054,Z1977,Z1977⟩,⟨(R u117 Z2749 117),Z7207,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4413,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R Z5386 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2195,Z6537,Z2195,Z2195⟩,⟨(R u57 Z2956 57),Z7386,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4974,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1531,Z5543,Z1531,Z1531⟩,⟨(R u78 Z2383 78),Z6853,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3373,Z7543,Z3373,Z3373⟩⟩,⟨⟨Z740,(R Z5100 u91 91),Z740,Z740⟩,⟨(R u100 Z1752 100),(R Z5749 u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7005,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3570,Z7787,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3808,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1087,(R Z5284 u87 87),Z1087,Z1087⟩,⟨Z2027,Z6210,Z2027,Z2027⟩,⟨(R u117 Z2786 117),Z7242,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4715 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,(R Z5421 u91 91),Z1322,Z1322⟩,⟨Z2228,Z6594,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7432,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z689 78),Z5015,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1566,Z5572,Z1566,Z1566⟩,⟨(R u48 Z2410 48),Z6908,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3420,Z7600,Z3420,Z3420⟩⟩,⟨⟨(R u48 Z767 48),Z5136,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨Z1808,(R Z5792 u120 120),Z1808,Z1808⟩,⟨Z2609,Z7076,Z2609,Z2609⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3866,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1124,(R Z5317 u91 91),Z1124,Z1124⟩,⟨(R u57 Z2100 57),Z6334,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2844 117),Z7272,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z515,(R Z4923 u87 87),Z515,Z515⟩,⟨Z1367,(R Z5471 u91 91),Z1367,Z1367⟩,⟨Z2310,Z6716,Z2310,Z2310⟩,⟨(R (R Z3207 u122 122) u128 128),Z7464,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z705,(R Z5047 u120 120),Z705,Z705⟩,⟨(R u96 Z1635 96),Z5670,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2443,Z6935,Z2443,Z2443⟩,⟨Z3471,Z7667,Z3471,Z3471⟩⟩,⟨⟨Z882,Z5166,Z882,Z882⟩,⟨(R u53 Z1891 53),Z5831,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2666,Z7133,Z2666,Z2666⟩,Z3672⟩⟩,⟨⟨⟨Z302,(R Z4105 u120 120),Z302,Z302⟩,⟨Z1182,Z5353,Z1182,Z1182⟩,⟨Z2154,Z6409,Z2154,Z2154⟩,⟨(R u57 Z2921 57),Z7305,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z599,Z4950,Z599,Z599⟩,⟨Z1485,(R Z5508 u91 91),Z1485,Z1485⟩,⟨Z2347,Z6787,Z2347,Z2347⟩,⟨Z3319,Z7503,Z3319,Z3319⟩⟩,⟨⟨Z721,Z5074,Z721,Z721⟩,⟨(R u65 Z1700 65),(R Z5703 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2461 48),Z6967,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3531,Z7733,Z3531,Z3531⟩⟩,⟨⟨Z935,(R Z5202 u87 87),Z935,Z935⟩,⟨Z1942,Z5958,Z1942,Z1942⟩,⟨(R u53 Z2729 53),Z7182,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3786,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u53 Z1027 53),(R Z5256 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1995,Z6078,Z1995,Z1995⟩,⟨(R u53 Z2754 53),Z7217,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4509,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R Z5393 u120 120),Z1288,Z1288⟩,⟨Z2206,Z6546,Z2206,Z2206⟩,⟨(R u57 Z3013 57),Z7405,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z641,Z4991,Z641,Z641⟩,⟨Z1535,Z5549,Z1535,Z1535⟩,⟨(R u78 Z2393 78),Z6872,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3380,Z7562,Z3380,Z3380⟩⟩,⟨⟨Z746,Z5106,Z746,Z746⟩,⟨Z1776,(R Z5764 u120 120),Z1776,Z1776⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7019,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3579,Z7833,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z175,Z3828,Z175,Z175⟩,⟨Z1098,(R Z5291 u87 87),Z1098,Z1098⟩,⟨Z2033,Z6262,Z2033,Z2033⟩,⟨Z2806,Z7251,Z2806,Z2806⟩⟩,⟨⟨(R Z461 u14 14),Z4731,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1337 u122 122),(R Z5429 u91 91),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2239 u123 123),Z6614,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7447,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z693 78),Z5021,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1570,(R Z5577 u120 120),Z1570,Z1570⟩,⟨Z2414,Z6913,Z2414,Z2414⟩,⟨Z3427,Z7621,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),Z5142,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 (R u68 Z1854 68) 100),Z5806,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨Z2618,Z7089,Z2618,Z2618⟩,Z3620⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3875,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1128,(R Z5325 u91 91),Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z6354,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2866,Z7281,Z2866,Z2866⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u91 91),(R Z4928 u87 87),(R (R (R Z544 u67 67) u76 76) u91 91),(R (R (R Z544 u67 67) u76 76) u91 91)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5482 u91 91),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2320,Z6744,Z2320,Z2320⟩,⟨(R u64 Z3221 64),Z7476,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z709,(R Z5053 u120 120),Z709,Z709⟩,⟨(R u96 Z1643 96),Z5678,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2447,Z6941,Z2447,Z2447⟩,⟨Z3486,Z7682,Z3486,Z3486⟩⟩,⟨⟨Z895,Z5178,Z895,Z895⟩,⟨(R u117 Z1907 117),(R Z5853 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2690 u36 36) u60 60),Z7143,(R (R Z2690 u36 36) u60 60),(R (R Z2690 u36 36) u60 60)⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u72 72),Z4169,(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨(R Z1203 u32 32),(R Z5359 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2162,Z6442,Z2162,Z2162⟩,⟨(R u57 Z2928 57),Z7334,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z614,(R Z4955 u91 91),Z614,Z614⟩,⟨Z1498,Z5526,Z1498,Z1498⟩,⟨(R u48 Z2351 48),Z6796,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3327,Z7516,Z3327,Z3327⟩⟩,⟨⟨Z725,Z5079,Z725,Z725⟩,⟨Z1718,Z5715,Z1718,Z1718⟩,⟨(R u48 Z2465 48),Z6976,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3538,Z7739,Z3538,Z3538⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R Z5208 u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1949,Z5974,Z1949,Z1949⟩,⟨(R u53 Z2735 53),Z7190,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R (R Z5221 u87 87) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1962,Z5994,Z1962,Z1962⟩,⟨(R u117 Z2740 117),Z7197,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4297 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),Z5374,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u122 122),Z6482,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2944 121),Z7359,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4964 u91 91),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1509,Z5532,Z1509,Z1509⟩,⟨(R u48 Z2360 48),Z6823,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3351,Z7527,Z3351,Z3351⟩⟩,⟨⟨Z732,Z5087,Z732,Z732⟩,⟨(R Z1736 u36 36),(R Z5728 u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6989,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩,⟨Z3546,Z7759,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3793,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5266 u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2008,Z6138,Z2008,Z2008⟩,⟨(R u53 Z2759 53),Z7228,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4587,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1302,Z5407,Z1302,Z1302⟩,⟨Z2215,Z6557,Z2215,Z2215⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z7414,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z682 78),Z5001,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1541 96),(R Z5555 u120 120),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u48 Z2403 48),Z6898,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3388,Z7574,Z3388,Z3388⟩⟩,⟨⟨Z751,Z5114,Z751,Z751⟩,⟨(R Z1789 u36 36),(R Z5779 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2573,Z7031,Z2573,Z2573⟩,⟨Z3586,Z7843,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3837,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1113,(R Z5305 u87 87),Z1113,Z1113⟩,⟨(R u48 Z2050 48),Z6309,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u53 Z2817 53),Z7259,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z485 78),Z4911,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1347,(R Z5449 u91 91),Z1347,Z1347⟩,⟨(R u124 Z2271 124),Z6658,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u64 Z3172 64),Z7453,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u78 Z698 78),(R Z5032 u120 120),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1582 96),Z5586,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2419,Z6920,Z2419,Z2419⟩,⟨Z3462,Z7649,Z3462,Z3462⟩⟩,⟨⟨(R u65 Z851 65),Z5152,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 (R u68 Z1863 68) 100),Z5816,(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨Z2634,Z7114,Z2634,Z2634⟩,Z3641⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3880,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1146,Z5331,Z1146,Z1146⟩,⟨(R u121 Z2126 121),Z6378,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z2879 64),Z7290,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4937 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1455,(R (R Z5495 u91 91) u120 120),Z1455,Z1455⟩,⟨Z2328,Z6756,Z2328,Z2328⟩,⟨(R (R Z3260 u123 123) u128 128),Z7484,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z714,(R Z5063 u87 87),Z714,Z714⟩,⟨(R (R u96 Z1656 96) u128 128),Z5686,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R Z2452 u112 112),Z6953,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3498,Z7694,Z3498,Z3498⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R Z5188 u120 120),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1919,Z5862,Z1919,Z1919⟩,⟨(R u124 (R u100 Z2706 100) 124),Z7161,(R u124 (R u100 Z2706 100) 124),(R u124 (R u100 Z2706 100) 124)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z5229 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1974,Z6010,Z1974,Z1974⟩,⟨(R u117 Z2745 117),Z7202,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4397,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1251 57),Z5380,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2188 u122 122),Z6502,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2953 57),Z7383,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4969,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1528 96),(R Z5538 u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2380,Z6842,Z2380,Z2380⟩,⟨Z3357,Z7535,Z3357,Z3357⟩⟩,⟨⟨Z737,(R Z5094 u91 91),Z737,Z737⟩,⟨Z1746,(R Z5743 u120 120),Z1746,Z1746⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6999,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,⟨Z3566,Z7783,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3803,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R Z5276 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2023,Z6186,Z2023,Z2023⟩,⟨(R u53 Z2763 53),Z7234,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4693 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1312,(R Z5414 u120 120),Z1312,Z1312⟩,⟨Z2220,Z6577,Z2220,Z2220⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7428,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z686 78),Z5010,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1553,(R Z5562 u120 120),Z1553,Z1553⟩,⟨(R u48 Z2407 48),Z6905,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3415,Z7584,Z3415,Z3415⟩⟩,⟨⟨Z756,Z5130,Z756,Z756⟩,⟨(R u100 Z1797 100),(R Z5785 u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2585,Z7047,Z2585,Z2585⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3854,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1119,(R Z5312 u87 87),Z1119,Z1119⟩,⟨(R u57 Z2086 57),Z6325,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2821 53),Z7266,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z503,Z4919,Z503,Z503⟩,⟨Z1359,(R (R Z5460 u91 91) u120 120),Z1359,Z1359⟩,⟨Z2296,Z6678,Z2296,Z2296⟩,⟨Z3204,Z7458,Z3204,Z3204⟩⟩,⟨⟨(R u78 Z702 78),(R Z5043 u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1605 u87 87) u91 91),Z5662,(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨Z2440,Z6929,Z2440,Z2440⟩,⟨Z3467,Z7661,Z3467,Z3467⟩⟩,⟨⟨Z873,Z5157,Z873,Z873⟩,⟨(R u53 Z1879 53),Z5827,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2661 u123 123),Z7124,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3647⟩⟩,⟨⟨⟨Z290,Z3884,Z290,Z290⟩,⟨Z1153,Z5338,Z1153,Z1153⟩,⟨Z2145,Z6394,Z2145,Z2145⟩,⟨(R u57 Z2917 57),Z7301,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4944,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1472,(R Z5501 u91 91),Z1472,Z1472⟩,⟨Z2344,Z6781,Z2344,Z2344⟩,⟨(R u64 (R u48 Z3272 48) 64),Z7499,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩,⟨⟨Z718,(R Z5071 u87 87),Z718,Z718⟩,⟨(R u1 Z1677 1),(R Z5698 u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u48 Z2458 48),Z6962,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3505,Z7703,Z3505,Z3505⟩⟩,⟨⟨Z917,(R Z5194 u87 87),Z917,Z917⟩,⟨Z1935,(R Z5871 u120 120),Z1935,Z1935⟩,⟨(R u53 Z2725 53),Z7176,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R Z5247 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1982,Z6061,Z1982,Z1982⟩,⟨(R u117 Z2751 117),Z7209,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4415,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),Z5388,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,Z6538,Z2196,Z2196⟩,⟨(R u57 Z3010 57),Z7401,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4975 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1532 78),Z5545,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u78 Z2384 78),Z6859,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3375,Z7553,Z3375,Z3375⟩⟩,⟨⟨Z743,(R Z5101 u91 91),Z743,Z743⟩,⟨Z1755,Z5752,Z1755,Z1755⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7006,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3574,Z7805,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3809,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,(R Z5286 u87 87),Z1088,Z1088⟩,⟨Z2029,Z6221,Z2029,Z2029⟩,⟨(R u117 Z2787 117),Z7244,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z436,(R Z4717 u120 120),Z436,Z436⟩,⟨Z1325,(R Z5423 u91 91),Z1325,Z1325⟩,⟨Z2233,Z6602,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7435,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z5017 u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1567,(R Z5573 u120 120),Z1567,Z1567⟩,⟨(R u48 Z2411 48),Z6910,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3422,Z7601,Z3422,Z3422⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z5137,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u100 (R u68 Z1848 68) 100),Z5794,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R Z2610 u122 122),Z7079,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3868,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1125,(R Z5319 u91 91),Z1125,Z1125⟩,⟨(R u57 Z2102 57),Z6338,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2846 117),Z7278,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z4925 u87 87),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1394,(R Z5472 u91 91),Z1394,Z1394⟩,⟨Z2316,Z6721,Z2316,Z2316⟩,⟨(R Z3208 u128 128),Z7468,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z706,Z5049,Z706,Z706⟩,⟨(R u96 Z1637 96),Z5671,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2444,Z6936,Z2444,Z2444⟩,⟨Z3472,Z7674,Z3472,Z3472⟩⟩,⟨⟨Z885,(R Z5168 u120 120),Z885,Z885⟩,⟨(R u117 Z1900 117),(R Z5833 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2667,Z7134,Z2667,Z2667⟩,Z3674⟩⟩,⟨⟨⟨Z303,(R Z4107 u120 120),Z303,Z303⟩,⟨Z1186,Z5354,Z1186,Z1186⟩,⟨Z2157,Z6418,Z2157,Z2157⟩,⟨(R u57 Z2922 57),Z7307,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z611,Z4951,Z611,Z611⟩,⟨Z1495,Z5521,Z1495,Z1495⟩,⟨Z2348,Z6789,Z2348,Z2348⟩,⟨Z3321,Z7506,Z3321,Z3321⟩⟩,⟨⟨Z722,Z5076,Z722,Z722⟩,⟨(R u65 Z1703 65),(R Z5704 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6968,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,⟨Z3533,Z7735,Z3533,Z3533⟩⟩,⟨⟨Z938,(R (R Z5204 u87 87) u120 120),Z938,Z938⟩,⟨Z1945,Z5962,Z1945,Z1945⟩,⟨(R u53 Z2731 53),Z7185,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3787,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5257 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1998,Z6114,Z1998,Z1998⟩,⟨(R u53 Z2755 53),Z7218,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4511,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1294,Z5395,Z1294,Z1294⟩,⟨Z2207,Z6549,Z2207,Z2207⟩,⟨(R u57 Z3014 57),Z7407,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z651,Z4994,Z651,Z651⟩,⟨(R u78 Z1536 78),Z5550,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u78 Z2394 78),Z6878,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3382,Z7567,Z3382,Z3382⟩⟩,⟨⟨Z747,Z5107,Z747,Z747⟩,⟨Z1777,Z5766,Z1777,Z1777⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7023,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3581,Z7834,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3829,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1099,(R (R Z5299 u87 87) u120 120),Z1099,Z1099⟩,⟨Z2034,Z6270,Z2034,Z2034⟩,⟨(R u53 Z2807 53),Z7254,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z462 u14 14),Z4905,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1338 u122 122),(R Z5430 u91 91),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2240 u123 123),Z6618,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7448,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z694 78),(R Z5025 u120 120),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1571,Z5579,Z1571,Z1571⟩,⟨Z2415,Z6914,Z2415,Z2415⟩,⟨Z3430,Z7633,Z3430,Z3430⟩⟩,⟨⟨Z833,(R Z5144 u120 120),Z833,Z833⟩,⟨(R u100 (R u68 Z1857 68) 100),(R Z5807 u120 120),(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨Z2620,Z7091,Z2620,Z2620⟩,Z3621⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3876,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1132,(R Z5326 u91 91),Z1132,Z1132⟩,⟨(R u121 Z2119 121),Z6358,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z2874 64),Z7283,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R Z4932 u87 87),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5484 u91 91) u120 120),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2321,Z6745,Z2321,Z2321⟩,⟨Z3237,Z7477,Z3237,Z3237⟩⟩,⟨⟨Z710,Z5056,Z710,Z710⟩,⟨(R u96 Z1644 96),Z5679,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2448 u112 112),Z6942,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3488,Z7683,Z3488,Z3488⟩⟩,⟨⟨Z897,(R Z5179 u120 120),Z897,Z897⟩,⟨(R u117 Z1911 117),Z5855,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2691 u36 36) u60 60),Z7146,(R (R Z2691 u36 36) u60 60),(R (R Z2691 u36 36) u60 60)⟩,Z3682⟩⟩,⟨⟨⟨(R (R (R Z330 u67 67) u72 72) u87 87),(R Z4173 u120 120),(R (R (R Z330 u67 67) u72 72) u87 87),(R (R (R Z330 u67 67) u72 72) u87 87)⟩,⟨(R Z1207 u32 32),Z5362,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2166,Z6454,Z2166,Z2166⟩,⟨(R u57 Z2929 57),Z7337,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z615,(R Z4958 u91 91),Z615,Z615⟩,⟨Z1499,Z5527,Z1499,Z1499⟩,⟨Z2353,Z6797,Z2353,Z2353⟩,⟨Z3331,Z7518,Z3331,Z3331⟩⟩,⟨⟨Z728,Z5080,Z728,Z728⟩,⟨Z1720,Z5717,Z1720,Z1720⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6977,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,⟨Z3539,Z7754,Z3539,Z3539⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5210 u87 87) u91 91),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1950,Z5978,Z1950,Z1950⟩,⟨(R u53 Z2736 53),Z7191,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R Z5223 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1971,Z5998,Z1971,Z1971⟩,⟨(R u117 Z2741 117),Z7198,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4305,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),Z5376,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u122 122),Z6486,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7364,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4965 u91 91),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1518,Z5534,Z1518,Z1518⟩,⟨(R u48 Z2362 48),Z6826,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3352,Z7528,Z3352,Z3352⟩⟩,⟨⟨Z733,(R Z5088 u91 91),Z733,Z733⟩,⟨(R u100 Z1741 100),Z5730,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6992,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,⟨Z3547,Z7763,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3795,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5267 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2010,Z6146,Z2010,Z2010⟩,⟨(R u53 Z2760 53),Z7229,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4629,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,(R Z5408 u120 120),Z1305,Z1305⟩,⟨Z2216,Z6561,Z2216,Z2216⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z7417,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z683 78),Z5004,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5557,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u48 Z2404 48),Z6901,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3390,Z7575,Z3390,Z3390⟩⟩,⟨⟨Z752,Z5127,Z752,Z752⟩,⟨(R Z1790 u36 36),Z5781,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2576,Z7038,Z2576,Z2576⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3839,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1114,(R Z5306 u87 87),Z1114,Z1114⟩,⟨(R u100 Z2057 100),Z6310,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u53 Z2818 53),Z7261,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),Z4913,(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨Z1348,(R (R Z5450 u91 91) u120 120),Z1348,Z1348⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6662,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u64 Z3173 64),Z7455,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u78 Z699 78),Z5034,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u96 Z1583 96),Z5657,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2420,Z6922,Z2420,Z2420⟩,⟨Z3463,Z7650,Z3463,Z3463⟩⟩,⟨⟨(R u65 Z854 65),(R Z5153 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z5823,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨Z2635,Z7115,Z2635,Z2635⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z3881,(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨Z1147,Z5332,Z1147,Z1147⟩,⟨(R u121 Z2128 121),Z6382,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2882,Z7295,Z2882,Z2882⟩⟩,⟨⟨(R u4 Z557 4),Z4938,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1469,(R Z5497 u91 91),Z1469,Z1469⟩,⟨Z2334,Z6758,Z2334,Z2334⟩,⟨(R Z3263 u123 123),Z7489,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z715,(R Z5065 u87 87),Z715,Z715⟩,⟨(R (R u96 Z1657 96) u128 128),Z5693,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u48 Z2455 48),Z6956,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3500,Z7695,Z3500,Z3500⟩⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R Z5189 u120 120),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1924,(R Z5864 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2722 53),Z7170,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R (R Z5231 u87 87) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1975,Z6018,Z1975,Z1975⟩,⟨(R u117 Z2747 117),Z7203,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4405 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),Z5381,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6510,Z2189,Z2189⟩,⟨(R u57 Z2954 57),Z7384,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4971,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5540,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u78 Z2381 78),Z6845,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3359,Z7536,Z3359,Z3359⟩⟩,⟨⟨Z738,(R Z5096 u91 91),Z738,Z738⟩,⟨(R u100 Z1749 100),Z5745,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u48 Z2476 48),Z7003,(R u48 Z2476 48),(R u48 Z2476 48)⟩,⟨Z3568,Z7784,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3805,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R (R Z5281 u87 87) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2024,Z6193,Z2024,Z2024⟩,⟨(R u117 Z2784 117),Z7235,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4701,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,Z5417,Z1313,Z1313⟩,⟨Z2222,Z6578,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7430,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z687 78),Z5011,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1564,Z5564,Z1564,Z1564⟩,⟨(R u48 Z2408 48),Z6906,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3417,Z7588,Z3417,Z3417⟩⟩,⟨⟨Z758,Z5132,Z758,Z758⟩,⟨Z1802,Z5788,Z1802,Z1802⟩,⟨(R Z2607 u122 122),Z7050,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3857,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1121,(R Z5313 u91 91),Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z6326,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2822 53),Z7268,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z512,Z4920,Z512,Z512⟩,⟨Z1363,(R Z5462 u91 91),Z1363,Z1363⟩,⟨Z2299,Z6694,Z2299,Z2299⟩,⟨(R (R Z3205 u122 122) u128 128),Z7459,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u78 Z703 78),Z5045,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 Z1633 96),Z5664,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2441,Z6930,Z2441,Z2441⟩,⟨Z3469,Z7663,Z3469,Z3469⟩⟩,⟨⟨Z875,Z5159,Z875,Z875⟩,⟨(R u53 Z1885 53),(R Z5828 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2663 u123 123),Z7125,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3651⟩⟩,⟨⟨⟨Z291,Z3885,Z291,Z291⟩,⟨Z1154,Z5339,Z1154,Z1154⟩,⟨Z2147,Z6402,Z2147,Z2147⟩,⟨(R u57 Z2918 57),Z7302,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4946,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1473,(R (R Z5504 u91 91) u120 120),Z1473,Z1473⟩,⟨Z2345,Z6783,Z2345,Z2345⟩,⟨(R u64 (R u48 Z3278 48) 64),Z7501,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩,⟨⟨Z719,(R Z5072 u87 87),Z719,Z719⟩,⟨Z1680,Z5700,Z1680,Z1680⟩,⟨(R u48 Z2459 48),Z6965,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3527,Z7719,Z3527,Z3527⟩⟩,⟨⟨Z922,(R Z5198 u87 87),Z922,Z922⟩,⟨Z1937,Z5914,Z1937,Z1937⟩,⟨(R u53 Z2726 53),Z7178,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),(R Z5252 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,Z6070,Z1984,Z1984⟩,⟨(R u117 Z2752 117),Z7211,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z387,Z4493,Z387,Z387⟩,⟨(R u121 Z1280 121),Z5391,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z6541,Z2198,Z2198⟩,⟨(R u57 Z3011 57),Z7402,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z637,Z4977,Z637,Z637⟩,⟨Z1533,Z5546,Z1533,Z1533⟩,⟨Z2391,Z6860,Z2391,Z2391⟩,⟨Z3376,Z7554,Z3376,Z3376⟩⟩,⟨⟨Z744,Z5103,Z744,Z744⟩,⟨(R Z1763 u66 66),(R Z5757 u120 120),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7007,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3575,Z7806,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3823,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1090,(R (R Z5288 u87 87) u120 120),Z1090,Z1090⟩,⟨Z2030,Z6226,Z2030,Z2030⟩,⟨(R u117 Z2788 117),Z7245,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z440,(R Z4719 u120 120),Z440,Z440⟩,⟨Z1328,(R Z5425 u91 91),Z1328,Z1328⟩,⟨(R Z2236 u123 123),Z6606,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7438,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z691 78),Z5019,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1568,Z5575,Z1568,Z1568⟩,⟨Z2412,Z6911,Z2412,Z2412⟩,⟨Z3424,Z7619,Z3424,Z3424⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z5138,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u100 (R u68 Z1851 68) 100),Z5795,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R Z2611 u122 122),Z7085,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3611⟩⟩,⟨⟨⟨Z225,Z3873,Z225,Z225⟩,⟨Z1126,(R Z5321 u91 91),Z1126,Z1126⟩,⟨(R u121 Z2112 121),Z6342,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2857 u87 87) u120 120),Z7279,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4926 u87 87),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1397,(R (R Z5477 u91 91) u120 120),Z1397,Z1397⟩,⟨Z2318,Z6725,Z2318,Z2318⟩,⟨(R Z3209 u122 122),Z7474,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z707,Z5050,Z707,Z707⟩,⟨(R u96 Z1638 96),Z5674,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2445,Z6937,Z2445,Z2445⟩,⟨Z3477,Z7675,Z3477,Z3477⟩⟩,⟨⟨Z887,Z5170,Z887,Z887⟩,⟨(R u117 Z1903 117),(R Z5834 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2673,Z7141,Z2673,Z2673⟩,Z3675⟩⟩,⟨⟨⟨Z322,Z4125,Z322,Z322⟩,⟨Z1189,Z5355,Z1189,Z1189⟩,⟨Z2159,Z6422,Z2159,Z2159⟩,⟨(R u57 Z2926 57),Z7308,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z612,(R Z4952 u91 91),Z612,Z612⟩,⟨Z1496,Z5523,Z1496,Z1496⟩,⟨(R u48 Z2349 48),Z6790,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3323,Z7509,Z3323,Z3323⟩⟩,⟨⟨Z723,Z5077,Z723,Z723⟩,⟨Z1706,Z5707,Z1706,Z1706⟩,⟨(R u48 Z2463 48),Z6972,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3534,Z7737,Z3534,Z3534⟩⟩,⟨⟨Z940,(R Z5206 u87 87),Z940,Z940⟩,⟨Z1946,Z5966,Z1946,Z1946⟩,⟨(R u53 Z2732 53),Z7186,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3789,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5260 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2001,Z6126,Z2001,Z2001⟩,⟨(R u53 Z2756 53),Z7221,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4569,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1299,Z5396,Z1299,Z1299⟩,⟨Z2210,Z6550,Z2210,Z2210⟩,⟨(R u57 Z3015 57),Z7408,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4996,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5551,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R Z2395 u112 112),Z6884,(R Z2395 u112 112),(R Z2395 u112 112)⟩,⟨Z3384,Z7568,Z3384,Z3384⟩⟩,⟨⟨Z748,Z5109,Z748,Z748⟩,⟨Z1782,Z5767,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7024,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3582,Z7837,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3830,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1101,(R Z5301 u87 87),Z1101,Z1101⟩,⟨(R u48 Z2038 48),Z6294,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u53 Z2808 53),Z7255,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4906 u91 91),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1339 u122 122),(R Z5445 u91 91),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2241 u123 123),Z6622,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3158,Z7449,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z695 78),Z5027,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1572,Z5580,Z1572,Z1572⟩,⟨Z2416,Z6915,Z2416,Z2416⟩,⟨Z3441,Z7637,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),Z5148,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z5809,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨Z2621,Z7092,Z2621,Z2621⟩,Z3632⟩⟩,⟨⟨⟨(R Z254 u14 14),Z3877,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1134,Z5328,Z1134,Z1134⟩,⟨(R u121 Z2121 121),Z6361,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z2876 64),Z7284,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4933 u87 87) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R Z5486 u91 91),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2322,Z6749,Z2322,Z2322⟩,⟨Z3257,Z7479,Z3257,Z3257⟩⟩,⟨⟨Z711,(R Z5057 u87 87),Z711,Z711⟩,⟨(R u96 Z1649 96),Z5681,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2449 u112 112),Z6943,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3489,Z7685,Z3489,Z3489⟩⟩,⟨⟨Z899,Z5181,Z899,Z899⟩,⟨(R u117 Z1913 117),Z5856,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R Z2692 u36 36) u60 60),Z7148,(R (R Z2692 u36 36) u60 60),(R (R Z2692 u36 36) u60 60)⟩,Z3683⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u72 72) u87 87),Z4181,(R (R (R Z332 u67 67) u72 72) u87 87),(R (R (R Z332 u67 67) u72 72) u87 87)⟩,⟨(R Z1208 u32 32),Z5365,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2173,Z6462,Z2173,Z2173⟩,⟨(R u121 Z2939 121),Z7339,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z618,(R Z4960 u91 91),Z618,Z618⟩,⟨Z1500,(R Z5528 u120 120),Z1500,Z1500⟩,⟨Z2354,Z6800,Z2354,Z2354⟩,⟨Z3337,Z7519,Z3337,Z3337⟩⟩,⟨⟨Z729,Z5083,Z729,Z729⟩,⟨Z1729,(R Z5721 u120 120),Z1729,Z1729⟩,⟨(R u48 Z2467 48),Z6978,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3540,Z7755,Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5216 u87 87) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1951,Z5982,Z1951,Z1951⟩,⟨(R u117 Z2737 117),Z7192,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z5225 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1972,Z6002,Z1972,Z1972⟩,⟨(R u117 Z2742 117),Z7199,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4373,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),Z5377,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2186 u122 122),Z6493,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2951 57),Z7367,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4967,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5536,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2365,Z6827,Z2365,Z2365⟩,⟨Z3353,Z7531,Z3353,Z3353⟩⟩,⟨⟨Z735,(R Z5090 u91 91),Z735,Z735⟩,⟨Z1743,Z5731,Z1743,Z1743⟩,⟨(R u48 Z2472 48),Z6995,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3550,Z7770,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3799,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5273 u87 87) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2012,Z6158,Z2012,Z2012⟩,⟨(R u53 Z2761 53),Z7232,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4673,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1310,Z5410,Z1310,Z1310⟩,⟨Z2217,Z6562,Z2217,Z2217⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z7420,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z684 78),Z5007,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1545 78),Z5560,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 Z2405 48),Z6902,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3412,Z7576,Z3412,Z3412⟩⟩,⟨⟨Z753,Z5128,Z753,Z753⟩,⟨(R u100 Z1793 100),Z5782,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2581,Z7042,Z2581,Z2581⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3840,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1116,(R (R Z5308 u87 87) u120 120),Z1116,Z1116⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),Z6318,(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,⟨(R u53 Z2819 53),Z7262,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z493,Z4915,Z493,Z493⟩,⟨Z1349,(R Z5452 u91 91),Z1349,Z1349⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6666,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨(R u64 Z3174 64),Z7456,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u78 Z700 78),Z5035,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 Z1589 96),(R Z5659 u120 120),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2438,Z6923,Z2438,Z2438⟩,⟨Z3464,Z7656,Z3464,Z3464⟩⟩,⟨⟨Z859,Z5155,Z859,Z859⟩,⟨Z1871,(R Z5824 u120 120),Z1871,Z1871⟩,⟨Z2639,Z7116,Z2639,Z2639⟩,Z3644⟩⟩,⟨⟨⟨Z281,Z3882,Z281,Z281⟩,⟨Z1150,Z5334,Z1150,Z1150⟩,⟨Z2131,Z6386,Z2131,Z2131⟩,⟨(R u57 Z2914 57),Z7297,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4940,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1470,(R Z5498 u91 91),Z1470,Z1470⟩,⟨Z2336,Z6760,Z2336,Z2336⟩,⟨(R u64 Z3266 64),Z7491,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z716,(R Z5067 u87 87),Z716,Z716⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5694 u120 120),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2456 48),Z6959,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3501,Z7699,Z3501,Z3501⟩⟩,⟨⟨(R Z915 u66 66),Z5192,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1929,(R Z5865 u120 120),Z1929,Z1929⟩,⟨(R u53 Z2723 53),Z7173,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3775,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R Z5233 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1976,Z6022,Z1976,Z1976⟩,⟨(R u117 Z2748 117),Z7205,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4407 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),Z5382,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2190,Z6533,Z2190,Z2190⟩,⟨(R u57 Z2955 57),Z7385,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4973,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1530 96),Z5542,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2382,Z6850,Z2382,Z2382⟩,⟨Z3372,Z7540,Z3372,Z3372⟩⟩,⟨⟨Z739,(R (R Z5098 u91 91) u120 120),Z739,Z739⟩,⟨(R u100 Z1750 100),(R Z5748 u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2507,Z7004,Z2507,Z2507⟩,⟨Z3569,Z7785,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3806,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1076,(R Z5283 u87 87),Z1076,Z1076⟩,⟨Z2026,Z6202,Z2026,Z2026⟩,⟨(R u117 Z2785 117),Z7236,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4713 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1317,(R Z5419 u91 91),Z1317,Z1317⟩,⟨Z2224,Z6589,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7431,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z688 78),Z5013,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1565,Z5565,Z1565,Z1565⟩,⟨(R u48 Z2409 48),Z6907,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3418,Z7599,Z3418,Z3418⟩⟩,⟨⟨(R u48 Z765 48),(R Z5134 u120 120),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1805,Z5790,Z1805,Z1805⟩,⟨(R Z2608 u122 122),Z7071,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3861,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1123,(R Z5315 u91 91),Z1123,Z1123⟩,⟨(R u57 Z2095 57),Z6330,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2843 117),Z7269,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z514,(R (R Z4922 u87 87) u91 91),Z514,Z514⟩,⟨Z1364,(R (R Z5469 u91 91) u120 120),Z1364,Z1364⟩,⟨Z2308,Z6702,Z2308,Z2308⟩,⟨(R (R Z3206 u122 122) u128 128),Z7462,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u78 Z704 78),Z5046,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u96 Z1634 96),(R Z5668 u120 120),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2442,Z6934,Z2442,Z2442⟩,⟨Z3470,Z7665,Z3470,Z3470⟩⟩,⟨⟨Z879,Z5163,Z879,Z879⟩,⟨(R u53 Z1888 53),Z5830,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2665 u123 123),Z7131,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3671⟩⟩,⟨⟨⟨Z301,Z3886,Z301,Z301⟩,⟨Z1155,Z5352,Z1155,Z1155⟩,⟨Z2151,Z6403,Z2151,Z2151⟩,⟨(R u57 Z2920 57),Z7304,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4948 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1474,(R (R Z5505 u91 91) u120 120),Z1474,Z1474⟩,⟨Z2346,Z6785,Z2346,Z2346⟩,⟨Z3317,Z7502,Z3317,Z3317⟩⟩,⟨⟨Z720,(R Z5073 u91 91),Z720,Z720⟩,⟨(R u65 Z1694 65),Z5701,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6966,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,⟨Z3530,Z7720,Z3530,Z3530⟩⟩,⟨⟨Z928,(R Z5200 u87 87),Z928,Z928⟩,⟨Z1939,Z5954,Z1939,Z1939⟩,⟨(R u53 Z2728 53),Z7179,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3782,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5254 u87 87) u120 120),Z1023,Z1023⟩,⟨Z1992,Z6077,Z1992,Z1992⟩,⟨Z2753,Z7212,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z389 1),Z4505,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u91 91),Z5392,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2204,Z6545,Z2204,Z2204⟩,⟨(R u57 Z3012 57),Z7403,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z639,Z4978,Z639,Z639⟩,⟨(R u78 Z1534 78),(R Z5547 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u78 Z2392 78),Z6871,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨Z3378,Z7555,Z3378,Z3378⟩⟩,⟨⟨Z745,Z5105,Z745,Z745⟩,⟨Z1765,Z5762,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7016,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3577,Z7812,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z3826,(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨Z1093,(R Z5290 u87 87),Z1093,Z1093⟩,⟨(R u48 Z2032 48),Z6253,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2789 117),Z7248,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z456,Z4729,Z456,Z456⟩,⟨(R Z1336 u122 122),(R (R Z5427 u91 91) u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2238 u123 123),Z6610,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7441,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z692 78),Z5020,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1569,Z5576,Z1569,Z1569⟩,⟨Z2413,Z6912,Z2413,Z2413⟩,⟨Z3425,Z7620,Z3425,Z3425⟩⟩,⟨⟨Z811,Z5140,Z811,Z811⟩,⟨(R u100 (R u68 Z1853 68) 100),(R Z5803 u120 120),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨Z2613,Z7087,Z2613,Z2613⟩,Z3613⟩⟩,⟨⟨⟨Z228,Z3874,Z228,Z228⟩,⟨Z1127,(R (R Z5323 u91 91) u120 120),Z1127,Z1127⟩,⟨(R u121 Z2115 121),Z6350,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2865,Z7280,Z2865,Z2865⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),(R Z4927 u87 87),(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,⟨(R Z1415 u32 32),(R Z5479 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2319,Z6734,Z2319,Z2319⟩,⟨Z3211,Z7475,Z3211,Z3211⟩⟩,⟨⟨Z708,(R Z5052 u120 120),Z708,Z708⟩,⟨(R u96 Z1640 96),(R Z5676 u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2446,Z6940,Z2446,Z2446⟩,⟨Z3483,Z7676,Z3483,Z3483⟩⟩,⟨⟨Z888,Z5171,Z888,Z888⟩,⟨(R u117 Z1905 117),Z5837,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2679,Z7142,Z2679,Z2679⟩,Z3677⟩⟩,⟨⟨⟨(R (R (R Z328 u67 67) u72 72) u87 87),Z4133,(R (R (R Z328 u67 67) u72 72) u87 87),(R (R (R Z328 u67 67) u72 72) u87 87)⟩,⟨Z1195,Z5357,Z1195,Z1195⟩,⟨Z2161,Z6426,Z2161,Z2161⟩,⟨(R u57 Z2927 57),Z7310,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z613,(R Z4954 u91 91),Z613,Z613⟩,⟨Z1497,Z5524,Z1497,Z1497⟩,⟨(R u48 Z2350 48),Z6793,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3325,Z7510,Z3325,Z3325⟩⟩,⟨⟨Z724,Z5078,Z724,Z724⟩,⟨Z1712,(R Z5713 u120 120),Z1712,Z1712⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6973,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,⟨Z3536,Z7738,Z3536,Z3536⟩⟩,⟨⟨Z942,(R Z5207 u87 87),Z942,Z942⟩,⟨Z1948,Z5970,Z1948,Z1948⟩,⟨(R u53 Z2733 53),Z7189,(R u53 Z2733 53),(R u53 Z2733 53)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3791,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1039 53),(R Z5263 u87 87),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2002,Z6129,Z2002,Z2002⟩,⟨(R u53 Z2757 53),Z7223,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z402 1),Z4581,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1300,Z5403,Z1300,Z1300⟩,⟨Z2212,Z6553,Z2212,Z2212⟩,⟨(R Z3024 u60 60),Z7411,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4998 u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1539 96),Z5553,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2401,Z6886,Z2401,Z2401⟩,⟨Z3385,Z7571,Z3385,Z3385⟩⟩,⟨⟨Z749,(R Z5111 u120 120),Z749,Z749⟩,⟨(R Z1787 u36 36),(R Z5775 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7025,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3583,Z7838,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3833,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1105,(R Z5302 u87 87),Z1105,Z1105⟩,⟨(R u48 Z2039 48),Z6298,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u53 Z2809 53),Z7257,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4907,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1340 u122 122),(R Z5446 u91 91),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2242,Z6630,Z2242,Z2242⟩,⟨(R u64 Z3170 64),Z7450,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u78 Z696 78),Z5028,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1573,(R Z5582 u120 120),Z1573,Z1573⟩,⟨Z2417,Z6917,Z2417,Z2417⟩,⟨Z3445,Z7643,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z843 65),Z5149,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 (R u68 Z1860 68) 100),(R Z5812 u120 120),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨Z2622,Z7108,Z2622,Z2622⟩,Z3633⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3878,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1135,Z5329,Z1135,Z1135⟩,⟨(R u121 Z2123 121),Z6362,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z2877 64),Z7287,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4935 u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,(R Z5487 u91 91),Z1447,Z1447⟩,⟨Z2323,Z6754,Z2323,Z2323⟩,⟨(R (R Z3258 u123 123) u128 128),Z7480,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z712,(R (R Z5058 u87 87) u91 91),Z712,Z712⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5683 u120 120),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2450 u112 112),Z6944,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3493,Z7691,Z3493,Z3493⟩⟩,⟨⟨Z908,Z5182,Z908,Z908⟩,⟨(R u117 Z1914 117),(R Z5858 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u124 Z2694 124),Z7149,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u87 87),(R Z4251 u87 87),(R (R Z333 u67 67) u87 87),(R (R Z333 u67 67) u87 87)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R Z5369 u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,⟨Z2175,Z6470,Z2175,Z2175⟩,⟨(R u121 Z2942 121),Z7340,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z619,(R Z4961 u91 91),Z619,Z619⟩,⟨Z1505,Z5530,Z1505,Z1505⟩,⟨Z2356,Z6803,Z2356,Z2356⟩,⟨Z3339,Z7522,Z3339,Z3339⟩⟩,⟨⟨Z730,(R Z5084 u120 120),Z730,Z730⟩,⟨(R Z1734 u36 36),Z5723,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6979,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩,⟨Z3542,Z7756,Z3542,Z3542⟩⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R Z5218 u87 87) u91 91) u120 120),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1952,Z5989,Z1952,Z1952⟩,⟨(R u117 Z2738 117),Z7193,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28367 ok28367)
