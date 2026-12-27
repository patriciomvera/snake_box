import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s33059 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522845) (lf 1044943972181180486) (lf 90117)) (node (lf 1035923583015338118) (lf 1026916379263352860) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118211393151171) (lf 136355548954736) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789404901) (lf 828739303424589836) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476787339) (lf 3244369) (lf 11476787339) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 1135033558256893980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 1022413881966198798) (lf 16040730831) (lf 16040730831)) (node (lf 8523735143) (lf 7969930266636251168782) (lf 8523735143) (lf 8523735143))) (node (node (lf 12080840850) (lf 3383707) (lf 12080840850) (lf 12080840850)) (node (lf 12550824099) (lf 8855364991469339918380) (lf 12550824099) (lf 12550824099)) (node (lf 16577650839) (lf 137999447457824) (lf 16577650839) (lf 16577650839)) (node (lf 8389566565) (lf 7969714100451206758426) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636696870935) (lf 15033491552) (lf 34636696870935) (lf 34636696870935)) (node (lf 33539064504365) (lf 1080983764853276726) (lf 33539064504365) (lf 33539064504365)) (node (lf 1585320401323032608) (lf 1044959920737026108) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 14020088513050138345532) (lf 8560181050895361425440) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1335435) (lf 3227943) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 138546787041308) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 8486529212276024311894) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 6124994650483552600078) (lf 893027) (lf 893027))) (node (node (lf 43433863553039) (lf 3539291) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510351) (lf 1008908577555300382) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448465) (lf 1022408384944848918) (lf 14027448465) (lf 14027448465)) (node (lf 9372026984762097385646) (lf 6789122477532624715798) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5972959257) (lf 123154362794012) (lf 5972959257) (lf 5972959257)) (node (lf 12685058213) (lf 125356003328046) (lf 12685058213) (lf 12685058213)) (node (lf 136904298930391) (lf 1022418281623388198) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 855768597770256410) (lf 8121147479) (lf 8121147479))) (node (node (lf 10625756950164884619280) (lf 963883579015348302) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 138551150198956) (lf 139650460008506) (lf 138551150198956) (lf 138551150198956)) (node (lf 811043) (lf 138002668683344) (lf 811043) (lf 811043)) (node (lf 17114783935) (lf 792724800056721446) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1368199) (lf 3408183) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 16912449564) (lf 12550774955) (lf 12550774955)) (node (lf 1695947) (lf 9150621013826612281444) (lf 1695947) (lf 1695947)) (node (lf 1941675) (lf 7674539167076483022862) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 3457383) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 981902372551442462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1794259) (lf 1022407285701640218) (lf 1794259) (lf 1794259)) (node (lf 8892402629997261095088) (lf 7674674279463350894614) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 32437539397651) (lf 11543085061) (lf 32437539397651) (lf 32437539397651)) (node (lf 11511025036863824265240) (lf 119858847760436) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14698504347) (lf 1022425978875985968) (lf 14698504347) (lf 14698504347)) (node (lf 66527500640313) (lf 7674593220167616217120) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8338730055520019054755) (lf 1035951068658057312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796044462) (lf 138552290541646) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003056068993060733092) (lf 6124994649384040972300) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 138555110064352) (lf 7674692308155511570480) (lf 138555110064352) (lf 138555110064352)))) (node (node (node (lf 1253521) (lf 3178821) (lf 1253521) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 1008926169741606940) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 129756332376260) (lf 1022421578413490188) (lf 129756332376260) (lf 129756332376260)) (node (lf 8389500973) (lf 7010555459613533536270) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027071633) (lf 3375481) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833297) (lf 9297969755648862617644) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 1044959918455324698) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 7969885235038023893014) (lf 2007219) (lf 2007219))) (node (node (lf 33537051025421) (lf 125353386082358) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124557991190806554) (lf 9372080995515052818484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114554575) (lf 124806918537272) (lf 17114554575) (lf 17114554575)) (node (lf 136904835801273) (lf 8560118000500578123808) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1026919682362613922) (lf 245788) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 55530236715075) (lf 139652607492186) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076843046387410583718) (lf 6493974566855176880140) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195149) (lf 882808887232200764) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548871) (lf 3522847) (lf 1044953867785830488) (lf 548871)) (node (lf 3825541159) (lf 1026919677798285340) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 139654620758136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915945) (lf 7969840193544191967244) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 1144046255204073500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714439) (lf 1022421578547707918) (lf 16040714439) (lf 16040714439)) (node (lf 8523735087) (lf 5903651740395191353366) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517438318590189256710) (lf 3506559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638579237) (lf 8855473077860397006892) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769431) (lf 828752498033885220) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 738675007458410522) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551816850933027127310) (lf 15435874309) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 68723570860077) (lf 1035953265466703926) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272225) (lf 1044959920871243838) (lf 15101272225) (lf 15101272225)) (node (lf 1139548161054703804) (lf 972865486616985632) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597603) (lf 3457327) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 1026922976333217820) (lf 15637815465) (lf 15637815465)) (node (lf 14027399367) (lf 9150666042126304673878) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 7010438366023221690382) (lf 909411) (lf 909411))) (node (node (lf 81605370723237347941498886) (lf 3318163) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 14362001438) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948553) (lf 1130506870629826582) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992432) (lf 7674566193072293806102) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416393367) (lf 136348502523932) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930775) (lf 9298194936729743179822) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711884953) (lf 1022424878693253158) (lf 16711884953) (lf 16711884953)) (node (lf 8523800631) (lf 8560181047596826542106) (lf 8523800631) (lf 8523800631))) (node (node (lf 15033704600) (lf 1026938371845161046) (lf 15033704600) (lf 15033704600)) (node (lf 34638576148527) (lf 8265123232001670463546) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859747) (lf 1044959922616074328) (lf 1859747) (lf 1859747)) (node (lf 17114800369) (lf 8560118003799113007142) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 598021) (lf 3211577) (lf 598021) (lf 598021)) (node (lf 11745452171) (lf 1026933971449659420) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 1022399588180606988) (lf 13893198019) (lf 13893198019)) (node (lf 1859787) (lf 6125039686479826386958) (lf 1859787) (lf 1859787))) (node (node (lf 5435957261) (lf 3457387) (lf 5435957261) (lf 5435957261)) (node (lf 26941189365801) (lf 1135026961187029022) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134467) (lf 846761398985261082) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 7010609507207108591638) (lf 958515) (lf 958515))) (node (node (lf 50031738740763) (lf 1008901983103090734) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614280857) (lf 136351522422836) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725718605853) (lf 138000521199664) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712130793) (lf 6789194540624220913696) (lf 16712130793) (lf 16712130793))) (node (node (lf 55528894341157) (lf 1080989263955099748) (lf 55528894341157) (lf 55528894341157)) (node (lf 139650796044462) (lf 125358687682646) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798918) (lf 5903651734897633214476) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326211) (lf 7969930285327948841008) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1646745) (lf 3293509) (lf 1646745) (lf 1646745)) (node (lf 97318390292621) (lf 1144034160575987740) (lf 97318390292621) (lf 97318390292621)) (node (lf 129755929673868) (lf 1022435872064864268) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177901) (lf 6936804512115580141582) (lf 16175177901) (lf 16175177901))) (node (node (lf 1237139) (lf 3473785) (lf 1237139) (lf 1237139)) (node (lf 1080961229026328720) (lf 102266124582956) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384979) (lf 828750299010629664) (lf 14564384979) (lf 14564384979)) (node (lf 2023603) (lf 936831192039817238) (lf 2023603) (lf 2023603))) (node (node (lf 51129505521677) (lf 12482723845) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399648939) (lf 1144016568389681206) (lf 103916399648939) (lf 103916399648939)) (node (lf 139653010899158) (lf 882808887701962812) (lf 139653010899158) (lf 139653010899158)) (node (lf 1007707) (lf 846764697050382368) (lf 1007707) (lf 1007707))) (node (node (lf 56628003282983) (lf 131948911771676) (lf 56628003282983) (lf 56628003282983)) (node (lf 1459221259681832964) (lf 136354475212896) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 66527500755045) (lf 7674566187574735667212) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162383) (lf 972880879779774524) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3277089) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 102258474139676) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 8486484171881704013902) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 882782498953134092) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9887652990688889487364) (lf 3277145) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 11543085086) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 1022435872199081998) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 6936669408524805292054) (lf 16175194319) (lf 16175194319))) (node (node (lf 963853893275631750) (lf 126452897726469) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11363716799950966136882) (lf 11677384750) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12691900407449987498008) (lf 1022424878559035428) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2072821) (lf 7674638252865355120666) (lf 2072821) (lf 2072821))) (node (node (lf 18144022470681) (lf 16107233392) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570810909) (lf 117660227125306) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101272273) (lf 124807723843652) (lf 15101272273) (lf 15101272273)) (node (lf 1720444884832141374) (lf 8560081973902582349860) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 565253) (lf 3244337) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 13825064988) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 9298185953719744233562) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 675618015605342222) (lf 811083) (lf 811083))) (node (node (lf 783705509597364358) (lf 3514795) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015105904783) (lf 15435874334) (lf 105015105904783) (lf 105015105904783)) (node (lf 132506252353737) (lf 1022425977131155478) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194289) (lf 6936714444521079078934) (lf 16175194289) (lf 16175194289))) (node (node (lf 1777817) (lf 1105950) (lf 1777817) (lf 1777817)) (node (lf 93696104730989123407855638) (lf 1144013269854765108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 124805710577702) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114800375) (lf 1044919782925369370) (lf 17114800375) (lf 17114800375))) (node (node (lf 1335331) (lf 1144031962157006934) (lf 1335331) (lf 1335331)) (node (lf 69823216705583) (lf 8855446063959214129210) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 6124958620587021942796) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 16980582625) (lf 7969930279830390702118) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 335897) (lf 3359035) (lf 335897) (lf 335897)) (node (lf 1417261) (lf 1135020364117164060) (lf 1417261) (lf 1417261)) (node (lf 14698504331) (lf 1130491476795719692) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 7010483402019495477262) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 3441009) (lf 9731956877) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 1117018059967332382) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564352197) (lf 1022421579353014298) (lf 14564352197) (lf 14564352197)) (node (lf 811091) (lf 7969840199041750106134) (lf 811091) (lf 811091))) (node (node (lf 119857170497674) (lf 1135002772669693998) (lf 119857170497674) (lf 119857170497674)) (node (lf 136351858360472) (lf 8855364995867386429492) (lf 136351858360472) (lf 136351858360472)) (node (lf 15101288663) (lf 1130506872911527992) (lf 15101288663) (lf 15101288663)) (node (lf 136905775325369) (lf 7674638256163890004000) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88255274414894044227608580) (lf 1117019159478976517) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5033746499) (lf 138552827412566) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 6936669403027247153164) (lf 131407277777095) (lf 131407277777095)) (node (lf 3383707) (lf 846777891189915704) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006739467) (lf 3227975) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511141) (lf 1117015860944044060) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920481182758551622) (lf 1022399588314824718) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2072813) (lf 8560117990604973473806) (lf 2072813) (lf 2072813))) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 117659287601196) (lf 3691421747) (lf 3691421747)) (node (lf 14564384919) (lf 1130506871300915232) (lf 14564384919) (lf 14564384919)) (node (lf 1859795) (lf 6051252716781923729434) (lf 1859795) (lf 1859795))) (node (node (lf 10478164998020239958042) (lf 13825531982) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 105015911211163) (lf 15033172022) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 936852083230507068) (lf 1843297) (lf 1843297)) (node (lf 2056411) (lf 7674701306558673305632) (lf 2056411) (lf 2056411))) (node (node (lf 88859811120682653817520134) (lf 94561624227868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646789) (lf 131956697071716) (lf 1646789) (lf 1646789)) (node (lf 62129454243913) (lf 738667310877016076) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326223) (lf 936853182272372798) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 125351036895260) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 8855473096552094679118) (lf 7047028807) (lf 7047028807)) (node (lf 9150634525732254580904) (lf 972854491500707852) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11610988683) (lf 3391835) (lf 11610988683) (lf 11610988683)) (node (lf 91277957943850287122169870) (lf 442398) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901350691461298454544) (lf 1130488178931875862) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911023) (lf 7969687076654419230742) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797335) (lf 1105948) (lf 2214797335) (lf 2214797335)) (node (lf 12148170917) (lf 113261375242286) (lf 12148170917) (lf 12148170917)) (node (lf 15101272279) (lf 124805576359972) (lf 15101272279) (lf 15101272279)) (node (lf 2007221) (lf 7010609509406131847194) (lf 2007221) (lf 2007221))) (node (node (lf 53328528777233) (lf 16912539772) (lf 53328528777233) (lf 53328528777233)) (node (lf 139100906021037) (lf 126456320278586) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859683) (lf 124807858061382) (lf 1859683) (lf 1859683)) (node (lf 17114783935) (lf 846766896073637924) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 319495) (lf 3391797) (lf 319495) (lf 319495)) (node (lf 3959775267) (lf 15301640220) (lf 3959775267) (lf 3959775267)) (node (lf 1663051) (lf 9371972933313251541088) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 6789095451536813932558) (lf 1958125) (lf 1958125))) (node (node (lf 927837190347636870) (lf 3457381) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131404458745999) (lf 17046683678) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107619411) (lf 137998776369174) (lf 6107619411) (lf 6107619411)) (node (lf 16175145169) (lf 6936768487716607623190) (lf 16175145169) (lf 16175145169))) (node (node (lf 1269787) (lf 126452897726494) (lf 1269787) (lf 1269787)) (node (lf 31339772813337) (lf 9297996781644673400884) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584816600607743361050) (lf 846773493613166640) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783959) (lf 6494001599448057430048) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013838499) (lf 1080983766396960858) (lf 12013838499) (lf 12013838499)) (node (lf 69823216672799) (lf 119860592590926) (lf 69823216672799) (lf 69823216672799)) (node (lf 134705812644005) (lf 7674485122781442850828) (lf 134705812644005) (lf 134705812644005)) (node (lf 139654890193136) (lf 7010591507102250238000) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 1187975) (lf 3506491) (lf 1187975) (lf 1187975)) (node (lf 33538124849165) (lf 1080981565829988380) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906513093) (lf 828739303894351884) (lf 15906513093) (lf 15906513093)) (node (lf 8389533805) (lf 7969714093854136991758) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715085) (lf 3391859) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 95669054717996) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777861) (lf 1022431474957811738) (lf 1777861) (lf 1777861)) (node (lf 2023669) (lf 7674701301061115166742) (lf 2023669) (lf 2023669))) (node (node (lf 981886983751221386) (lf 442373) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550665770) (lf 9371972909123995729972) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114603735) (lf 936849884207251512) (lf 17114603735) (lf 17114603735)) (node (lf 136905641238745) (lf 7010591498306157215776) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99517413531813) (lf 1144046255808168048) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161600707) (lf 126458467762266) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 693631314603229196) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260681) (lf 972878680756518968) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10403029131) (lf 3457359) (lf 10403029131) (lf 10403029131)) (node (lf 130304812916909) (lf 1135032458745249820) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300559) (lf 1022405085873045518) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211047) (lf 7969849201842958352398) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 3473789) (lf 14161240211) (lf 14161240211)) (node (lf 3959840787) (lf 131952938975276) (lf 3959840787) (lf 3959840787)) (node (lf 14430134423) (lf 1022425977802244128) (lf 14430134423) (lf 14430134423)) (node (lf 2007157) (lf 6936696432321592819738) (lf 2007157) (lf 2007157))) (node (node (lf 18144022421519) (lf 14630469639) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150619963546) (lf 16912449590) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287299617) (lf 103360737542204) (lf 53332287299617) (lf 53332287299617)) (node (lf 68727329235005) (lf 882793494069411872) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 783718705347707014) (lf 1144008871808172060) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98530627489893313900199942) (lf 131956831289446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 7010555458514021908492) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277079) (lf 7969930297422576746566) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 972891874896052304) (lf 155653)) (node (lf 1384489) (lf 1035923578652311580) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 138554572243056) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835916005) (lf 7010609501709550452748) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624270987) (lf 3293521) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 1144040757645852700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448463) (lf 1022418280012775438) (lf 14027448463) (lf 14027448463)) (node (lf 7449927759) (lf 936826793993306126) (lf 7449927759) (lf 7449927759))) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 8265105209906579554348) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 1044959918857977888) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566517) (lf 720660608948895770) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636696870927) (lf 15301640197) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064504349) (lf 1026943867054456886) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585320401054597152) (lf 1022424880303865918) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 114852565098911132447113276) (lf 7969930276531855818784) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597579) (lf 3260711) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 139646432886812) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 9150611998930776129622) (lf 7047094345) (lf 7047094345)) (node (lf 1007725) (lf 6493929531958414721038) (lf 1007725) (lf 1007725))) (node (node (lf 43433863667727) (lf 3195229) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155303) (lf 1080966172666970142) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178595529) (lf 1022418280549646358) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974385) (lf 6936696430122569564182) (lf 1974385) (lf 1974385))) (node (node (lf 5973155865) (lf 125351036682247) (lf 5973155865) (lf 5973155865)) (node (lf 16443154597) (lf 138550143057966) (lf 16443154597) (lf 16443154597)) (node (lf 15101272265) (lf 846767996055027750) (lf 15101272265) (lf 15101272265)) (node (lf 8121147447) (lf 8560145018799807512602) (lf 8121147447) (lf 8121147447))) (node (node (lf 10625756950164750401552) (lf 1008919575289135182) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1135011022429913260) (lf 8043708259921224646714) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876195) (lf 1044959922079203408) (lf 1876195) (lf 1876195)) (node (lf 17114833145) (lf 8560081975002093977638) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1630343) (lf 3424567) (lf 1630343) (lf 1630343)) (node (lf 11611234443) (lf 17046683676) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 9372026979807314968678) (lf 1663171) (lf 1663171)) (node (lf 1958115) (lf 693632414114856974) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 3211625) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 1117010363385823262) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728707) (lf 1022408385213284378) (lf 1728707) (lf 1728707)) (node (lf 974965) (lf 7969822184643240591382) (lf 974965) (lf 974965))) (node (node (lf 50029725442067) (lf 11543830572) (lf 50029725442067) (lf 50029725442067)) (node (lf 11511308765289750265880) (lf 123157382692916) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1126020317460381850) (lf 1022431476434206768) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 13872496543863466164312) (lf 7969741125347505913888) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1351717) (lf 1080987064931844192) (lf 1351717) (lf 1351717)) (node (lf 17047216314) (lf 139651802185806) (lf 17047216314) (lf 17047216314)) (node (lf 9003074083391570215076) (lf 6936651388628737638412) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162371) (lf 846773493143404592) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384593) (lf 3195205) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307602444) (lf 1080983764853276700) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114362766885004) (lf 1022424876948422668) (lf 114362766885004) (lf 114362766885004)) (node (lf 16175177957) (lf 7674638246268285353998) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027202705) (lf 3408249) (lf 14027202705) (lf 14027202705)) (node (lf 797232803100295312) (lf 9371756731943835041836) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106488855) (lf 1022407286104293408) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 891795195766030358) (lf 2056439) (lf 2056439))) (node (node (lf 51129237069837) (lf 126452897726518) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559987) (lf 12482723894) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114521807) (lf 1044959920468590648) (lf 17114521807) (lf 17114521807)) (node (lf 9187586568371679461560) (lf 7010609512704666730528) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1026919682631049378) (lf 123151745007644) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1459205866317692932) (lf 125359358771296) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9076870067985174806694) (lf 6789122472035066576908) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244301) (lf 891816086486958140) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3178785) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 1035926877187244060) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 139654889193596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 846753701934104588) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3178841) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 1135043453861691420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893165199) (lf 1022424877082640398) (lf 13893165199) (lf 13893165199)) (node (lf 7449731119) (lf 6125012669280108625942) (lf 7449731119) (lf 7449731119))) (node (node (lf 84023517546404981246148614) (lf 3539327) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538661834789) (lf 9298239971626505338924) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526426882073) (lf 1022418281489170468) (lf 66526426882073) (lf 66526426882073)) (node (lf 2040053) (lf 7010510430214329516058) (lf 2040053) (lf 2040053))) (node (node (lf 10551816850933027094542) (lf 15436144742) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 68723570860061) (lf 1117019159478976566) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843409) (lf 1022425980218163268) (lf 1843409) (lf 1843409)) (node (lf 2089087) (lf 8560262115688654241824) (lf 2089087) (lf 2089087)))) (node (node (node (lf 873787397950750854) (lf 3522863) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 15637881001) (lf 1080966172666970140) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 9372026971011221946454) (lf 14564270279) (lf 14564270279)) (node (lf 1007727) (lf 7305586271203111387150) (lf 1007727) (lf 1007727))) (node (node (lf 81605370723245044590043142) (lf 3375457) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131404458762415) (lf 14630469662) (lf 131404458762415) (lf 131404458762415)) (node (lf 16175079633) (lf 1022421579084578838) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510795824) (lf 7969714098252183502870) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563877015) (lf 138547525812252) (lf 14563877015) (lf 14563877015)) (node (lf 31339772698647) (lf 9372080992216517935150) (lf 31339772698647) (lf 31339772698647)) (node (lf 9150593986187843141784) (lf 1022425978204897318) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7986798679) (lf 936833391063072794) (lf 7986798679) (lf 7986798679))) (node (node (lf 15033704592) (lf 1035945571099918422) (lf 15033704592) (lf 15033704592)) (node (lf 34638576148511) (lf 8412697184591615311930) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 127558583386204) (lf 1876069) (lf 1876069)) (node (lf 17114800353) (lf 7010609516003201613862) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 204817) (lf 3227961) (lf 204817) (lf 204817)) (node (lf 12550758563) (lf 1035941170838618140) (lf 12550758563) (lf 12550758563)) (node (lf 14698537163) (lf 1022401787203895308) (lf 14698537163) (lf 14698537163)) (node (lf 1859755) (lf 6493974567954688507918) (lf 1859755) (lf 1859755))) (node (node (lf 3288604689) (lf 3285391) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688749) (lf 1135030259721961502) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 1022420479841370138) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 7231970436092025864214) (lf 974947) (lf 974947))) (node (node (lf 120409073868947) (lf 1026916381612605486) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716906541208) (lf 138550545711156) (lf 101716906541208) (lf 101716906541208)) (node (lf 68725987057693) (lf 1044959919931719728) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712130777) (lf 6936768493214165762080) (lf 16712130777) (lf 16712130777))) (node (node (lf 88253503491431971867082756) (lf 1117018059967332357) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 126458199326806) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 6125012663782550487052) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3416479) (lf 936845485690978352) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646761) (lf 3342661) (lf 1646761) (lf 1646761)) (node (lf 103915460059301) (lf 1026943867054456860) (lf 103915460059301) (lf 103915460059301)) (node (lf 129756332327052) (lf 124803965747212) (lf 129756332327052) (lf 129756332327052)) (node (lf 16980484325) (lf 7010591488410552565774) (lf 16980484325) (lf 16980484325))) (node (node (lf 1269907) (lf 3539321) (lf 1269907) (lf 1269907)) (node (lf 1080961229026295952) (lf 8855274919476792344620) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441748167) (lf 1022418281220735008) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056419) (lf 972859989058846742) (lf 2056419) (lf 2056419))) (node (node (lf 51131384602653) (lf 12482723847) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916399648923) (lf 13825065014) (lf 103916399648923) (lf 103916399648923)) (node (lf 139653010899150) (lf 1022424880169648188) (lf 139653010899150) (lf 139653010899150)) (node (lf 1007675) (lf 8560136014899087638560) (lf 1007675) (lf 1007675))) (node (node (lf 56628540203047) (lf 136347495153692) (lf 56628540203047) (lf 56628540203047)) (node (lf 1614019) (lf 138553498501216) (lf 1614019) (lf 1614019)) (node (lf 57731273498697) (lf 7969714092754625363980) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211535) (lf 1044938474623041596) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 548883) (lf 548883)) (node (lf 3825606697) (lf 442396) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 9298140911126400680014) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579048063176) (lf 891789698207891468) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9887652997285959254020) (lf 3293529) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 34637904994319) (lf 11677319198) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192783) (lf 124804099964942) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 7010456384819777716246) (lf 16175194287) (lf 16175194287))) (node (node (lf 117657945956486) (lf 131950455947269) (lf 117657945956486) (lf 117657945956486)) (node (lf 11363716799950764785700) (lf 1135002771930923054) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12691900403601495359512) (lf 1022425978070679588) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980549813) (lf 792718202986954778) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022470673) (lf 16643981317) (lf 18144022470673) (lf 18144022470673)) (node (lf 68723570745373) (lf 119859250413626) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709622460577) (lf 1044959921273897028) (lf 123709622460577) (lf 123709622460577)) (node (lf 1720444884832075838) (lf 828752497564123172) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1105927) (lf 3260721) (lf 1105927) (lf 1105927)) (node (lf 3020251171) (lf 14362001436) (lf 3020251171) (lf 3020251171)) (node (lf 14564335817) (lf 8486529217773582450784) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 8559964868217642598414) (lf 811051) (lf 811051))) (node (node (lf 927820697673220230) (lf 3375461) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015105872015) (lf 16107044894) (lf 105015105872015) (lf 105015105872015)) (node (lf 132506252353681) (lf 1022431474689376278) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177961) (lf 6936723451720333836310) (lf 16175177961) (lf 16175177961))) (node (node (lf 12416458905) (lf 119855827861534) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730988573316399126) (lf 102266661453876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696388745191374922) (lf 1044959919260631078) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16712130791) (lf 6936714450018637217824) (lf 16712130791) (lf 16712130791))) (node (node (lf 2617548835) (lf 1008926172358901850) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705567) (lf 9371954898024021098554) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076771388835266596) (lf 6493893502061884063756) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 16980517089) (lf 936839988132839462) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 598041) (lf 3391803) (lf 598041) (lf 598041)) (node (lf 33538393350181) (lf 1008923970718318620) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027415749) (lf 1022407284762116108) (lf 14027415749) (lf 14027415749)) (node (lf 9224444023323630321834) (lf 7231844330904412749838) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715087) (lf 3457393) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 1135032458745249822) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777875) (lf 1130507970409906202) (lf 1777875) (lf 1777875)) (node (lf 811059) (lf 846759199492243478) (lf 811059) (lf 811059))) (node (node (lf 119859250946194) (lf 12080021509) (lf 119859250946194) (lf 119859250946194)) (node (lf 1116994424494424216) (lf 8855401024664405458996) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101288655) (lf 1022421581366280248) (lf 15101288655) (lf 15101288655)) (node (lf 16712114409) (lf 7969786161343779700768) (lf 16712114409) (lf 16712114409))) (node (node (lf 99517413499043) (lf 1117019160485757030) (lf 99517413499043) (lf 99517413499043)) (node (lf 5570617411) (lf 139652339056726) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777063) (lf 7010456379322219577356) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178761) (lf 7674701319752812838968) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1812045835) (lf 3260743) (lf 1812045835) (lf 1812045835)) (node (lf 97318390243469) (lf 1035953265466703900) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758551566) (lf 1130485979371716622) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980484269) (lf 7010609502809062080526) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 119858310889516) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415303) (lf 1022421579755667488) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859763) (lf 6125039693076896153626) (lf 1859763) (lf 1859763))) (node (node (lf 18144022454295) (lf 14362001413) (lf 18144022454295) (lf 18144022454295)) (node (lf 102816351084699) (lf 15301640246) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800657) (lf 1022431477239513148) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056379) (lf 7969849211738563002400) (lf 2056379) (lf 2056379))) (node (node (lf 88859811120685952419553286) (lf 11543085084) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1876165) (lf 136354743648356) (lf 1876165) (lf 1876165)) (node (lf 62129454243881) (lf 7010510422517748121612) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162391) (lf 972881979291402302) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 126450682740764) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 9371981930616901648462) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579047833768) (lf 1044912086343974924) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11611021453) (lf 3440987) (lf 11611021453) (lf 11611021453)) (node (lf 91277957943849737030778894) (lf 117653515976734) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716473473078722576) (lf 1022405086409916438) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114718415) (lf 693636812161368086) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825410071) (lf 113254932381701) (lf 3825410071) (lf 3825410071)) (node (lf 103916265447589) (lf 117659421818926) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384969) (lf 137999715893284) (lf 14564384969) (lf 14564384969)) (node (lf 2023543) (lf 846761398515499034) (lf 2023543) (lf 2023543))) (node (node (lf 10625473221738958618640) (lf 17046683653) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100905971885) (lf 131953878499386) (lf 139100905971885) (lf 139100905971885)) (node (lf 827491) (lf 1044959921408114758) (lf 827491) (lf 827491)) (node (lf 2089199) (lf 855774095328395300) (lf 2089199) (lf 2089199)))) (node (node (node (lf 581639) (lf 3424565) (lf 581639) (lf 581639)) (node (lf 3959775243) (lf 15435874332) (lf 3959775243) (lf 3959775243)) (node (lf 6107553867) (lf 8855473106447699329120) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 6936669404126758780942) (lf 1941731) (lf 1941731))) (node (node (lf 1187857) (lf 3359079) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 1008919572671741982) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107586627) (lf 1044959918186889238) (lf 6107586627) (lf 6107586627)) (node (lf 16175145137) (lf 7010555464011580047382) (lf 16175145137) (lf 16175145137))) (node (node (lf 17044376608787) (lf 131950455947294) (lf 17044376608787) (lf 17044376608787)) (node (lf 66524279136309) (lf 9371783757939645825076) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388194831515674) (lf 1022420481317765168) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16577781975) (lf 6789149504627947126816) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476983971) (lf 1117012563415990362) (lf 11476983971) (lf 11476983971)) (node (lf 69823216607263) (lf 123159127523406) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108474179749) (lf 639588119074684940) (lf 128108474179749) (lf 128108474179749)) (node (lf 139654890193120) (lf 828759094633889840) (lf 139654890193120) (lf 139654890193120)))) (node (node (node (lf 1253511) (lf 3522875) (lf 1253511) (lf 1253511)) (node (lf 90671650296583557193433100) (lf 1117010363385823260) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027366541) (lf 1022418279878557708) (lf 14027366541) (lf 14027366541)) (node (lf 7584194605) (lf 720654011879129102) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 3424627) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849705) (lf 6862999537914772619308) (lf 132503030849705) (lf 132503030849705)) (node (lf 2007257) (lf 1022435873004388378) (lf 2007257) (lf 2007257)) (node (lf 2056437) (lf 7969849206241004863510) (lf 2056437) (lf 2056437))) (node (node (lf 18143888236557) (lf 1105974) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550665754) (lf 8855473082258443518004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114603727) (lf 1022431476971077688) (lf 17114603727) (lf 17114603727)) (node (lf 16712016089) (lf 7674674284960909033504) (lf 16712016089) (lf 16712016089))) (node (node (lf 125906229502117) (lf 1135043454599921784) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161633475) (lf 131956025983066) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 8559982881516640485388) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293449) (lf 7231979464182001549372) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11476770955) (lf 3490127) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 1144039658134208540) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 1130491476929937422) (lf 14027448519) (lf 14027448519)) (node (lf 8523751535) (lf 855762000700489742) (lf 8523751535) (lf 8523751535))) (node (node (lf 1253523) (lf 3506557) (lf 1253523) (lf 1253523)) (node (lf 12550840499) (lf 136350985551916) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 1022431475360464928) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 7010483408616565243930) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121431) (lf 14630838362) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224218816401005428890) (lf 17046683702) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401323098192) (lf 124807186972732) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14020088513050675347548) (lf 7674737335355692335136) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8486285992611741450374) (lf 11677319196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 136354877866086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 7674638245168773726220) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293463) (lf 936857580318883910) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 8560262142076933308496) (lf 286725)) (node (lf 2751782949) (lf 1080959575597105180) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 139654083887216) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608659657) (lf 7305757406889440149516) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11476885643) (lf 3342673) (lf 11476885643) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 1117024657037197340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198023) (lf 846754801915494414) (lf 13893198023) (lf 13893198023)) (node (lf 7449927727) (lf 972855591012335630) (lf 7449927727) (lf 7449927727))) (node (node (lf 47832447049751) (lf 3441023) (lf 47832447049751) (lf 47832447049751)) (node (lf 837768498751226002) (lf 8855401020266358947884) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076770979996205891734) (lf 1022408385884373028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564533) (lf 8560009910810986151962) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636696838159) (lf 15301640199) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570860085) (lf 1080987063388209206) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101272273) (lf 1022431477373730878) (lf 15101272273) (lf 15101272273)) (node (lf 16980549821) (lf 936836689597956128) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 12482723868) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 8855473100950141190230) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 6789077437138304417806) (lf 893003) (lf 893003))) (node (node (lf 81604190059559036492267526) (lf 3244381) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524477583) (lf 1135009369000722462) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595473) (lf 846759199962005526) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129454063665) (lf 7010483406417541988374) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253527) (lf 125353386082332) (lf 1253527) (lf 1253527)) (node (lf 9002857885867424759972) (lf 139649654702126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950553) (lf 1022420480646676518) (lf 16711950553) (lf 16711950553)) (node (lf 8523800679) (lf 882790195534528538) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805772432) (lf 981902375571374166) (lf 10805772432) (lf 10805772432)) (node (lf 138551150149804) (lf 8855364999165921312826) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892579) (lf 124809066020952) (lf 1892579) (lf 1892579)) (node (lf 17114833137) (lf 6936804525309719674918) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 139271) (lf 3522871) (lf 139271) (lf 139271)) (node (lf 11745452195) (lf 963883575726948380) (lf 11745452195) (lf 11745452195)) (node (lf 1794251) (lf 138001326563388) (lf 1794251) (lf 1794251)) (node (lf 1958091) (lf 8559982882616152113166) (lf 1958091) (lf 1958091))) (node (node (lf 2214731789) (lf 3309929) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 1144031961552699422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728659) (lf 1022413882771505178) (lf 1728659) (lf 1728659)) (node (lf 958563) (lf 828744800982728726) (lf 958563) (lf 958563))) (node (node (lf 32437539397643) (lf 11678048302) (lf 32437539397643) (lf 32437539397643)) (node (lf 11511308765289616048152) (lf 125356405981236) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725987057755) (lf 1022435874480783408) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872496543863466164280) (lf 747685505248051232) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 55528894275619) (lf 1144037459110920197) (lf 55528894275619) (lf 55528894275619)) (node (lf 139650796044462) (lf 119861129461846) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 7010438364923710062604) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 855780692398161968) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1646737) (lf 3227973) (lf 1646737) (lf 1646737)) (node (lf 97318390292645) (lf 1117012562409111580) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963874826322060) (lf 1022425976460066828) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16980517101) (lf 7969786151448175050766) (lf 16980517101) (lf 16980517101))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328744) (lf 11543167020) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12618104419557713788950) (lf 1022408385615937568) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023651) (lf 8560181045397803286550) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569883) (lf 131950455947318) (lf 51131384569883) (lf 51131384569883)) (node (lf 105016045559979) (lf 1008908577555300406) (lf 105016045559979) (lf 105016045559979)) (node (lf 1144037465285902542) (lf 855787289937690684) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 1024123) (lf 7674692299359418548256) (lf 1024123) (lf 1024123))) (node (node (lf 1026919682631073957) (lf 125351036698652) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 11953940559313576148996) (lf 126458870415456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 6936696424625011425292) (lf 1908841) (lf 1908841)) (node (lf 3260685) (lf 7969930291925018607676) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286731) (lf 3211553) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 1080962874132037660) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489772093574) (lf 8265123242996786741326) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835899593) (lf 8560136003903971360780) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 80999653353768227677749252) (lf 3211609) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1144050653250650140) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 1022425976594284558) (lf 16040714383) (lf 16040714383)) (node (lf 16175194343) (lf 6493947550754970746902) (lf 16175194343) (lf 16175194343))) (node (node (lf 83573018345606) (lf 113258757996549) (lf 83573018345606) (lf 83573018345606)) (node (lf 33538930286629) (lf 9372080991117006307372) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691900407449987498056) (lf 846766896543399972) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712114357) (lf 747682206713167898) (lf 16712114357) (lf 16712114357))) (node (node (lf 10551816850382935736334) (lf 16107044869) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 33538661785629) (lf 1144052852273938486) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101206689) (lf 1022431477776384068) (lf 15101206689) (lf 15101206689)) (node (lf 1720444884832141422) (lf 1044923081460252704) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 106501) (lf 3178801) (lf 106501) (lf 106501)) (node (lf 8560118009301034123428) (lf 1135009369000722460) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012103) (lf 8855446081551400173658) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 7674521152677973508110) (lf 909387) (lf 909387))) (node (node (lf 113811198713999) (lf 3408225) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403519221903) (lf 15033171998) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101206673) (lf 1130507970141470742) (lf 15101206673) (lf 15101206673)) (node (lf 16175194345) (lf 720658409925640214) (lf 16175194345) (lf 16175194345))) (node (node (lf 1319065) (lf 245765) (lf 1319065) (lf 1319065)) (node (lf 34638307581975) (lf 837768490630168628) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1022431475763118118) (lf 1794139) (lf 1794139)) (node (lf 7986798647) (lf 8560226083593100328986) (lf 7986798647) (lf 7986798647))) (node (node (lf 123156108083344) (lf 1080981567373705302) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705591) (lf 9298140900131284402234) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 5682236762817187397644) (lf 57731139018789) (lf 57731139018789)) (node (lf 17114734817) (lf 846767995585265702) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 335889) (lf 3277113) (lf 335889) (lf 335889)) (node (lf 12550758539) (lf 1080977167783411740) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 1130488178260787212) (lf 13893197963) (lf 13893197963)) (node (lf 2056395) (lf 6789122473134578204686) (lf 2056395) (lf 2056395))) (node (node (lf 5436088337) (lf 3375473) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 1144037459110920222) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 1130506870898262042) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 7305757412386998288406) (lf 974931) (lf 974931))) (node (node (lf 120409073868939) (lf 1080959577141149742) (lf 120409073868939) (lf 120409073868939)) (node (lf 136351858458792) (lf 139650057355316) (lf 136351858458792) (lf 136351858458792)) (node (lf 1567320846489067610) (lf 846777891659677752) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16712130745) (lf 7010555469509138186272) (lf 16712130745) (lf 16712130745))) (node (node (lf 88255274378863047984037892) (lf 1117018060974129252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 131955757547606) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 6493947545257412608012) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3514795) (lf 972874282710007856) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652559494) (lf 3162439) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 95119232770189) (lf 1035951066443415580) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 137998105280524) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 7305739393590442262542) (lf 1941733) (lf 1941733))) (node (node (lf 1466515) (lf 3187075) (lf 1466515) (lf 1466515)) (node (lf 1080961228892078224) (lf 9297996777246626889772) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14564384967) (lf 846764697520144416) (lf 14564384967) (lf 14564384967)) (node (lf 2056403) (lf 8560262110191096102934) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569869) (lf 927843783054671877) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399583387) (lf 14362001462) (lf 103916399583387) (lf 103916399583387)) (node (lf 139653010866382) (lf 891816086956720188) (lf 139653010866382) (lf 139653010866382)) (node (lf 2072827) (lf 7231979448788838760480) (lf 2072827) (lf 2072827))) (node (node (lf 88858040197222780681601030) (lf 139646432690204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369543875) (lf 139653010145376) (lf 15369543875) (lf 15369543875)) (node (lf 57731273498665) (lf 720652912367501324) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244303) (lf 882809986743828542) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548899) (lf 3195173) (lf 548899) (lf 548899)) (node (lf 7046832169) (lf 117653515976732) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 9371927887421373104206) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579048063144) (lf 7969930265536739541004) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9887652997286160605188) (lf 3342681) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 34637770711055) (lf 1080959575597105182) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396644407632502259728) (lf 1044959917650018318) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114718439) (lf 7305604289999667413014) (lf 17114718439) (lf 17114718439))) (node (node (lf 117657878806662) (lf 229381) (lf 117657878806662) (lf 117657878806662)) (node (lf 12416622771) (lf 102266258800686) (lf 12416622771) (lf 12416622771)) (node (lf 103972048137830297584074776) (lf 1022431475628900388) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007269) (lf 7010591495007622332442) (lf 2007269) (lf 2007269))) (node (node (lf 53328528793629) (lf 16644104312) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399665325) (lf 123157785346106) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101272225) (lf 1022431477910601798) (lf 15101272225) (lf 15101272225)) (node (lf 14093884496544902529086) (lf 8560118002699601379364) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 122887) (lf 3309873) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 14630469660) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 8855464099248444571744) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 5903651735997144842254) (lf 614443) (lf 614443))) (node (node (lf 7600842263877932630150) (lf 3391845) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458746023) (lf 16643981342) (lf 131404458746023) (lf 131404458746023)) (node (lf 8855446076609906933904) (lf 1022435872735952918) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175177937) (lf 7305658333195195957270) (lf 16175177937) (lf 16175177937))) (node (node (lf 14563942553) (lf 123154362794014) (lf 14563942553) (lf 14563942553)) (node (lf 1515577) (lf 8264979113515059462196) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374874) (lf 828759095103651888) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16712130775) (lf 7010501426313609642016) (lf 16712130775) (lf 16712130775))) (node (node (lf 11208532131) (lf 1026940570868416602) (lf 11208532131) (lf 11208532131)) (node (lf 34638307647519) (lf 9372026955618059157562) (lf 34638307647519) (lf 34638307647519)) (node (lf 130307766132901) (lf 6936615359831718608908) (lf 130307766132901) (lf 130307766132901)) (node (lf 16712081633) (lf 8560262118987189125158) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 598057) (lf 3440955) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 1026938369496236060) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027415693) (lf 1022408384273760268) (lf 14027415693) (lf 14027415693)) (node (lf 1941613) (lf 7305631307199385174030) (lf 1941613) (lf 1941613))) (node (node (lf 11879456911) (lf 3482023) (lf 11879456911) (lf 11879456911)) (node (lf 97318524526761) (lf 1117019159478976542) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728709) (lf 1022424877887946778) (lf 1728709) (lf 1728709)) (node (lf 679987) (lf 8560136009401529499670) (lf 679987) (lf 679987))) (node (node (lf 119859250946186) (lf 1144013269854748677) (lf 119859250946186) (lf 119859250946186)) (node (lf 1531963) (lf 8855419039062914973748) (lf 1531963) (lf 1531963)) (node (lf 17114603739) (lf 1022424879901212728) (lf 17114603739) (lf 17114603739)) (node (lf 16712114393) (lf 792721501521838112) (lf 16712114393) (lf 16712114393))) (node (node (lf 125905692565667) (lf 1135033558995271782) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 123159932829786) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 7674539165976971395084) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211529) (lf 855785090444673080) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1812062219) (lf 3342663) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577765) (lf 1080989262411497500) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920480632667160590) (lf 1022401787338113038) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1941677) (lf 846754801445732366) (lf 1941677) (lf 1941677))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 123156845821996) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 1130507970812559392) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 6493974574551758274586) (lf 1728691) (lf 1728691))) (node (node (lf 18144022454287) (lf 14362402902) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227824150620029098) (lf 16107044918) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555800609) (lf 972880880249536572) (lf 53332555800609) (lf 53332555800609)) (node (lf 2072701) (lf 855771896305139744) (lf 2072701) (lf 2072701))) (node (node (lf 96218610196643) (lf 1035922479140667420) (lf 96218610196643) (lf 96218610196643)) (node (lf 1630279) (lf 138553766936676) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 747674510131773452) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211543) (lf 8560262132181328658494) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 131948911968284) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 9372026966613175435342) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052578913616040) (lf 5682272792713718054926) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 94567664820362) (lf 3473755) (lf 94567664820362) (lf 94567664820362)) (node (lf 97318524510375) (lf 123151745204254) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101206735) (lf 1130491477466808342) (lf 15101206735) (lf 15101206735)) (node (lf 17114718383) (lf 6125039690877872898070) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 113258757996572) (lf 5972893719) (lf 5972893719)) (node (lf 12685090997) (lf 119858445107246) (lf 12685090997) (lf 12685090997)) (node (lf 16711885015) (lf 1044959919126413348) (lf 16711885015) (lf 16711885015)) (node (lf 8523817079) (lf 7674701303260138422298) (lf 8523817079) (lf 8523817079))) (node (node (lf 87046200935750735069642768) (lf 17046683655) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 103916332548268) (lf 136351925076026) (lf 103916332548268) (lf 103916332548268)) (node (lf 843875) (lf 1022435876628267088) (lf 843875) (lf 843875)) (node (lf 17114718399) (lf 6789194543922755797030) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1171591) (lf 3473717) (lf 1171591) (lf 1171591)) (node (lf 11745468587) (lf 16107044892) (lf 11745468587) (lf 11745468587)) (node (lf 6107521091) (lf 9298194964217533874272) (lf 6107521091) (lf 6107521091)) (node (lf 2056429) (lf 7010456380421731205134) (lf 2056429) (lf 2056429))) (node (node (lf 1140973581) (lf 3408231) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 1026933971449659422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586579) (lf 1022405086678351898) (lf 6107586579) (lf 6107586579)) (node (lf 132506789224625) (lf 6936804516513626652694) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 32437673631771) (lf 136348502523934) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524279136297) (lf 113261777895476) (lf 66524279136297) (lf 66524279136297)) (node (lf 14698569931) (lf 1022421580829409328) (lf 14698569931) (lf 14698569931)) (node (lf 1144050661371723990) (lf 6936723457217891975200) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12013854883) (lf 1135026961925505114) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866543) (lf 131955220676686) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229124) (lf 5682272791614206427148) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 139654890127584) (lf 8560118009296671146032) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 1384583) (lf 3350935) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 1135024762163740700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906513037) (lf 846753702403866636) (lf 15906513037) (lf 15906513037)) (node (lf 8389501029) (lf 8560009904213916385294) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 3539315) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849681) (lf 98967589650476) (lf 132503030849681) (lf 132503030849681)) (node (lf 2007237) (lf 124804905271322) (lf 2007237) (lf 2007237)) (node (lf 2007267) (lf 855766398747000854) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477275) (lf 113258757996598) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550600218) (lf 9371981916323250487348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14698602703) (lf 1022435875017654328) (lf 14698602703) (lf 14698602703)) (node (lf 16712016057) (lf 7969822190140798730272) (lf 16712016057) (lf 16712016057))) (node (node (lf 810742502202319010) (lf 3624124444) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8338874188302428700867) (lf 136354072559706) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 6051252709085342334988) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326217) (lf 855787289467928636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13624254603) (lf 3178833) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 1080990361923141660) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967751) (lf 1022407284896333838) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 8560145012202737745934) (lf 7584211023) (lf 7584211023))) (node (node (lf 1482899) (lf 3539325) (lf 1482899) (lf 1482899)) (node (lf 12148170915) (lf 138550008840236) (lf 12148170915) (lf 12148170915)) (node (lf 16577650887) (lf 1022435873407041568) (lf 16577650887) (lf 16577650887)) (node (lf 8121131109) (lf 7305631313796454940698) (lf 8121131109) (lf 8121131109))) (node (node (lf 34636831121423) (lf 15033171973) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227823600260169882) (lf 1080977167783411766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944727638820388896) (lf 138001326506044) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 14020088513050675347516) (lf 7969885240535582031904) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1035920284480454790) (lf 927837185984806940) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821732469624815622) (lf 138553901154406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 792710506405560332) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326231) (lf 8560226107782356140102) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 548869) (lf 3490079) (lf 1044949469739319376) (lf 548869)) (node (lf 3288670247) (lf 12080021532) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 138555109113976) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 7674692288364302270476) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3424599) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488486540) (lf 1135039055815114780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893197967) (lf 1022420479036063758) (lf 13893197967) (lf 13893197967)) (node (lf 8523735119) (lf 1044913185855602702) (lf 8523735119) (lf 8523735119))) (node (node (lf 84022336846697872777953286) (lf 3473791) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 8855419034664868462636) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1022413883442593828) (lf 1777753) (lf 1777753)) (node (lf 16980582645) (lf 6936714446720102334490) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551816850933027127318) (lf 15301927012) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 33539064438813) (lf 1144037459110920246) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843417) (lf 124807321190462) (lf 1843417) (lf 1843417)) (node (lf 16980484285) (lf 8560226086891635212320) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1597587) (lf 3457325) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 1008908577555300380) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 9150621006130030886998) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 6936651389728249266190) (lf 892971) (lf 892971))) (node (node (lf 81605370651179753903570950) (lf 3277149) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131403519221927) (lf 13825064990) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206729) (lf 1022420479572934678) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488510992464) (lf 7305631311597431685142) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805780631) (lf 126452897726492) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930791) (lf 8486430111093989425198) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711885001) (lf 1022421580158320678) (lf 16711885001) (lf 16711885001)) (node (lf 8523800663) (lf 891797394789285914) (lf 8523800663) (lf 8523800663))) (node (node (lf 123156108083344) (lf 1008923973335646294) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564735) (lf 8855401027962940342330) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 138003205554264) (lf 1859779) (lf 1859779)) (node (lf 17114833121) (lf 7010591501604692099110) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 598023) (lf 3178809) (lf 598023) (lf 598023)) (node (lf 12550791339) (lf 1008919572671741980) (lf 12550791339) (lf 12550791339)) (node (lf 1663115) (lf 1022395190134030348) (lf 1663115) (lf 1663115)) (node (lf 1958059) (lf 6051252710184853962766) (lf 1958059) (lf 1958059))) (node (node (lf 3288473613) (lf 3391851) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1008926169741606942) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1022418280818081818) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 8560117995003019984918) (lf 958547) (lf 958547))) (node (node (lf 50031738724379) (lf 981880385338818606) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614280873) (lf 131953475846196) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332555816989) (lf 124806381666352) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872496543863466033208) (lf 8560036935707285307424) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 55528357437477) (lf 1035953267681312868) (lf 55528357437477) (lf 55528357437477)) (node (lf 17047216302) (lf 123159664394326) (lf 17047216302) (lf 17047216302)) (node (lf 57731273252903) (lf 675616916093714444) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293443) (lf 7969885249331675054128) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1384601) (lf 3260741) (lf 1384601) (lf 1384601)) (node (lf 103915728511147) (lf 1135026961187029020) (lf 103915728511147) (lf 103915728511147)) (node (lf 129756332376204) (lf 1022431474018287628) (lf 129756332376204) (lf 129756332376204)) (node (lf 1974509) (lf 792711605917188110) (lf 1974509) (lf 1974509))) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 1008900880973873196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12618104419007622332438) (lf 1022413883174158368) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023635) (lf 7969930271034297679894) (lf 2023635) (lf 2023635))) (node (node (lf 33537319477261) (lf 138547525812278) (lf 33537319477261) (lf 33537319477261)) (node (lf 105016045559963) (lf 1135009369000722486) (lf 105016045559963) (lf 105016045559963)) (node (lf 123159933796558) (lf 1022421581634715708) (lf 123159933796558) (lf 123159933796558)) (node (lf 1040507) (lf 7969840204539308245024) (lf 1040507) (lf 1040507))) (node (node (lf 1368103) (lf 126450682544156) (lf 1368103) (lf 1368103)) (node (lf 1459221259480481796) (lf 131956428636256) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129454243941) (lf 7010483400919983849484) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293453) (lf 936852082760745020) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548875) (lf 3244321) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 1144013269854748700) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 8412697195586731589710) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 855760901188861964) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9887580933094851559428) (lf 3227993) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 34637904994343) (lf 1144052852273938460) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781587041621250719886) (lf 1022431474152505358) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114734831) (lf 6789095455934860443670) (lf 17114734831) (lf 17114734831))) (node (node (lf 963853893275631750) (lf 125353386082309) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93091568025198314593337380) (lf 98967723868206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691792317210438467608) (lf 1022420480512458788) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980549861) (lf 7010555466210603302938) (lf 16980549861) (lf 16980549861))) (node (node (lf 1318945) (lf 16107044871) (lf 1318945) (lf 1318945)) (node (lf 68723570810925) (lf 113262180548666) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843361) (lf 1022435875822960708) (lf 1843361) (lf 1843361)) (node (lf 14093884496544902529086) (lf 6789194542823244169252) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 303109) (lf 3211569) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 1144016568389681180) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 9371954915616207143002) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 7969669057857863204878) (lf 909355) (lf 909355))) (node (node (lf 113811198697611) (lf 3490145) (lf 113811198697611) (lf 113811198697611)) (node (lf 96218744414351) (lf 15301640222) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948497) (lf 1022424877619511318) (lf 16174948497) (lf 16174948497)) (node (lf 16175194321) (lf 8560009908611962896406) (lf 16175194321) (lf 16175194321))) (node (node (lf 1515673) (lf 245767) (lf 1515673) (lf 1515673)) (node (lf 93696104730989123407855654) (lf 12080037940) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398212635) (lf 1022435873809694758) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986667575) (lf 972862188082102298) (lf 7986667575) (lf 7986667575))) (node (node (lf 123156108083344) (lf 1135024762902249558) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638576082975) (lf 8412724206189379584058) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280644) (lf 5903597691702104670220) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 16980582641) (lf 855775194840023078) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 598033) (lf 3309881) (lf 598033) (lf 598033)) (node (lf 6862972516324592599178) (lf 1117005965339246620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504387) (lf 1022405085738827788) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 6936696425724523053070) (lf 2056363) (lf 2056363))) (node (node (lf 5436219409) (lf 3408241) (lf 5436219409) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 1035953265466703902) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569875) (lf 855768598240018458) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 7674692293861860409366) (lf 974899) (lf 974899))) (node (node (lf 102264984453258) (lf 1116988374160179246) (lf 102264984453258) (lf 102264984453258)) (node (lf 136351858458776) (lf 8043708256622689763380) (lf 136351858458776) (lf 136351858458776)) (node (lf 1567305453124927516) (lf 1022420481854636088) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 136905775456473) (lf 7305703374689027883040) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88255274414891845003001860) (lf 1135032459483644004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5570601027) (lf 136353804124246) (lf 5570601027) (lf 5570601027)) (node (lf 135805726957799) (lf 6789095450437302304780) (lf 135805726957799) (lf 135805726957799)) (node (lf 3547567) (lf 7010609525898806263864) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3211591) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 1080987063388209180) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523106831) (lf 1044959917515800588) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676909) (lf 828740402936217614) (lf 15906676909) (lf 15906676909))) (node (node (lf 1728659) (lf 3219847) (lf 1728659) (lf 1728659)) (node (lf 1466419) (lf 113261241024556) (lf 1466419) (lf 1466419)) (node (lf 16577667287) (lf 1022420480244023328) (lf 16577667287) (lf 16577667287)) (node (lf 2056371) (lf 1044917583902113814) (lf 2056371) (lf 2056371))) (node (node (lf 10478020867438799962124) (lf 13825064965) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 105015911276699) (lf 14630469686) (lf 105015911276699) (lf 105015911276699)) (node (lf 139652608213198) (lf 1022425979681292348) (lf 139652608213198) (lf 139652608213198)) (node (lf 2089211) (lf 7305766425083811184672) (lf 2089211) (lf 2089211))) (node (node (lf 88859811084653856798556166) (lf 783720896249823260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369543875) (lf 126459138850916) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642343) (lf 8560009903114404757516) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293455) (lf 7969930293024530235454) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 123151745204252) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 8855464089352839921742) (lf 5973286983) (lf 5973286983)) (node (lf 8855486620552901755048) (lf 936825694481678348) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731940491) (lf 3359067) (lf 9731940491) (lf 9731940491)) (node (lf 91277957943850287122169894) (lf 12080021534) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716465226540187664) (lf 1022401787874983958) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16040911055) (lf 7674539171474529533974) (lf 16040911055) (lf 16040911055))) (node (node (lf 1253401) (lf 229383) (lf 1253401) (lf 1253401)) (node (lf 12685058227) (lf 8855274920576303972398) (lf 12685058227) (lf 12685058227)) (node (lf 12691900407449987383320) (lf 1022435873675477028) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16443547829) (lf 828747000005984282) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528777241) (lf 16912449541) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021045) (lf 125356808634426) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101206689) (lf 1022435875957178438) (lf 15101206689) (lf 15101206689)) (node (lf 2089207) (lf 7010609514903689986084) (lf 2089207) (lf 2089207)))) (node (node (node (lf 188423) (lf 3375413) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 15033171996) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 9298185957018279116896) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 6493947546356924235790) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 927837190414786694) (lf 3424613) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 131403384938639) (lf 16912449566) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 124804636835862) (lf 1728595) (lf 1728595)) (node (lf 16175177905) (lf 6789194535126662774806) (lf 16175177905) (lf 16175177905))) (node (node (lf 14564139161) (lf 125353386082334) (lf 14564139161) (lf 14564139161)) (node (lf 31339772813353) (lf 8855274923874838855732) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696388745191309338) (lf 1022418282294476848) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 17114783975) (lf 738678305993293856) (lf 17114783975) (lf 17114783975))) (node (node (lf 11476967587) (lf 1035947770123173978) (lf 11476967587) (lf 11476967587)) (node (lf 69823216672815) (lf 9372080998813587701818) (lf 69823216672815) (lf 69823216672815)) (node (lf 134705812644037) (lf 7010402336126691033100) (lf 134705812644037) (lf 134705812644037)) (node (lf 1144052860462170336) (lf 1044926379995136038) (lf 1144052860462170336) (lf 1144052860462170336)))) (node (node (node (lf 79791760605869320014184452) (lf 3473723) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 1035945568885194780) (lf 33538393350157) (lf 33538393350157)) (node (lf 13624713357) (lf 1022413881831981068) (lf 13624713357) (lf 13624713357)) (node (lf 7584194661) (lf 7674566188674247294990) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940559) (lf 3359091) (lf 14026940559) (lf 14026940559)) (node (lf 97318524526737) (lf 1144046255204073502) (lf 97318524526737) (lf 97318524526737)) (node (lf 16443449541) (lf 1022425977399590938) (lf 16443449541) (lf 16443449541)) (node (lf 111830139851395718072385586) (lf 7231979443291280621590) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983751221386) (lf 102263641554998) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638710399003) (lf 9371954894725486215220) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101255887) (lf 1022425979412856888) (lf 15101255887) (lf 15101255887)) (node (lf 16712114361) (lf 6936804522011184791584) (lf 16712114361) (lf 16712114361))) (node (node (lf 125906229436579) (lf 1135039056553410672) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 125358956118106) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 7969687071156861091852) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227913) (lf 8560145035292481929272) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597722763) (lf 3440975) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 1117018059967332380) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 1130488178395004942) (lf 14027448523) (lf 14027448523)) (node (lf 1957999) (lf 7674701296663068655630) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 3441021) (lf 12013756563) (lf 12013756563)) (node (lf 3959840803) (lf 125355869110316) (lf 3959840803) (lf 3959840803)) (node (lf 14430134471) (lf 1022424878290599968) (lf 14430134471) (lf 14430134471)) (node (lf 9224480056518695862450) (lf 6789122479731647971354) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 34636831121435) (lf 14630469637) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224227824150620029082) (lf 16643981366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555735073) (lf 1022435875286089788) (lf 53332555735073) (lf 53332555735073)) (node (lf 68727329366109) (lf 8560145022098342395936) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 127005338443943) (lf 1135001672419213340) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687948871) (lf 139653278580836) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642341) (lf 6936768482219049484300) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227927) (lf 1044939574134669374) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 136347495350300) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 8412724221582542372950) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 5903633721598635327502) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 3490139) (lf 1171471) (lf 1171471)) (node (lf 105015240155307) (lf 12482723870) (lf 105015240155307) (lf 105015240155307)) (node (lf 16174948559) (lf 1022407285433204758) (lf 16174948559) (lf 16174948559)) (node (lf 16040714415) (lf 6493974572352735019030) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825475609) (lf 117656804573212) (lf 3825475609) (lf 3825475609)) (node (lf 12416622757) (lf 123156980039726) (lf 12416622757) (lf 12416622757)) (node (lf 14564384921) (lf 1022413883576811558) (lf 14564384921) (lf 14564384921)) (node (lf 8121147495) (lf 7969849208440028119066) (lf 8121147495) (lf 8121147495))) (node (node (lf 10625756950164884652056) (lf 17046757502) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 138551150198964) (lf 138550948364346) (lf 138551150198964) (lf 138551150198964)) (node (lf 811075) (lf 124808529150032) (lf 811075) (lf 811075)) (node (lf 2089151) (lf 6936768496512700645414) (lf 2089151) (lf 2089151)))) (node (node (node (lf 1237127) (lf 3522869) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 16643981340) (lf 11611234467) (lf 11611234467)) (node (lf 6107521035) (lf 9298240000213807661152) (lf 6107521035) (lf 6107521035)) (node (lf 1941707) (lf 7305604285601620901902) (lf 1941707) (lf 1941707))) (node (node (lf 2214731791) (lf 3424615) (lf 2214731791) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 1117005965339246622) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761491) (lf 1130491477735243802) (lf 1761491) (lf 1761491)) (node (lf 16174948529) (lf 7010591492808599076886) (lf 16174948529) (lf 16174948529))) (node (node (lf 50029859676187) (lf 138547525812254) (lf 50029859676187) (lf 50029859676187)) (node (lf 66524279136281) (lf 117659824472116) (lf 66524279136281) (lf 66524279136281)) (node (lf 14698569883) (lf 1022424879364341808) (lf 14698569883) (lf 14698569883)) (node (lf 2039929) (lf 7010510433512864399392) (lf 2039929) (lf 2039929))) (node (node (lf 12013887651) (lf 1026943869403299936) (lf 12013887651) (lf 12013887651)) (node (lf 12819316910) (lf 136353267253326) (lf 12819316910) (lf 12819316910)) (node (lf 9003074085041039229092) (lf 5903633720499123699724) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 139654621692128) (lf 7010609521500759752752) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 1646727) (lf 3547567) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 1144031961552699420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906414733) (lf 1022420478901846028) (lf 15906414733) (lf 15906414733)) (node (lf 7315693613) (lf 747675609643401230) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 3252619) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833321) (lf 8855247897879028072492) (lf 132503030833321) (lf 132503030833321)) (node (lf 134154915823812) (lf 137999044804634) (lf 134154915823812) (lf 134154915823812)) (node (lf 2007251) (lf 8560145016600784257046) (lf 2007251) (lf 2007251))) (node (node (lf 51129505521691) (lf 123154362794038) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178115550791936065562) (lf 9298239976024551850036) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17114554583) (lf 101161714286648) (lf 17114554583) (lf 17114554583)) (node (lf 16711884985) (lf 828750298540867616) (lf 16711884985) (lf 16711884985))) (node (node (lf 1026915284316102818) (lf 102258473943068) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1613893) (lf 138553095848026) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 6125039685380314759180) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178765) (lf 8560145037491505184828) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10403045515) (lf 3211601) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884133) (lf 1117019159478976540) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858267791) (lf 1022408384407977998) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 891790797719519246) (lf 7584210991) (lf 7584210991))) (node (node (lf 1482905) (lf 3359103) (lf 1482905) (lf 1482905)) (node (lf 12148170899) (lf 139649520484396) (lf 12148170899) (lf 12148170899)) (node (lf 14430036119) (lf 124805307924512) (lf 14430036119) (lf 14430036119)) (node (lf 8121131061) (lf 7674566195271317061658) (lf 8121131061) (lf 8121131061))) (node (node (lf 17044242358287) (lf 15033171975) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548349) (lf 1008926169741606966) (lf 1548349) (lf 1548349)) (node (lf 1585320401323098144) (lf 1044938474623098940) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 14020088513050675216444) (lf 891800693324169248) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1035923583082487942) (lf 1008901980485435420) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821735768226848774) (lf 139653412798566) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807751456828358694338600) (lf 7010591487311040937996) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391773) (lf 8560262136579375169606) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p33059 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x236e46d86d690730c3c47a8838a2c7237c44751619016457e47687e8a2bb237c407515b87860af28acc8ef0fc1455e28e8568a2ab037c03651538ede15924dac9b500d945464df806ca29f230441e514da03e21028a5c4172293145c3ecc0570fb222428a1d1430fad451e21081210af2145c24d9145911e450e46f888085c30b8403651418ee60e8240bc8df102d44fe06b806ca27b04dc03641558ee21dcc0a9c155003e054a89dc23507120d7289cc2d9226f1a4c160512d86ba44b429d5135841a072a899c3d907aa137a898c30306024332897c76905ea05248158535225b216c42f88a091571dac1d690e8912f16044558896a22b1cbc88a488791ce221a895c0e300d944a642f885a9183235446050ad8ed60eb485648ff8ed60bd41d58358880b10142ed478f91fe21443b3878f0d9e0d62893d04111e1449616382bca24712e429951218ed6052429b511f80d60bb288ed0c10ca522b647a88aca2371c94340878ca233035405951178c921bc42a15115820a0cca889c3f70b91430e45790c2a2231b84180910f89be44361f5802aa217127c247510988821182883c43100d9133e3b981ab06f6133c1808303219d441633287bea2072044880c7d900ad06ae3b98651049609340d5484b91be212a87fc2250c35224e449884f9152213a272c4b909c943ce33d90f2919319ec3c64637919218da87ec669215f112c87047cb8f9623ca3e8c5490ed223fc48187d10f9623c444c90af0c4a1e0287dc6690956119a87cc7d111e21df287bc2470ca543d61f98460a1e71da445790c3112e1e343e886c311e21dea878c901112d430e3b485370a6a18b486147938ece1e4a877c773049a05341bd50ed80ca01a40d350378ee640da875c691210543a63948790915f1d9447f89030fa21f2c478889921d11f363e688aea13b015c84e8344a1d314dc29a86250d8e1dea873c0f10229439633d87290f190ba626184c500550b96174806305c907d60fa82c4a1c71a243b38729076e1e3a870c6910ca5437e22684490055437641590db8ece1c94340878e8b9b16742e650d9888242ea86bc5a50b5207ea44fc7cd113d43563b390d30ef640be47887d1112e23fc81750d388761a1c3b386c30d8e1e3481e8532a1a323d444c50cf88a2113c01550cd888e110c015503da07a2262865c02702a1432637b83db810e0f6c07c802aa18f0e643398282a18b179c2e548bf917e2412861c6cd0f1943062d385a9005542fe393878ca17b404446650bb8cea420a85cc67b216f1d9c3c750b58cda194a859c5a30e1e19ac2df50b1848e0b02415d0a511fd1f3e3e7882a917f239c45f4297846e0a5a1a7c34f0c6d428e3ca90a3052d42be3b485490a661b1c3bf50ad85ea0d62855c23705ea0d823c6c7670f1942a605c80b700fe034c06a8f4d1d7605cc78750a7912e429648088f09053235441450a390522354483410f817202dc00f8061021d428602081f90d32413a84fc34300ae427642687d991961f6284dc3d50811174e02085d3054e07ea84cc219036a078284bc74d06a1425613b809ca12723bc4065091818a066a847c0ef01da1bda7bec2fb06e913a627484ef0ded3dee7bd8f7d082a3e0a846d08d1f16108c7c1508d884a10847c34f7b882e10847bd508b825e01b2836c5d9085a41b2844c1b503bd421e021848507ae101a127c1bb049d402e8059085081a102c23d83d508c14216213842908c1402e242900aa1071dcc1208652a10304dc21b907ca0ff1a5c2208652a0db0104836507d80820874036507b81d6040283cc213068141de0a7815106e241d62a08652a0e703ac838c12f020141be11e867520a711143294001841a003400082530396414c166506d83fa00a4205506b89fa13dc37b5069885211ec25a5067808610b4036506584ee0bb2831c0f909820542830c7730785417e2d2876f0e6e1bda82ec27d0139416e04e90598cea0a0a82bc0d90349415621a875d0d72186a829c82f102b23bc40a504f8432413a828c1330359413e02081b503f921b61518041043607fa429c8ed10d9129e253806c900b214c47a8804a09b1d94825853706b6225c36487d111e21e0a825c76510a221643e887cd11e2227c29a85370d8e18943c15049875e028c0c450478ece1ca41dc8794a08b10d403646218c42189c36b83592087236c4738854a0832404428503f8ece0bd4394836120421e3a455c901115540f63e58902a0771d9c42988590f961f34481889f0f1a18b429b50198b361c1432f9018a073168c2de503786ee0de437086410f1109760e182c704b940d6163825ea0671304818c771088a150a817c7670d0e10ec3c686cd0a6540b63b383b3027a0e1c11a835ca05705241b05029820a061a813c1db204b168c1f985c2a0471c0c330838f0ef940763b39022a02f1d9c80e87d111e2405c42987cb1206408e3c887930d86187c3be501786b61b2480b50219206407e47a8852a03b1d9c42888ff06b61b3c3c8501b85e60d6280cc1c90b65405e1ae86270ef940563b3889711321f443e588f112061dec30f878c918f052411b85350daa0d821a7c8f5118d0d361a780670699404e17a835ea023240447f500f8e221e22806c7cd1211133e2a186f506f506ae2a184cd099e00aa0d4c1a900c206aa805c3d7081d1856030806705d9184e309806b0c29) (ReplayFast.packedGroup 6 0x1bf42f48744a397091c1ba4ff59f163bb40bd8ff4a3930c14010814ea38f01fc05c51998cda46628e2c5a32387423c08051c1a14e1e0a8dfc4c1237b0fcc26f51bb821646e63f987c8a36f0fcc25f8519236b1c5426f51b3893a46c622090f58cda43d28d7c07f223146b603f80b2a35703c40a751a58bd216ba8d1c66d0e2a46661f99038a32b429c3bf518181ae02da8b6c0e1034d4556276852aa28f08a430b5143887614ca89dc0f1021944d63ea883505a544be11b8360a25b035405b5123846218da889c3d508150d3e1a788bca2231f0c3e450e986064442855c02d22d9428e3b5912ca0cb1d9c85148c7875e231a81fc03d234531ee2d1919898e731cc63d4623875644ba310c6230c4140ae0669146a0371cac889500b8086402a809c76b205531de1d6903e92031d9c8d246858ece1a1247ac771232923be3b9918091db1dac80d48e78b3a450a472c04118ed237e113915491bb1dac89d48d78ed2448a46ac02f2269043e01f810e83eb09140fa48d3875242aa465c76721d1231603c90629177036c832435d8ed60d722d7c59b0b5d17262ce85c8839b00bc0e641cf805e073a0e5c02f03950f9e01883e687c700c41f143e580620f92048c02d0121024e0168092811b00b4046408f805a023a04ac02d0129042e01b810a821300dc0844107806e041a052c035014902a601a80a8814f00d405340ab806a02aa0f7c03903dd07c601c81f083db00e40f643e980620fa20e8c02f03a107ce01c81f2916b1dac80943fb80760fea1fec03b07f90fe601d83f887ff00ec1ff47918ece1e422e5c59d0b951ffe47a87fe916323d445a47db92021f6a439c9011175200e480880290cf232c43348239196208a3f2c8cb0fc920ce465883290e3232c439486591be2192410c8df10411fde46f87f690bf237c438484590be211241fc85f107d202642f88089003217c400488991622222403c8b1100d18de46a8636916f235446948a991ce239241dc8e7107521ae47388b690bb2174435489590ba2252442c85d110921d642e8874914722a44624835915220d2412c8a91049206645488188f8b23bc3e2486391de228a40ec8ef10c51f0e47687c28fbb23b440e46d791ba1b5a3edc8d70dad015e3ee80568fab1f6c02b47d38faa015a3e4c7d300ad005e3e480168f8f1f1c00b47c58f8a005a42dc85b10be242c85b50c58cf216748624899876605241ad86d50ece0d7431a86cf0c5e42dc48188f5113214ea1acc76b06b10d863b5836086b71dac1ad435f8ed60d7a3bdc7650ef51e0e3b287828f031d943c045378ed214da29dc7690a7514ce3b485328a6b1da429a45398ed214e22d8c59b0b6116ce2cd85b2a33b00f48ce5169807e45a288cc03d223145fe2d2917ea27308f489c45d38436174a850c2192141425606d9094a01f1db4807509b8086426a863c241218d439e01f90e6a3531a1c85f4f7d8ee63df2844c219211141b610f906ca0ab08ac82a51a780f241720fcc04103f107ee02081fa83fb01040fe420180820802205c0430815103e021840e8813010c20444078086101a206c043081907fe02081fe86fb1dcc1be45438ee2150a0e0c5a903810f762d383dc816b00f405a40b9807a02e22f1c5a50bc5044601f8110822b00fc08a4113807e044a05bc03d016d02c601e80b0816700f4059410d807e04322dfc5a30b7d17062d185c08bc316942f045df8b4a177a2eec5a50bb9176e2d285da86eb1dcc1ba43778ee60dda1bcc77306f10dee3b9837aa0471d9481145c38b46170a3c4c76d0f1111e601e84788b7b198c2de51178ee2445a86bc04121ad46961dd86848f871f0c00b51a3816202048d0c0830ca5467e6018b2305962bf21ecc40b0b4e0f6437b500d8c96093412586f710f71324265802a8f2b1d9c34384730f2a403443d447981ae11e48cec0830165466e01e8041057d101639a86910b4a181c20246858d0a1c943ca51998b52192c0f082849ef33de42d68f36a32f04d40d751958e16130437b51939e063ab40bf8e5aa323006400d8150a31f2adc5f581951481461e42d885f230d21463b28850a31b446c8c5d011116523ce2ce86850e5a462a456c8ad11e5462e0f585ca8f1f1d943c750f98e0219743bec7650ef93f7e2d28fde904f235441350a58b1206b23bfc7650efd406e11b901a9fbf181c399917e84cf099c329478f8efa42943c74fdb9fb63f7a43cc8d510f13f6e2d68fda90a343e442850dd8eca43743be44eb89d61bda8c4c76b046e0ea41ac51879216436a45cc30f107b22e446a883c91b7239c25b88daa087410c36b51858392343a8c1c2051a65460615082a906f945b602b916d012945fe34685dc8b7b168c384860b0b7945f646a88b88fd300d447687e9014d45ee3b7877305520f128bcca9f22ef0ee45b151438d0217223ebc8df0fae015a64ed14300ad326645b88e711ed223e44088df111e145a63bc2a303f531ce64c8c7709fe05cc6394c9982f205d427f8c9898f732fc63d84ff02fe32728bac88b0fe723b43f951558266455246cc8f511b21b5a8b9c46f09c626828b8d17115d20e1456e517187120e3c599516f80ae1f5c46f883105a145760ce915d0fed45b68ac87d4a2d7203c0d1516982560432849c84b10611f8684987e0896712cc036484391ce210a830c76f20c1459e382916591ce)) (q (ReplayFast.packedGroup 6 0x12400a83e109a6136c7ba816d01223d8c03883171ca21bdc23f85d509e610321f0d2e320f63bec023c1631ee900569738f6d011a095400a92dd043e3cfc0d98055008d01269738f6d011a095400a92dd043e3cfc0d9804f00aa0254023c7e30fbe205c46a81cd060e0f849718049008e040483d80e50f8601cc77d52dda5ca3dcc97190671ede104c27ac4d91ed9074627a8110802b0054046cf77083e4b9c7b64015a5ce3db420d8f7101ae3944038806304aa013c00a88170fc60744046401580c64b9c7b6841b1ee2035c72880150022104c7b7825525ca3dcc02a8411039a16ac3f385c50bb24ba479f47e780c6185c30c84a50a3a103200ac07108263dbc12a804f00aa4bac04687e30fce1f7c40b883525da07340d8801503663cfc2ec92dca5df147430d52ed88263dbc0278049008e015420885ab07c21f0c0d881b31e7e17640fd8617051a1a8c16752eb80e207462098f6f25ca3dcc971804f00aa10446798cf509a6136c7ba816d02c63d8c0488efb0fc641ec40b8307062e074437b85ab0e9e175430c52e7a5ca13647b952e588423dc497380dd1bce035c728807101c63d3403192e51d4a10747b684171ede0f5402184251eee014c027841119e633d422984590942101c20484e10e7617142e885d90ca63cfc97592e9012206c400881b30fc63cd43fb85bb03be078408482430e3205fc25f802b0dee03dc77d52eb84a2095479a85bb036e077a973d2e51d4a10747b684171ede0f5402184211ee210947bb92e3082233cc67a9107043e089411582291e7e3cd47ac8f4d03660cac22d845308b2379c12a92e71ca211fc20485d10ca6020405952e7809e0154148807125ce07b2972c41108423dc420b8f6f083a3db41ea92e4a5d3013c02a829100e207bc973c09122b2207a972c47b09fe101a971c41102623dcc20b8f6f08423dc403084251eee4b8c23d92da8b6f16dc38584ab0c394b8e0988f730842162c7b852e1810a054296fc32b036607c296ec049008e1f0c0d981fd1e7d4b6e35c84b4a5b31d6c29552d789da101a96ac07701a202ca369c6cb0da64b4e85b92d1a0420d62967c22103c148e62a29238a59b1fb43fb81088027440402b87f910ea042c00983f8a5972d2c57e8381173d23a6454874491c31bf438e874511d223848be90110b5e187c85b52c9993216ba963c6cf06b14b160738106a587030405f8f50a58304bc18e8352a57f01d405352bd819a030c72552bb8842368a95ccd971a5e171c6d4517b81aa0aa48bd903ea56f1dc42b452b580d201ac1a852b180c64ac2959cf551f9a15e47e548e78e4a436c45f88e6a56301841a852af80d20d42889c42722254ab64548904a55706cc0e552a984e6077a953c387140d4a969528381070627ca952cae9071a2892951c2a901aa0b8a950c39113e5327617d837b193a0dda94fc3930cc21e0294ec24106f14a6e370837aa53320ac3c0529781a602da94ac6970ca54a4e03c8150a52301fc0a8528f8d1242da946c17f1ca14a2e1089100a5131bec3bf5287890a1412942c06105d54a0e123837ca4fb440493e52818e3a1e4293fc13906f549f64488512a4f7166c891527981e2044293bc2f106610a661188298a4eb054c77d5273872e2d1a938c7190ded41963449064a4df072438285b091970ee4465526d85e24592935c63506c149a61dd8790a4cb0eec9325267870a23b2932c6890f25498e1d78237114244a48095261847a0a1a92fc23d0581497611e8652a4b705241af525987be119292bc2fb201a3df292ac36b0ded490e17a83ab2485494e0f59114a4a3437c329484b9062212c1a2511d8716051c88e524f8c6214ca91fc7030cc248fa926c0770055492e330877aa3bf1c0c8ef52498716412c44c5247a02a430a922c1250219490e450889f22522424809862f208d49060ed85bea47f0e3c3c1523d85f60dda5dac3ab176948ee09f9239915e1e42891c68b224548de1268378a46b0eac17a814906c218d489050278e2a409a919c3910e061dfa14cc0a30d160a62918c17302ee3b6a917c6270ef5440e881819aa45b1f5c3f6522b820a1cbc272522985ea0d6a88ed04b06b5044e0958112962f0ed41d58b16a19311042b34b5f80c6019c0d34b0b96be0e441c68b0a96bf2d7c1c98ade8f3b05340a5837122391e663ce87992192420a913c3eb09bd489609e835aa4470d9c0a9427f84fe194a093c1270219488611a838106bd487e179835ea43b1a7c329521b86ce0f0a90cc4c120660534874521784820dd290ac2fb0ded327612383c6892f327424b5213913e24243c852118e3a1bec901520f8cba1c043bd520d810202e2905c2411ef948261259207849a0ba2902c07b013946660e982828c07180c8cc5203a02a14cc312862d0ef620ac3c6485f90be2202900d0110a6618b43c651ff888a19b41f991bf0b0a11828fec5070e8547ee26084dea3f320ac3be51f7837207728fac3d5080d47ce8df9199086e04c429551f18efa449c1ad51ef8d2a1cdc21584370bb547b634a87370bc6176c10f861ca3d70f7c8f4c4bf09bd479e10f81f8a3cb23ec3bd51e3825e0d2a8f0d0d10a65477e1c88782a3bb0f8c42e8056a3b740fc24751d9a0361d0c8ebc87311c1475626083f109bd474e46c8902866b0cd419251d180fe02c2094c1290219473e1158616a39b) (ReplayFast.packedGroup 6 0x151c8c38bda82834e942d185a502822e5c5cc86570bce0f3c3ad939112f2151c5c99187a0f6445a4bcc67b19fe36942bc85f1a5fe446a0a0d3a506fe1bc436e82510be217943ad88ed27520504417ccff1b4a15e46cf859988b6137a0a0d3910c921bc42cc85a30b4a151c5ec8617040641ec2a1882f168225e45eb897716de0eb40a04bd98de21b749d548ed8b46169402f805d0c2d17c637286dd079e17c49d187630be6151c47685e720e620ba476c5a317ae41cc88b45f399fe31ac0ad907319b917c61bf85a30b4a094413b938d130626145a28bef0be217cc5ec8cff1a8e065c0cc87d710620b341d8918711d92f662d189870a8e2f5c04c8bd9222d4e362d285e713164e544174bd981d64302417c6490de216942a18bd9028e151c66e43cf9b56340c0af939719c2016c83d414587320e6c1bf85a30b4a19cc1288be9271a1ebc51b898117c62f945ca8be70bce4e949d48277028a07169cb8d02828b2f9c5a18a370de2168c2d286dd0eb605149d58616828b16945f285a317c625fc4be86430c961664101821f02820e9c1d882bd163d05062f386570d021c9438282f30ece436c4838905120645f445b9165203e16bc2d886a70d520f3c476835b038a033c166814502821f1441753a98c964ea49cb875d275a0a141128c7aa74b4e649d253ad8dca1bc42d185a50dba4e8c3b19147275710c426f53a58dca1b749c793a4a75333fc6818c4f2722058c83d8cbca74f192c1428c7b00c6019c11281af1a054e969d281af27221d8a685cd0b0b5a35529d2d38f232d4e8e9d18cff18d6056c9af8cdca7474e8c627815f26be312a9d1c16902c64d7c65e4a6f94da179c53753979b56057c9cb539d844e4e729d0c1eb142d4e7e84c82bca73b088c142539b844607829ccd38f20a14e5e6708dab02d231bc9cac0eb272701e486053918b46169403480670c2d4e3e03180df01b231ea9c6cbed0f462fa29c5c43b0a6d4e2621a86bd270f038c25a53858e1e1e229c1c67b0e3a42da920c71724814e063ec850ea6ff0d0c449851290bf217c24a50798faa213c83c537d8c721904160537b837a0c129bcd09926e219bc81c41d182560742433c0e90201140e433889089f713ec28186f6a6ef203c0d05375843a07f29b9c0e902294dc60da81dca6df036c04e536d83c2426411285dca6d70c041258374a6d3178c8f385daa6cf170c1129038a6c34d8481953658cea0a229b1c14d246d4d8617d921926bf04c483d530d8dfa4c329aec0db01c611929adc74d0eae1bda9acc667095e4d5e06c8466a4ff49fc29d535581be465a9a9c4b90a754d4639490b6a69f169439d9271897e49c29a5c72709724d2a9a6d1f90f194d2e2a29202a693167480d5347830a393a9a2c6f50a7e06ac1be53438ef6429c8a1534185e21cbc3ed533f913e19648f251d98cfa16742f791d8a67b21cc478533b8f961df299cc53f099d45ae3eb916aa66f19bc14353358922179435353338bee1d0a83fc5a520fd4cc61ef85aea04b1c54812532fa2b220ba996d30b0e85475e3a191d70b914cae85b862f06b14ca63a2932791522342992c22503c94c8e17887daa64315148a1931f913e23ec3c049ef846a27ba98ec5e5058e1aa22dec3f30b794c6e2f291a2a63308ac1a853178cf61c742fb92ff216d481e37a92f9240e0dea98ac49d2211409e33a9026a6270fac1ee5029877240a219ac907120a45f445485b10e8a070c19a531187e619b419085c2a3ff201c0c348cf8e2a47fa0edc1db0cde0a0a458c8b1119d23a64748904a61f17dc2d8930b0e894c362fb85aea61722c4471460f8cda1184234903901ba183c306806ca613152c1c58780a60f179c2d753058dce1d8a981c703070a1df2980d0bd0f1949063379240a4af1dcc92b52ffa17a1a9a3acc7590e9e1bda94ac40b080e421c94a40f581ea03cc37b52fd80ee034404e92d501624bee220869f184d11ae97987c888c711ac31f8462a5f30c04125837aa5ef171c0f752f5819a220424a846d25a94bce3ee81ed051a02c2978c02d01921f22977c6410ca2119a3fec8750ff90b3e3ea8835059d4bb6033852aa5d7018429552e781ba12d2942c06725094b9608392e3802207b296ec42d08194b6631c864508cd309e33a925c8fd3179c61347e780d6018c25a45b980ea1fa227ac0f122d1135e20c87d689a318fc328828288bb19cc389878888ab115422e865287cf083c017803702364402191c4d109ae1bda00ad2e51ee600547a6832301c63dc420d84f4864700547a692e71eda107c209841b1eee3dbc7b886bd0b7241a200ac3e71ede10547b880151bce104c19143e787ce16e697285871ee50f9e9728f73002a379c1f392e3082213b496c43e79eee108c20f8f710647116c7b6408d81ee1bda024c1b903c1005600a8f3525ca3dcc971804f082233cc67a80491df601cc26c84d309b63db47ba841f0826106c0b18f771ede3dc4047822500861f8c0368865011a175419186f707c30c640804323844a009484783230b7207821e5c21903f1012600a8f3525ca3dcc26c84d309b63db420f841308363ddc7b780491ee102363f385ab07ce0f2c204840b094a4bba024d2e3044a419c9728f73082233cc67a907b06321bdc2ea84f30942103200ad2e51ee6013c2088cf319ea095404692e71eda104c20d8f6f1ee2))) (q (q (ReplayFast.packedGroup 6 0x444c20386970bb9504e18e9070a8230c74839407d80f601f432948938a2e224c1a2537184324dc2a07c46f014d50360bf92be941328a4504838514f1502e1e685c707f55026068809ca80f03640365405903a21ba22ec39b08b90a8615082ad0ca5098e12a809084b7096c3138262a80700e4a00c7d5109e0d02945c02f023a00dc212928aa7ff121c8ce53fd841e0ca41a053fb8916101a9fcc56d0896150a9fbc2050366073a003c8712202001c1fc53f5896a4fce3338468a7e3109c24591f4a08b038c82253ef80ea0292614cc2902ce057462553ed89c632ea9f5cbe30bce2f929f4c1310ec54f9e03f90c094df179c51d4a6b94de29aa9f2c46f17754f8e01e8059058a0baa8bcd17917422dec9f0c3ab157145e68bc83ad07662a629efc0bf191d4f763528cfaa79f17bc5f75183a79e460c68e40118022072a9edc0d100ee02c29ecc673201d30a6665815b18bd308e2d185a9259d1fa62d185a518521fa461153d781be282a9eac32b195d4f4e06c81aea55f16942d1822b255e18620a0c67302821b743c453d1825e0d429e7c211041634129e6c031005e34429e5c0c5019a319a538cc3b14e14f0606a82a905d54ee62cc8ce0a7670c7c6ad53ab844e0d429d3c039006a31fa61acc351a96081c6994c35842a082c68f44ed885613b21a9c06300c20d4a0a2c291192905060a28141073630d29cdc6a51a8d4c5e32b9316a2eb04644338cb4986b1ec41a64145828a163c0a04bfb8bce30020cfc10922ea143a0a2c1410f66051467581410736067a4c7c5e717f5067e2d185a50f6235843098d63033e263c9dc8b7f8bde17dc539419f82d2057c62d8c7b198d05160cf8141073619cc5bf87b10f6605143a08cfd0b224eca5bfc39b033e085c0a08571023e1ec43d9859916fe30d40a253999122145a61acc350e8231ec2c38cda98f741ec02d939496ff219c0af815b196e31ac01b817304fa09dc68c8d47005e032c0a281a11866203c26c87d7083e36422cccc7b131d067e2cc81410ae20e6c2d285a90f621ecc1e78a07033e219c0fe8a8490cf04944334a17a2be02920cfc3cf1a06019c83d810119c203940748cbb02e6047c0a2819f0676283640587f3020d25fe19d8a128b3305042d185a50f621ecc309414187361bc42d185a50dba19cc0a0873f12fe4e6c5068d030b32186421b93aa8b3325fc9cd8673073616649cc8a0d1a0633ac1cc805d00ce087c1148ce5274e4e540808cbd01d2326c819832b16fe2d940a38a16a73716640a085a30b4a4f045f253998b3216945f2897f0ce60e6c9cc81410e7e4e6c68185990b464f062f48be2a737168c2d2822b0c3201a41a94d5b8b4616a49cd4c3b8b46169453685e914d530d60c793a3186605a4634874118b530ce6b087411b492f665ec8c330bee30ea5ecc5e90bde30d24bfc97f0b3205042d185a5146e26045f18be50bd24e5a4bfc1410e7e168c2d293c112fe2f6430c497f845208ac10193c102821cfc2d285a30c261a8c2cc839b04a21ae44be897f1686356c9e4c33b16e1356e6ae8d5b1a6e04842109134a783050439f85a50b46184c32486730d72136423053bd8b5a33da63dc5a5277217bc51d4a85997634cc6b1832b142516663398a850b3210cc1cd8c7b02821cfc32486f1026241ec2958543277a1e9424f856aa77f046408453bd8e7e12d42b187bea73b00ec01b8cb0a26b032c89a4599950a166421793b68b334ef454281410e7e1bc436e93c70b324f043a093c909be192c339845b273a4efa9e4d3c10e821cfc96093bea76f1bc436e84de8b33050439f8a85278e0e6c2d185a91b524edc9e481e10d7e1bc432586dd0ce6166414253c982821cfc54293c71b524edc1cd86490de2019c3d2810120f603a42a1849f277615929e3c5a30b4a1ae430953c5803e04029e1d395222d4f066d585751a054efe67585751ac14ef6339839b150a31ec50553bb8dca1bc42d285a70a0a11ec2044a85873619cc5068a850ce64eca9dbd3b70b4616945fc85e917e14ee62d185a514fa17a453a53b78b4616942f785f717dd4ed62d285a903f94ece26c864908c14ec63cf87be950b4ebc67f8a8519f94ebe9d785790aee36929d7cd9f0aea36729d4c5a30b5208940f053a589064b5297fc4b90a6931ee03180dd01c631ea276c5a50b4e13b42054141873205043d787a525fe28fa9c7c32b19354bfe1bf8b770c921bc42d28bfb18122e741d690db1206407c9148139028e461e2a18bdc950b15cc67d41418ce60e6c0a08145141b4e3c505c12d035d263e2d185a512f329dc54285e714fd05162d285a30c262fec51f8bf31802179c1e741418ce61e8c0a2839907360502417c05710ba0fa22f9c5a30b4a283450585e7141105069d285a30b4a05044cf8bf714862ffc60285e7079e4ea43ad93910be6151c8c38be08be71bc436e882e82834e942d185a5028228ec51e8a390bce195c2f98dab0eb625e22f9c6810be6340c3ad8cfd0ae617c22f9c6810aee17c20a0d3a506fe168c2d2814117362fe44c7898d168e2fc417992ff079e17ac2f685f30a8e2f6c88b81391566446c1d993ad92064e3680f835a8be7094467f8197033244d46a382770be64eb297fc98d131e26449d282510bca1d6c9c893a904fa09dc97f8cff1b4a34646a38197033215e410691351b3e107422d8d90a5ff) (ReplayFast.packedGroup 6 0x940a85329a6521aa2985c65f0e0a17dca53930b24dd47e69569382896747e485b44b1896212caa56d303224e499aa55c5e711e552a617983832449529e19d87230e89224e0918892a6ff048c9bf460f8e12183a001c0370005471638a91c48f3b1dcc3ce50e98dea43a2003c417000d20ce1148832a8c3109ca3054178826505a9f1c05d27c5476639591d8a01b1dcc80643d980860f62854c03d2151231e3b588c690b71ca442d4503882e140a766c4251d991c363b9870ca2bb039c8ae53fd82324ff2a28c0c328a151a638e9468a94b03a492253118e2e4c42369c6290da544762a4911ca3e71c548f9549d85ea52729a8c67b26a1004e08e80128b6f10942db540f8186503a131c0c704c5502e20f940aa82b109ca0a54a38b1e06a2266c44f0999507e2ca941ea2eb04848ba52f784164bda953c381254d4a861c792a0a39b1c7c8e6501b8d06406aa1dc0db287550f6112943ca943120c8c052d7885a4b5a767c2251d9d1c4e1cb8712a8cf111ca335439843e50e2955c20525554c3632b930ca6931a0c9a452a984424aa2961c0c325854af606792bc8c071c2430151bf8e2a46fa472c21b11c9234e3b588d29177089c45d4a1781820b44416ca171059502603b9408a93f19c480751f5884e47d2850c1b52141426e213909a90b70eb442d90aca93b08d41d68358a91f0bfca47526185b24982a4dd04106b1526629b903d216d525e30f862725a544f6113913ca877088413982ec8a0704741e684e307ca140c28945118ae650ea286c50d00a61442a4ac7150b81524e3388788a87b10c4a1e545389aa137437b401389c6039c08540078076138c001c013000e000c3fc810aa7df00dc08e87d6a5d3082c2d681b303994b5e2ec8408a2ab035c24191ac9dab1a7c2474ecf8b760782766c2171d97048c3eb4ca98cd21b022dbc1230e82145a004c00907c506fe06d946e80930124765841d1da2106c76785910b6e012476584131d9a1074768841122aa0124765841d1da2147c03081bf08263b3420d8ecf082211ec84393f490671af4812861c837f0124765841b1d9e037420f8ed5082206fa2dbc0491d96107c76a841d0eb63b420dfd2db00923b2c2098ecd083611ec7674049837e012476684171da2106476a84151d9e104435c875b0f7e1f049c2847da3da184a173c17527dd06fe0248ecd082a3b3c20b85911da102d641988108093514c1ea92d728a616dc20894932136176475985c5037e06c401083d528a6116423e80491d6232a465394950ca608fc12282e71d7209549748e2701ae02d2a49c47b28a506fea2981bf0b6f116c6e141bf88220f54a29845908fa06fc74880491d62013c02a8ca9194e01cca4a86531da6058c04787e30fbe20848af847b213617142ec8eb3036607bc14685b71d72524c71380d7207d16de8fa909b0e760f54021822905ce4e2412185b7211e00aa822c2292089525622994528bab021c0428652837f10441ea9453194e32a426c8ed1084a3b5422c847d01d6010c2298653010a00ac0df83f309ba135437b85d52832102424f861285cf038c11486bd05cd11f62e8847d0811524e027805508220a4403a81ef015217142368408a923025c015548f85fa00aa024c04928a7523c76752d79daa109496b8ed0809311ec20891f521361ceca4883d508b2010c6548ca708a60fcca298ed5084a3b4428c8323037200ac17f9099009245fc3f3545387aa010c11285d10ca606dca29802aa923104422c94911952329c23d91f52136524c121828701c60884a11851f1da2109476a84530ba2194aa49c41123ea426c39d84bf1952329c26c84dd1da21bdc21283191daa0fcc9925491a91e116c767548f8842136476843cb836a0f2aa46c6910882522e3338652a913052c015543b883650ec1f152158ee64852a43c2a1290b035481f548388521022a40c12d03494bae26f871920f50b0e03292ea85770b0c32382baa70b19ac9c247139efa1c4ca3fc6410f1151f6481901f2451411e2a184c70ad9202681488091216411aa31d46308c107060ea81c0a8f7430438583d50dee51e6180802aa8e723e48be85b2831351cc0c454778cae4c1aa3ac8cb205251ce4038908899b008c01384cd029e150aa38c0d928df01e404e546d8cce08a435e910708c151ae32c9302a8d31bec9a654678132090c0445465846e31daa31c675013a118aa30d06b23e9517e9a78100a8bb44044488514811b03e4046545b80e2516a812c66d2049516e05e808ea8b306cc0f65457803604c4219806ca8ab10ac036540f80ea503aa10c1192841514e07e81e0a8a3060ca07544f8b1a069aa26c42908fe101aa25c48b25a951263a08512a88f120c06b80b2a88b1d543a580f4a88716240d4544188fe02ca145c73f06990a061408641051550fe24180b2a87b16ec30c543b8a06143aa02c3fd280a0f92a1cc5d903f92836214847b080d066e506819aa86f0324047543580e6023aa19c41507f1457608c817322ba0422a18c22b00d950be2608542a85b046c10b8107068650ae42787faa85301c4053c0bd014d419e112906689af00ec26b470d8e1a0bec2745427803601b2a12c1b90609508e00c806ca84300dc0b99102a83f1d7c1a99196a5af10cc23d92d6a83b002c047541b82021c2c84754198e6a1ccc205541780760f348ee541587aa)) (q (ReplayFast.packedGroup 6 0xdfc5e08a412aea2ada577c693057d1b5e39186fb2b351b4e3c5873f0dae1b4c2b887be90b717bc9a446d38da60e6cad586d706fe1c8c17a8af913e619ecab88a908da756ac36b86d30dfe0eb417a885b271a154c5a1485b8dae1b4c37f837f075a1c8cad38903203e48a4503813d152d1b5e36986fd0d8e0dfc39186652b562bbc856839b0eda0eb44f98af70b46216c317862d0dae428c579485b85ea4b4c56c83ad10b642dc481822f203e5454914814715e52bbead5837f215a0e6c39182f515dd42b6ad586d30dfe1c8cad995a88daf1304225957a8da70dfc1d682f50e461b5c41d86d306760c42369c3ad05ea42b4ad586d3271b0dfc9c6839b13e62be49d68af2a71b0dfc5a38b41271a4e0a369d0ad0f161cfc3df95ab06fe1c8c17a85530da60e6c577caef13e51b4e1bf8723075a0bd436984b7215a56b43178a072ae22a5a856c37f075a1c8c17a87b32b5656c485695a9073627cc57981470a8e56baad4c37f075a0bd45a088ab271b281c4818147271942b61bf95ab0e4656cc1cd90ad13e52bbe5779575152142b639188ab1206407c856862f2b5156ce1bf82f525a62c3c56e81412ac556c6ad58b4307362bd2ad5c37f293b56aca4e53ad828e4eb49c155afa0760d6aad6c85b2af619ec343844b16a156ae894890b115554460a39510ab530bd442d9571046a2a42ad3d383216e1a1c5a855a3846a568aacdc2f5075a525c3be959b096556969ff8652ab4719ec42d55a18e761a642ee426584ca09d4329559f8d1a177aa32c68928c9100e43d90cd080600aa14cc2cb05310fb633690cd07da00aa99bc241266d0fb61f68460a4ef0cec93b559d8f3e1eea259d4970965566e478862f208242b292ec69f24b9566609e91f0ab2f051c56355958b4a1a34829559385ea0d82079c0f30229564632282be916317dc458558f8bee533aac6c6590ef5562e113908aab1310041ee5587876e4a3aac2c387293955ee1d682f50a8604e4abd8790ab0708d442d5581804a053aabfc0f5022955f611e81daa65b17dc996930caaf740841b0552583d65492821c6350c62410c809550b87560bd40a4950aaaf31c74464503da07a42faabbc67b217d493e3b4878d120a493c481483d839249bc41e8312aaeb1a1cab852d387621a2411b92d2aae717540a75571827a0ecc9d690b6861316c418487449137459444d85328d1710ec345556f8cd20a12201c40307da0f72ab6c669050d173634085cca0f3084c83c556b875e028c73c54db8ac62eeaa6cc1dd29b2536aab4c3af2959559e39c86f69cc33d3475d81791cc144168828788a49f4594868924e8da71d9c3695543893e550caab5565843207eaab1c7710d2641ba36bc8552ac51b4e36986d722ca44a4ab1c90526551b4e31986d2aac31a4c87b555f80e202f404854bb8d2652eaaaec76f0d3a41ba851c14721455506aa0837caab70db432955598c021b02aabc667093e5412aaace7b1dba05e47ba5553888211927e4c5771f914da62019368aaa30ef48e553238e464c8a2edc6950bb54976339814124b9553e02c802aaa9b08f492f94df25aa06d4142554b895655263338717888a119a12ec7170cc61b0412e85beaa8f20fc47e55458d260f1aaa1d409091d429e853920e9e230d9c788554184820e92a9fd48f0ded54f62f394c8aa770df41bc82fb074954e63368464aa6f16b41f255358e12534a982c6df260954ce39985daaa631b8437487628d171a2c31b552f8082010c2f1552d8ca20a12a95c1ed2a53208c3fc55278aa22962a81c1c32a05549633c85ef0e3e172a8b0d1610339548e228844f291e00ac0e98324aa4323049a4551f87ee3ffaa8ec4c70ded546e014951987da534aa8bc63506b9545634f844b0ca5544e066915ca61f01a4033861c8d9f196c0e485f7261e16c436788b891634c3445886a6aa2314e43189164a24b1aa489285caaa1f1794920550d8d2a1cdc2ee550b8ed6226c4509165225218cc1b04a67827a052453355098046009c0a75507893a54162208466a0a7199c829526d8e4649b28bfc73b22fd540e38b85beaa030bc418854ff84820bec1ca837aa4170e5490554fd82e63afaa7dc3bd29f3091c1bc445f88ae117c3295283877a4a0a772c3f71dc9380678b8f5f02b63802987c657261d53de31c864508c153d63389314a8ff51fc1bd54f38e661772a78ce751ed205e476950cb8046432aa77c05729db221424a54eb8bca070c2df44038086100c015512583ce4492a74c0dd28dd535684482bd058a0884a6a51db8c8e192c32891daa9cf08a417654e5810e01e423354e381c60bb2a70c6f506d6150aa6fc2bd22320b12a6ec301295e0df2a6dc61b0b7d40e69b3861b20715366a69806b086207742df54d7a19a119aa6ac0d505d9534e2e1936703b9534685f84b923c347844815199847e4662a67d17d116e16c412986a8a99b091c7be54cb888a199c3ce54c98cba1c042d854c78cea11a2a62c4452175129e25684a691ff1df489388fea987152409f90c2a98319a41208282a97f52bc97c48e98bee23a49c154bd8bd223caa4dc8f10c5e526aa5dc23d0cd2194aa5cc1490f261e44317862d0d9a428aa5bc42d080d52d63be882b119552ce811882b24c952c638285f7294d43ae334844b21d5062634480a3031242da967c67526ca4b3c14354af8042) (ReplayFast.packedGroup 6 0x20fc349868d0d622c945ff81db16522fda41fc99f241653fc3198be10a9209041ca866709560f1c16c82832afa32a40e18bf70bca1f6ea648c99241d18ceaa294ca8bbf1dd439f87bb0eea177c1d289ef0e7e0d342548ba10c6615245f08551088a154c8198bd321f62ae496a836721ce09dc08291391d6e3afc7128293164918ce2548ba10eea177c1d28b4d13de1cfc1a686fb0e461dcc3198be1088a358487d94bb25fa0f1c13b8b251cde3f541498fba8c670e441788d5f06221d9441b883b0fb623dc25c91df17a619748db8bf68bbf2d341c889ef0e7e0d342548ba10bbe18863ba86328bbf3f444cf854917c2133c2a88bd31572439c0828ebc89530cf452184a918160e2c37d8621180a19642ef877c8c430cf452184a918161bec46d8aff07160bd41aa87230e7e40d41a689ef169a0e7c3108d4f1aa22c94a5d82d909a2070c187883b107e23dc47590f90e8a4c6c5fb5035867a290c2548c0b0df6236c57f838b0bbe43e48138bf691b70e2c330877d11e24104abd45df91e24104a9b44a9867a558446d957110ae21648be8827113e0d54388873f220a0e7457f823514860e1c5f6876d0ce21efca568bf70dfa197c81a8bc32b0e2f848198445095251840df946f095e118499883df0d1a177c2d754618dfa119c23486af07be194c2d785a50bbf17a45ff44a995fe197c37e873f0f7e267c323864b010a56a435c84af095251bc9fa83df07d616bca4785e928c22ffc2ef80fd037600aaad4c467037e4cc2ac3c1470a8e4e2a81ac65f0882127caab86912662022c81a5571867a558457f957b14855586ab08855107655c419e82f508ba27bc5a686ff062155c6339837f201d236e19e87b3180a1c4452182f50ed60d54391957115fe55ec42b885522fa236c5fb938526220e72abdc3872a6d55c619e87b3180a1c4417a876b0e4619cc22e900f13de2d341bf86ff2ac2215c42a917d107622a446d830f294e2fdc0e185e52165558619e8673201e0dfc5219537a0762ae2a56d311293d18861d4833d0df60bd43919537169a23a4a5688550cba18844548bf7096e47f2aacd2d5050954de1c28b4c91330ecc44c551b8ee65582a8ac41f2a6d41be3b8906ea9bb19b4a8d547b84965372a28c7712a29414e3b89052a6c301d4a28401d803a4d828f9c8cf23e5198e33195588b9b1c942e6526f8cbe49ba9aac59526a911ae01c846a8f331dcc3cc43358dfa0cd2a01c04328f54db601794029173197c93781c91171238e30091a2837306e49b648399072238aaa6c3a91525412616c954c93df0cec5a648d3846e27ba2edc7370bb520160ca813d11a6201482453ad83760802993c385140d4c761d58360952b0ea454a526b8cae46262fb9333264e406a851c38b23e140ee17a83ab2449406e33e84930d4d2ef67b981791cf12ca6907933d297923a617a91888f8f2fdc2fb8c048daf1ecc5de433d867a22aa369c2d919510cf619e86d3293d0cf619e86d72b5a0e2c4f9833d0dae0e141c586fb120a22a4483917d0da61c8c17a876b140e1c648138a390b3619748b284b711b628f44748a352b0e1f1a474c6d707161dac17a8723120a1b4c4548385140e409c51c8719120e45f446d8a3d0df6166c8b284b70cba55ec3e3c9fb05b24eb219ec903075a0bd419e8bd10f8e2f7c85184b924d51f1e19e8bd12b521c64481901f1482561457e8905120e23048be872305ea1dacab885531782409c5fa859b11b6300c3e385e920351f1e3b88903203e2ff42d2868d206641bc09c8b288c671cfc3dd433d9206407c520958515fa56a448388b70da60eb417a95bb214651941b08b23045e189c317931d17ea1bf4481901f1482561457e95bb214651945918bdf132e0bd439183ad2076241442195b30da6241c45b95a906c208bc313862f263a2fd45f58519047208ec31984bf0e320c1c8be876b11d2459419e84bb097a1f1c40c81cb0b660f7c26f531da63a076c16c8c02ab7756ec2a88beaab7715c4ab8c73f2ae123a645488430e460cbc3a281e70bca49045fa91cd11d22ff48bf8c02ab530bd45a58a4106761bfcad4526ba03e4344935452f8a5e5262adcc691091d56de24986aaab2b19ec353532fa65e0b32594c771075a0bd4a328361165208bcaca53ad847a1a4c8cd867505060764143809b2b62141c3a185e5275a32a2adac7710b4a1a6483755598d1a5562998c6c108c2179499853ad89524eb28fec71523460fcc2f291fd09bd49463489250a62f4e0c48288a9262e15cc999419f823a067aad9c039006e0cca98ed241263a076aad8c71909be0fc49d655a9920a20ec1c18310ab0f0bd43b5958728ca241cad48904a4d749ac29d55a9a2ca14c4ad455af827240caabdc2372b5210e4abd55ad87121b5a46dc8a911b556ae3228468ab531dac34482370c6d236e2cd86fd11b6569aa53c6ff294d52663b582350cb618da81dc1470a8e40eca4c55a7a61a4ccc1ef850709bd563eac7816d02d6379aac7cf7502ce383a999c6fd266549763b6925caaeb1bf4ac7549986c218bc31a9498a75b03fc03650a3a75a2902369c73f0da6428c2b895718f161eeaa5cc69f24bd428e369837f0dae2fac1bf83ad0dae1b4c851855317be2adc44cc899204252e29d6c14717bd428e369837f05ea1c8c36b90a2a71b08f434982d9057942b6316853aa147)))) (q (q (q (ReplayFast.packedGroup 6 0x2d72af5c5950389306e33c867d183557a65a68d5b2bc6168c5fb85a515fe072468e875d0c254e6e9cd8daaabcf087c86b55e58b46169403280630c2d578e2d185a517ee179c5ff55e1964a0b2c57f55df8dca1b743b185870f79577637286dd0a4a1d8aaedc5a30b5209c4aecc22103bd4f7668193dd19cd575e6898d9b0b5a362a9f3c0f127cd05160a28d32abab10cc25a55d3886a42daae8d033088a199c2308469095e51ba92bc71924ad44fe219913e8b9b446c45f85cc91cf179c47355cf963a0b2c5795541aa820ddaae6c31d0695484625c9210a2171a44021803d0882442a46dc68711b5572e34a87372a5d54ce3039532ab930e44acc53158cea4c52ae3c2a1207d571621e853a83130eec0c455c3865607c2a2ac04328a957061ee906908c156fea4f87110f2e4952adec6730f11545e1099134a09b545c8265143871208d41d886890f1d1b4687886d122854a6e339839904824a6c3c45017876604f480b55bb8f9648ca80bc38b202d56b62a581951ed148de05891d1246d56a6214840aaa7f1c643b8864908a254fa47fc66111fd487e1c18147243d566e478878090a321441af52d1a25223f43c04fad846e3eb285bc5a50b4618623c7c78f216e1b2496850b7a16e1b0c3c75351875a4d42accc6590ef94cae394932aab0f1b241af557b8bc617741eb94b6aae31c641e581f9043a0c92ab0c22503bd54de180824b06f954866ff815b1eb154767398f6302f23b22734ce6902f23af2856d01121e212e485690bea40712e43939202a427484c29b549b8ee25472259d4970966526c3be55039cb2061475554cb8aaa2f7a82cc241072a4162a5ec55917a151862f49348a4b7052492d86d50a6950c625c81490a7523761c488dd224e43e28ebc72107ee1a0c8eb5323871656622bec1950af949863349260a637199c25592e5888a1182963c38b14854ab63288460827704ec5bd51f98e3a47e293dc3b124f547e68fc9332a3af17a48eb527b876e2d8a900d0f1240149661189064a4730eec1db89dca43b03ac0a751e5867a28828efc71d2af24ab499950fb8d1243ea8e6c72714b53eb61d7835c8f273f0c73a82911f5918be3c987910c5e4b1a345c2370d15429e85385349fb73f6c7cb51a58bce2b52888c72916ed43ee1d88792a18719ec3c948ff846a0e2447f50358bce4d2244ed52111393f46394959a918f43c482088c69f831a4c8294fbb8cce546a479c43b11e53e4e215840a9e2301fc0a74d5f8e6a1d8a6a8c4810ca5326628e8566965322bc86192390f26227c361861f23c927be38a83f308c64d9c253499d886a50c2479c68729a122b624986590af622b43bd48eb8a9208ca46dc71d0f1916fe38a85be917315149074157804200940ab429d8d8219943dd41bb843606ec14e81f88fef1fdc41092e4907f01c4052483984ee06fa418c27126e1209e096907a8f8f036c17646338cce1b0425587ba8b97086c162425d8882076e24f84608277290c09d8c0b09522e843b9899f0e7e09745f0825b069a27bc5a682f10c66172c3329033088a0db40a6814b2182546ca4681db17851d0e2d191f309d246fa2e5ca430e7e172c5fb88cf0f7d18ce80793850cca172c5fb425d8276302c2548ba104ba2fdc3358633169a198e1cb900e8c6709745fb813b18161c8c178833b0dfe527c8d1902506fe17940e188390e89188600f85ab80c20402130c1eb17fd09763b48a430276302c2548ba10e7e166c2d586fd04ba0d344f78b4d05e2172c3d98bed0a8e172457f838d0392098418785e50bd220dc5ff932309722f4c8bf90891f25177e358807c8b971bf42d587c704c22bfc2e4c39927b109861c688b884bf0f1c7be425d8276302c2548ba104b70e5ca4f41db957211b459283c70172028c1da8e6a8277290c3ba873f02761ee20e3c247243904ee31084ab02764b6431084ab0cce04ec41f81db15fe198437d839309522e842ef877d11e243c447c917d038e2c9412d8bff08c60f7c1f991a517ed096e123866705f61dcc2d2907f20a62f0c5f0934f17a608ce25c9142838f188425586670276076c57f86610df60e4c2548ba10bbe1df447c88c1104e1d943b9823111b62ffc2d281c70d764bbc83f905317862f84345859b04ba2fda0e3d17d0cce198c3608bf70bca18cc2d7865124b104ee0ed8aff0cc21bec1c984a91742177c310877d11ee22a447c88c1104e45f433384ab0ae21a8c3b28773133a266c391808b2812098409d8bff0b4a01f404e936f0176036433186c117ee1794a6485af038e1d0c3a2841d067e440402b87d710222214418849b046618cc328933084672c9416882471cc63d447e082c1034205d4788413b8bbe199c0ed8aff0cc20e4c2548ba10df618843be88f9104e23040458261281223dc454917d09561dd43b9899d13361c8c46d8b25048e172c16386bb037e4dbc12f825b2a7601bc03e862f0466070c55c82a30b46460c5fb85e90b5e473464a8da30e8633842e4841d079a0cfc061813b2221172e2e286670d820afc2f281e7043e07f42e585a90d0652345e148db846252f44798bf70bca0972130c6930d1a1ab45928bff046252f4130950317ed20fe2a48467088a2f82319c5e50cce23044798bff0b4a41fc300865317862fdc21c927a83b718842ef84a917420e5490594ff133e18cc5f085490482) (ReplayFast.packedGroup 6 0x2ffc2d18bf71816197440195db058e0dfc1a486e50dba43e447c88b7111e301435d82db05ba1d8c468813109b25294a2a95ef1a160cac65048d18692358c699832b294a32ea447c5a517fe578c8ab48038b4a16a410d81fc8bd7223c675418b91a2285c5ac818b07850ce660483492bbd062e4688a1716b20d2419c864b0c86466c19b86e50dba0d9c5a68c0915720e545218aff031617ac40186430c96168c2d4879d2ac257949c882bf034a5024a528d252be9062e5218cd10b462fdc38088d10c96190c55c8a1717da06a40ca8d030f3a0afc04f818a8bd71a8c2f54a1787821794668833706fe0d2437286430b4618ec36e8bf71812285c87c87630f7a23ec28386c10f9a12442be4d25abf605cc0ad8c4899a30f046054c8781a652024aacc9b02fe31e2401d5eb0ec5062e0d483c1066e0dfc1a48ab91816290c5f6865d0a9606543c18ceb19ca23c41958803031517ae4aa8c0886730ce409c86f12062290c55c813f17c10ce6183864b0c8623448cd83c1066e0d242d185a50b52219c64382bf03fa1e740318067040641ec6638c75198a338419c8035074a0694af18bff17ee094465e85eb133644d2643cb5d19a20acc6554b5d8b52169c03f80eb00552d66321864b057a1e746c44a179812578c4aac7b5180923461308b2487830cdc0a088d1072e285c4aa83c12bc20b9469e49559812285c19b88d1072e05041bf83490dca168c2d286dd17fe2fdc57f8ba1180a1cb42f3823505ea0d6442b88c1218a079c5ac89552c021d8a5acc6430c96456a50bc7af18112556af294e691a30cdc1bf8b4d10db05042d182f117ee302457f87050cbe1ebc60295e310791e762d285a9043e07f219bc2612c3e1e746b388d1066e0d246a786f30b4616942d486dd006e0cac08d8d2503fa0804159886d209e080c10f8c871a760c946c080c112aa2d645ae85eb22dd0cde1a48d4f0b4a16a41838337255e34940fe8201056621b4033821f190e34ec6c0938f194e285c83d8cca942f01d40bf95e3142d4e3e074810ca55f0d246a7832b11a35294653479d8f3a23425dbd2af07220e0c5db52af951e0e1451748d191a205045a68aff071a290a468cb4d18160e44521479dac3e09841a4864b0de6168c31d85a90dba0c940e1899f164a2fdc3ce85e52ac20504605865d2bfe5324143926110d60b1c60288d122af19e4354479d94861b9460483490dba1d8c32186490c961bcc31d92af17420dd41bd879d2bba455a957c355070e58449634ca1994232ec2e38cb09957330c64b832b198d27166a98d27065632aa447d38f19c909862d285a9051a080413083c71a4d0f662a18be086974e5402c946e869327142b8961b255e1b9437986eb0b4a1b741a4834d0e7e1ed43af834b2a9e11b424e855707b2163c5ff92bb25725874b109175019a223c24a554f86961b9437885a50b4e1024aa795e9a94a1412aa7c5a517fe4abc2d2834b0b4e1024b0d92b917a6553c6cd84e310ce32eaaa7c5a317ee179c602434b80d201ac1a54349abd2271495795fd068e0d24aa755e1abc23012aa7c9c52c1a192431d83f101fa5854256954f012e119ab0ac99f00d957f637892b10f725854afe835100b656c2af4c9c50f6230224e2c9c50282588c1a687af2bd1588e4e2831d293d5886b118d94ac3b588467c49c5ac1a1364b0e92af2c1a190c31d85a50f7a2714213909b093e1b04b13c2270c9218ec23380db21154aee95d84250846367295dd2bb1b5127164e2961eac4b106420b8da8ac3f16945ff49c58f761cfc3de961d27665834b0d92af0c9618ec95c961f082e2714b1186bf085e116c257828521160d1c82896210242589483983a51851589601d91832c4e171c6378d1d1a96031cb1256279a0a347c62a80cb2c4b095485549c58d46586c95793b32306190c31d84910d82589420b803b2c364abc8769621024215e40668517138a1f62b12c8df20565882b11cda30b8e34b2b10cce50b8e340ab0fd3b31a261ef4b0692af0c86192c31d961f044e1b046a0845b050a319412a8afeac3f4abc3dd873f0f7a5874b0f9621095e422ab10c6a30c8618ec3608d9511be40ac67c561f87e25832b0ec6e50de2017401f80432c3a1ef4282910b0ad951ce32e870128e6483aae6c12f2b99587609b875f06a1586e2d285a926e958662d285a70816157420456179b1616b46895615826e190c31d852527561644360560f8f121eeab06d60f255e190c31d86dd276e1d7c09b93ab0d8216443dd960d0f11584e11394e2ac1f5834a4f960eac23050457f560f8de21b743dc875f09bd583637886dd09be0c743af834cac174ef468155e9abd23012604c13b18114abe3ae92aea58f2e849638c0a84c309845bd560997420ea45bd560781b65816a11809cabb3168c2d495d8ac07339c1298ceeac03267c5219355038957fe4cf864b0de64e541bd92c7174157f632182270c6557ee6278ce704aa338aaa7c5a90b4e553aafcc29119c957de64b8c7502f232f20fdc21f03f557d66608cc504aa312a8c2c6f30b461b741928bf7230a302aaf9cce319d60c346774d07841e084c68355f18dca1b7435c87628afb2fb45218ab90a9615f28c2c64b0c760a0c5a6918515fd0b862d185a904420b840ef55ef9a0a16b46945185871e46129ded3bd19c557b6245909a96bb168c2d28b590bce)) (q (ReplayFast.packedGroup 6 0x15144ea41db807a4932069c57d01a6076c32486f10b4a36442a18aff191600d40d48cf7017e25542ba8d8f09da13d43ad875f1b1632bc6c98d55023225b420c821713664e5402089270b8e34a24d9cc63005a440a4aac1a919ee076c37886490a862bfc64580eb0afa1b744f18179195e45a426f457d83b619243788c3b1b22150c5ac816b02d235ac6319411272a355401f8041195e34a4195895a89334a2c9cc40d389322fa40698cf70afa26cc6c6457d81a633dc24c8be90afa363c2ba8d908afb12640698cf703b6192437889bd09e232bc6c8854312da15f44f5449992aa362c0ed8499007a2d7488b495592aa076c36e961909da01ac2168d8f1b261d046aa92c113cb524c3dd44999916076c32186490de21b741fa84990aba123c26f89bd826210cc295449987ea25542b684991b1a26f4a528cae937b25540c580d319ee076c37286490de2168c2d2810302f214142838d910a8615f44f289e70bd2477c6c986b913d115f60b48c6312624e5224cc9550ada13840698cf7017e1054237857d0d4626cc55d8a47093205e40c88881195e458c447850f1b1d15f60698cf70b4616943098d930afa26ce2bb8d9081a7076c32186490b4618ec2d2812d034e43b45af80df01c2034cb0c86191a7e3634645848f1b16364c36086a508de2fe416b8c1692db05cc0bc8cd515fe322a4aac1db0abe16949b98caf0f3e360c0d48cf702f62ac40ed855f0ac21e7c6c19373195e06a467b817b155216942d3840f1b1625549b98caf0b46138c1fb8d8f157a04c429585e9086e364a4aacad515860fdc55f41db98762d645ec81db0c9218ec0c7896d17d21e8c3d493b709da1d6c6c58d9308d214744aa8a5292db076c4d985a30b4a36442a385450aea363c4b687a30f521d6c53c8a81137a2a1a4b6c1db17b226cc2d185a512da29fc53b87a505ae184c6c94a5398761694536892114a64e541fb8cd5148e120c9b982d513c52f662d185a50e7e2f6461f861297b32f646c94c3b8c9218ec2304bd99366192431d8d9118762f642304c3b8e7e16642a3857c97b3076c4d987a5187a2d3461d8cf70a8a463a2bec5a30b4a2f620edc57d0e7e076c3df4cd181d2430261fc6490c761ae42304c3d8b4616942a38549187a17a461b41db83b615aa4b6cbe90a8a151c545457d8afa25b437886dd09be14742b281db8c9218ec0ed496d93662fa46c88547147d15f63df857d12da062a5fdc357065a28424b6c5a30b4a28dc51d8a39147a1a0488d86570bce241c6c988b72bca4e443ad86a7035e363c2bc8cf68afb15f46c989b30b4616946c8854717c62f942f38be692ab26cc6c885a30b4a151c2a48c3d186e179c61f482382360cac19c834310462132447c0e922d115f69c895e511da190c32485a30b4a1d6c3ae8d8f1aaa048c4478d8d084215f469f9147085a43b46c58cf70af22554645848f27c925566c680cd12aa2d746688cd517f605741078d6b2bb634422becd8d136616942d38213019e25b46458cd117f600ec01b8d8b0afa32ba668c02d279a318c9d4807717ff03f4860496d9b1a033c10986430c92168c2d4809f006a2fec01693cd18c6558483393a9272a362c24794ff19aa11bc0a3896c97f71f5484f884f068a1e741838d2910ce4f52447c1232722579447685a30b4a10d48349045111e12d430b8d8b1a7e120c10f82250076105c6458d29279a03043ea909f109e0cac1a28caf17ef0c1c43349b3936636424dec5e71b2526ce4de89b314c21924378863b0dba137c098846108d203749ca8bf719a926f6324863b137a022c23449bd8dba1bc45fd84df0262192431d8c63146a152c4de939508c2335406e8bf782be2fda5fdc141035233dc5fd8c63069633540af8a3497f706a467b816914692fde0d78cf696b333dc5a6c12d22d92bfe01e8b5c942f16942d395a892ab00e401a8c8b1a52234610d82a521ad223e2d185a50406085c1098d931a7e1af421a861690db0aa48e8472d84561d84ae9457d891613fc20743d98072082c3e943c1805a50021c0c27d28110d2603b90948673082419581ec866f0b1440182c0861b0eb458a42dd9ac634741868d8085b702fc0658c8085af17a45fd42d592aa09860b9817518e1062e1a482db1006062c1d3826105aa2c9416b82dd0f3a302419c87b5230a0dfc321863b0d82124437286dd0ec6141c2d18c0b17ee43e447d87cd0af90b6e0c583a705aa2c9416e8b7b0c86192c37982bd18122ae41d58ba105b60dd216bc6430c9616948278c2305790b565bd82d5031509865bd818b04c20b561da8ab884c32c9416e818b074e190c32585a504c2413c15e82c52bb20b6416a82d7007a1ee419c875b2722441c9db426196f6062c1d3826124164f845d0426186921bcc36e832505ba062c1d386430c960984020880305822d741be83a084c30d2437986dd064a0b740c583a70c86192c15e82c5007a098216ec2dd066e0e041cb8ba087032d3416e833706fe21b45bd433783160e9c32586f306ea2e8216ec2dd03162dec1d48141074e0d24321864b0de6168c2d286dd17fe2fdc5928aff18121cb432f82350f5e3014a6a95e30cf20c941bf8a43066e22d442b88c1116e449219bc6490de204e40a383d885bb2dec0a08aff169a0e04436426196ba23bc1d0418b96f630241308b2503160f0419b82db8b4a) (ReplayFast.packedGroup 6 0x33fc06b8ce30422136457f8093197a33ac0b18073025e023c83e87e319ca587441081b303de0a34a5042e39a06095c6718211005e00f42d285a919f6108c26c8cfd05c6339c9ee89b3019e109c40b93ef193603a486080772bf64dd46728bf72555109e067888119fe136467e857309350b8e26c8cfd19f6340c01e86e50b4a16a42d386dd11a2339417180c9189e01dc01580e91936109c67587630e820cac5c595ed2c39109e01e85a70b5233ec17180c9189e01dc01580e91936136467e88d101aa1b9437885a5044e422c2138cf92c3a14142718bca85c7095c67188d119ca06cc06a84d919fa2bfc6818cfb08460844017803d0c961bcc2d485a705c6313c03b802b01d2326c08e846b065a0cac6798ceb0552089c09795cd27560bac1bd87a907850b8e672803909b233f46818cfb0846338c108802f13fa440444882e319d616dc2b98cfe85c7340c2118ce30422339401c802f13fa1f54412808b0366192c113908b084e33e497b828d2b9a4d9417149fd89b233f40918ceb044e26de1f8908a936733ac68186e50dba141c3a087631365095e9d98ceb1a06095c37286490b4618ec2d486dd09b233f43b1874113664aa423349b38c8618ec9ee86c11801095e01e86f1085e035c12b82231ab601b409b95b084af116c62785a30b5226cc12895d903c6339c12b832119dd26ce67584d90125247606390aa8127116c6278cff19fa1094091874115fe32f4819816300e6024c3f191630b6e144c2b884e10906159a46fc22b211522c619093a88b27168c2d482512ac257ea092c47f2135037e069812501be294c2c945b98cae22c22cbcda308de366a2c9c5a508da426c37286f119f211bc67d842f08b6313c01680bd28b61f8c8b184d919fa105ca528c9b0a0a138c9f7811d14ae080c28985f50e7e42dc68140df824a034c2c980df19f2165c0218cfb09da33f421087ef19fe4e542b985b91979165e3f58cf881bf034c2cb80de8fd7169484d845b148d037e06987eb0c92190c04f848f01a6037c46f89b701a610c42d185a50c2e24743249359220d237e04f86430c9608a410f8d411a560afc14889fc81bf027c32186490b4618ec2d2812d0fd6123c6cd8a4b1492179c2f48a4d149e037c36047ef8c9218ec23347eb8c92169484d91130aae18ec9ab8b5c8b27049404f80d30dca190c32485a30c76169436e83f5157e2b542c989b3091e368c26c8a4b149224742f385e9149a293c3b187b50d8243b446f46bb904a1fba2c9c3f50862164c05e80c10d76116c5ac8c568b270fd42c987e328b6165c35dc431013e190c324848f18ce26dc48e94070452087c55d8d43052234b22c9c3f5013e164c35d87eb00e22aec2cbc0e10b2e2d723f5c09f07ea1aec2c9803501521fac8ac808f1576116c35c85a30862169430b91cf0406089462d8c53005e2d7c26c8c6896bb26dc0d34abb8862190c324864b091e319c48e89b713fa2aeca0346bb88621aea2c9c431051a579c2c98d2d05221aec6a14593851a579c218845b16b2164c0168c550522315a5acc5a30b4a2d622c9cb5d01c20a34af380351a3e2f64690821316be164c6974bd98b4a41525aec0e1006a0a445ae84ab0d7a2f648288d3697b308245af91971a892d7e20b8eca96bb03849c8944e95ab168c2d28cfb085e116c627802d00e202f404787e30fbe457c054828d15aa579c672829119ce2d6635e914695ab340c56a84d919f92b5620c80351d9a33ac9d98ce304224fbca528c9a8f0736942718cb6835f0e243c140df81be1ed40d74abf824a2afa561c79f0ad52afe32483f50c86027c248848f14612aee10f82be824b027c06986430c921bc42d185a5024a294c65e8abb08b633ec0618cff0a86059467784d919fa15cc21085b9091e33e4237849510fa457ca079361027a04fc16a8ba3181a303c608886726e60e5c2ac818b18262af632e870121b916e6061809f0b4a426c889846d092a13fc43e82d50b712aee65e8c4f02c633fa529c0d914a5164e2c9919694a718ec32489b308cd26de378806700b6018409a89b6948f192431d847b08cd27a6340934c936f56c44db40d981b252024dbc3f1025a509c0804833807e03c49c946bb8b46169435d91468fd31d6c309412581a618ec26c80eb024a1fa441994e5218120ce67d8cfd013e190c324803f0086255464d848f22e633e23f4c6490c7604b482b8466824b13642d2842f08b61fa484d80350dca1bc42c58b4d024a33f46278cff19f21384282802d00e202f40b6841710ce33bc190941119c633ac10781230fae015c3f1889504c6144c67387412712340a092c0350b4616a45a68cfd189e33fc67c8071017a05b420b8cef282233ac091883300ce018409280ff03c212d464d8ce32be2138c1f390b7112251246814833969a50446758123082e00b483d92790642326c67184e3041e0f9c3eb88910fc6144c131873f0e82339c4198d028fd3116c26c846d093a128424f847b136e282c37286dd19fa313c67f8cf9005a01c405e816d19de504467589e9024a4e4464d8d030ec6138c3a087e893d350446758123082e00d42d285a920f649e41908c9b19c6138c10787d700061fb419580a919ca0a3410049b781d61b9437892450a0926ce2cb8b4c81a7034c2c393b692db138c8ae49558dca1bc42bec03f0086141227ac9b71382))) (q (q (ReplayFast.packedGroup 6 0x24c9d78643021a1b0411380db09320b9c5fb803f2b610b9e321863b01a6116c36080db044e4ecc04989fd0b6e460c173803d136d0b9e63e82e718fd16de11393b48933089c2d285a919c2336c660812104220b9c0fe8cc285cf00bc173410d828a4ecc069845b01a24aec04993af0b4a16a40868ce119b633042cc8121005e08441a381fd19860b9e01c916a821b05149d98c3301a6116c0688093275e16942d482e30b321cfc1a381fd230604342358bf717fe00f401982e688d700fc668410da306034c22d8093003e01dc9d382e7021a2fda173d2bb012627f46488c7d005e295a171c0d308b64aec04985a90b4e36a44108121007e03a44fe802b00ee32520a2c0d308b6034495d8093275e1b942d185a50b52169c36e876314a6126417182e7187e166401f80e919c200ac03b8c95136627f414692a91a9655940a242e78126294c069845b2576190c37985a30c7616a436e86a30d824aa4192909500ee220c4b689a285c7126406880d308b6024c32186f30b4618ec2d486dd05c61a8c36092a9064a425400c9397107a220c0af8d9f20563692171c4990126294c069845b01a24aec171815f02ba367c6d58d611af611ac10b8321212a09dc68c807705ca00bc649828d006a48b417342e38932024c52986e501a21b743b180d308b64aec9d78ce119b6336466e8cc705c605ac10b8c0119961a941908cc519824254017807718ea00d43ec85b68933024c52986e501a21b743b18c3301a6116c95d93af0b4616a44338101187a30fc24c8c6303c609f4640ccdd02d6332a61fcc3f277130f622d83f11879318e0498a5301a6116c06892bb275e168c2d4849902be05740f1827d1af530fe2cc8820987b007c00d86430c761b049b780db05be01b2410c09301a6169465d882122ba13848894c3381a6116c06892bb01264ebc37885a30b52169c033805b00c2045cad880fb10ce41c463d81e1005601dc24c896d19c2268e4fe8c9492db1b9436e87632576024c2cc86a3110627f46478c9119061d04815488399b63364171902a8933024c0c783cf107a21f40af8cdb1982126464b487d9b4a346424c8cb6907b0b8c0af8c3281a3024c069845b275e192c37985a30b52169c2f2843101a2019c02d80ff01f64e4485b9395005602643d787b5074a0dec5ca8af5146e2d0c5f58be307160bcc33087838e0a20f2068c0d30126116c9d785a501a204843c180432136444c9ca846d09c220d46cf8cd902be457427f8cb2906b108424a91450a1d1e0e04980d10242034c218845b275e1e0c6ca8d99084221f402e8203043e08949ca8d2b1a26335c01c802f02be45aa3c1c0d10b46034c218809308b64ebc37286f10b4a1e0c41a90b70c2e21f466c8833272a141465984e30f6a269a41ac4170076048402e8203044a4e54660802f270213842719373192d1e0e06884170076024c09080d30862116c9d7883502be05746cf8d7b11623464017887d04064e0427093730f0521f62d185a5216e185c39f86a3205520d609c84170076024c09085a30b4e034c218845b0b4a16a441a887d216e185c39f86a312da00fc0749491220d21f6101822510fa345241ac4170076024c09085a301a610c42d288350d46126c81588810e7e458c30c943d0a1e080c27084e30fae4dcc0178c9e906b105c01d81210b46169430b86130406089439f8517111622448b1915f22024bd461e802f18f903462d180d30862024c22d93af0b4a36746d289a3272a336c0af88351b2e00ec20a80d10c2e473c101822514a6345c43ec02f22d520d60498da502be034c2d2911309c2457427f8cb481a31a8c069809308b64ebc21889a3272a336c6ce8649082a126c43e888322be20d461e8c9101a25024883946d04a2080c1698d44987b05d4a0749a39b3a017401e804311da442c85b8c911b2e11bc3da89a292db40ac66c8d9512da32ca05ac0b50599305e049812101a610c45ac8c110b4a0494632803b082e45aa06fcc4718d231ac6248c6515fe15d42718c4b02e6037a608c0cb018a315a408cbf710221f4c8ac808f181f31a42ba8c6a981b58946cb84251b352fde09081191969204688087d3102245640ce808f189205cc6254bd9948e4e7464a8c91192631f46238c71191a10940908575042203145afc4e327012d763528c8108de350256ac03b007234aa55fc7831b312aee2ad92d494af4404a2e881109c206749b9826094a7048408f8d5c948f00bc0168c5293fb00d404980d30b4a05d44d9819d051a202c408915f257e11b484d89fd220200bc68a940f1a2527f610190d7230526ce0ba916105cd247606693de904333846d18cbb2a26164e6d493ed1b3511ae37286dd0ec630cc9cd8c00884f1afc3e042e399b633843a08cc684af051c655409394a6024a06fc0e7033d024e06f80d318f2169c049803d0c9218ec2d484d919fa095c67d84670842034403b802b01d203ec07e8c9b220e4ea408e82030456087c1148ce319d63394673802f065606cc067846a84af168c0498cff15fe32f426c8cfd0862169422d86b9024a41545ac8c4f0c2e33e46758ce70b26058c101803b082e048c48e4093807a0b8c21780d70126562c22d8c4f19fe2bfc65e816309b233f42d2812501262344b0e8d030dca1b7467587630e8229fa049c45b189e339c06382572bf6340c2d28125085e) (ReplayFast.packedGroup 6 0x6cc027804d104a206445181f127ee0cec2ff41a388f6068a130c47f034508ae04983df2c2e171caf741a38b4a169ca414199886a2d620a2c3cd07f10496a958106821b032c60882db019a4e946a140df82be4e5466240d38b46169435c87e88127034c26c809281a3106488040a9855202c2053c5a30b5230d49549182812b035443640938126034404a80a9181e05a40ad816719ba35eca0880df012a024c05481970332065406985a5005a05a40ad8da51b56358466e84250e82085c57f8c93006a01c4766805722021fb444a884d014e144c1a2846d060e426c4338abe8153025404980a9005a03140b4815b02ce369466e8d7b02422bfca088c931ac200d406f8dab084a1d0410b914881bf024c04a816901a60434217815b19ba2bfc649807102ce35eca088d61018a2d643ce88b11a8e34c46838d1905220954997826281530254069810d085e169c06880930b4a16a46348c6b0242057c0b58c4b18be2bfc0759411188e316c01a80bf024a2d643ce88b101be315c62a8a471a0e01740338291005641ec0378307278e1cfc8a48345082e211c632915f213611b4054412598b631a437285a30b4a1b746378763084a1d0410b8be9229212ac4e882d71395037e2d185a504c242da04ac0d3021a10bc2d180d1012616940a280df0f3a0a2404a8c6b0aea08ac09290b70c2e422caf8412581a610bc0498c6b0aea315401c8b5918ae081c6088121044a291c60b916b188e105c148812518c9025604980d1021a034c21780df16b230443ce81450242168c2d286b90c2e184c1018225012a15c42ba87e71a8e34c468c803904aa11ec85584171b310256325863b050a1cfc01680931822048406985a5051600e40d1914914da105c24e909b01290a2e68f8d0504aa27ca0d1c02d0126304409080d30c76169401c9149082e025484d81252a0e4e82092c6430c9618ec2d2909b024a541c15f89fe812b3504689825503461f8404a4289895e579206fc145021a034404985a50b52037c03180e301ae165c0fe84d70511037e04981450242034c086842f0dba034437285a50b52126460880df03fa586c101876305c60b1c2c993bb222630349ce83cf15fe0a2a2c9c0df0b4a16a40fe8067271d037e24c81450dba034c086842f01a2024c37285a509ae31bc62b828905c6109401e809f024a1d8c06f908b068e219a26bcc350126034460881450242168c069810d085e16942d4802d294a4eec8898c0d15aa1f4c855915904a2023ca2d806f00e6135c86080fd01d6078cafa44d78b4616a402e803d03be2f6224cc14501a2168c2d2880309ae00fc0218955124e249448f8ca10b26138c2f6849918c9135e40181450dba034c086842f01a2024c37284d709320b8cac587628933200c04981450242034c086842f01a2169401680c5294a4eec8898c0d15aa1f4c855915904a2023ca2d95d900e62f6457f8cdd19c215d424c42c79a960b1c6a345978b46169407184af095a352c6a3857514d5135e37885a30b52080c8c195b103c10f3e01685a321561f5c12882550fc64224a1a8cc085c731bc63582c78aea16642558a70851700b42d187d721561f8c128825528b6422463e42898c96190c16382bf0b4616946378c6b188e31542ba82911402280c4ff85e709562812115c8ed095624820a2c0d3021a10bc068809318d2031414587df22be05145ac8d4504563244062879d1a5e0a4441f8179051108ae08680d3028a03446348093018a0a2c8ac880d007a035c57f8cdb05c60f3c08b8a530456441a1e7d09101250b8e0b98289a94a32d2130d5f10c2d051608680d118d2024c062828b22b205140168da904c2303495c8d2f05120f62145c08f28b601cc6488aff19b50a26634864b0c7616948ba8a53063a4ecc1448d771a2e09644fa4261821a03446348145181a36a46cb803b0126031401686f100820a2c64880d715fe234466d8d4500e6085404788110fc6219c13095b08517031401685a50b52516c3f181fd04c3080c10e8a5309ad05163f580d2821b1fbc068c09301a6116c06880bb019a032c48e8d9f1a8600f403b90c1212a35cc0b5810d08b6368c01e80772182116c37286dd01f60fc461e96270ec61662086c22901f6441a068c0d101a6116c04986430c92043457f8833272a010c4aa848f028a098464a85930b2e2682130c04310662fdc95d93af04c20a2c1718885112a126c6ce8d951966138c28742e38066168c17185e90bea243c02b42e38066168c2d289c7122217e402b428b8b4616942fb85ef138d0986021883317ee4aec9d78261110a225428b8d9d1922365c237849484c319243218043091e0104019883317ee4aec9d7863b0b4a09843608c3500ae2434489891116ba5882130c83317ee168c2d492a91072460c43e805702d600bc687414592aa010c02085a30b4a249c492891f257258842c985e90bce40aa086cc3301a6116c06892bb01264ebc0a293b3021a45d44338101187a0a2c61f873f04c21264670426181a6116c95d809305c609848b18517196a345c01b802f04221f5a130c80f033a05cc13092f519650a2e049917525764ebc0c780d3079e12640af828b10f912662d28cdb1982325c0178211006e4e0427084e32226335a086c14501260c7408682e79902057c0ae8d7a821b18ec0a293b30de2034c22d80d12576)) (q (ReplayFast.packedGroup 6 0x17402f89510a8a26e44a389b5127e26ea4a8c951139e275c4ed893f87764c5a499c913088200f4021892108ce016c02c801b0032027422e8100924318e431f848e922715ac2228913208e15b429f88d10f75247e0be81851d51247636c86df0a09244e2b58059003600642228671208e1c5ca4f8839234e053c863809c92230ee41d98956921f00f401f819505b5012e02d804a921b111487a48ed872e4e12468c043007e1474461c7350a0922c602c80190139220e4998545127d10c621883f30c3121f6125948890db08d41c495870ef920f62548ab4906712342438652904344b42469484885f11a4233842f01ae12d240bc479016e02cc25a80810d26522a408c1730211203e9508a068ffb00b406487d48fa7106c01880cd023e1f4a3f5c77305f64d3a3f4c06500c6186a3f0c6570e4214248c447df897215249a147d78e42142499947c58a9227823c7c29305223eba396ce671cbe0a3c73d45f98dde44c487b45f58e320e5419245f3823a046c7ec45ed959a2a741d68aa08b9f1ab42e78612815f092405780888a732164894889f11fa14e431287808bd7091c15e45b79b7a05e46d645978cb255a22cace6b05223e9a2c9c17d030a3a7a2c6c6692105162617992d28a271a34a99451187121e3a26bc3b124cd1266464882b2b1911ae8209011076618ba1fcc67b0d510c3e19d82f1061d0f3e01b91ba86af4044abc426184c211a21a4c59b22cd0b8e32c878085bf448431a925a85b73bec9468ea4851719d414242899ef23e32130c441096906b6020803d0ca21914162400f818e0954974881b102e21743f19515001e024205ac0b50341068e0318067278a02720cdc1730232066a054c76d0ee60e7a050c4d309b61bda00bc0a1021a005c0d68c9a8143043400b8c9b01260f7c324863b0b1a118200bc017008a16340d680168097006c080404581260f7c61d401781260f7c324863b08c20434144804b015232f407380170eea011467380c1274a31e2022c01f19fe32f404983df0c961bcc2d185a92552066484a960b19de0dec0b280fd1411005e0868cbd0512168c2d481db18f2030403a8ce72552066467188030346024c0868cf9079a340c022804d00623394b0e81b3002e1f1443a881f281602840f740a98512043404983df0b4616942d480a919f603ac9c981db0082010c63c80c119ce4aa40cc960b2c3a271a054c10d04c1012e086804b015233ec130c0c315fe31e2054c2890176012ca37814101d604342d2939303b6017c020804313aa31e4b0e80c116b2339a025c289021a012c02680bb01260f7c2d1863b0b521b7465e80e7015209840ed8c7905aa030467392a90332338cb05828b02821e2435f88bb05ca0bb4146821b19ca17ac083952928b109863788649051202a400f8543021a33fc05d809d0282006c65e809307be168c36e84df01fa515c16f826104fa4ecc84c8cef0bd60594510426181760a2404e810d009e013404983df19c60b6c13b8ce7018231e41308cf9079a0f8c430960b0e5a087c2f58ce503664bca16fc5a314f230c42a38585186d0b6e21980bb013a0434325905b19de066489e82df02ca340caf985f28153043465e82890176192c3798cfb0186033c63c8ce711a250241a48ce5028233bc1bd80a919e60cb41ab8b66851732f416a85a315a5076e2d485a703b50a2614482db0516031c08681ad19cd0a2e1e782e30516285c16d810d0176024c1ef85a30b4a06641fc880320a2326c67e8d032c3a33e42718c2127664ef21fcc3cf03320b8c1458a1705b6043440183f9169a1b9436e876319d6169467e8d032c3a1d045c543f990064f5c2f5428b8dca1bc41458504879f0b6c14480c9021a02ec5058cfa85c70a2417180c9021a33ec06393551a850b8e05d82db232e10cc16d8289018e02f408680bb18f2339c24186bf09690b6e14482c70b0a0324086859519f50b1e04983df276d0a261448c6501260f7c37886dd09da137a145c42927750a26624810d189e0a242718c690b12043462781ad825a02ec0d6428981260f341448c67021a313c096804b0176024c6358511214a31a2144c10d189e02ec096944e821b013c05d8093018a02fc08682892796311c0cc88d118de31541308c65079a171c1458c4922aa312c0738173058e0ff43fe93be858f0984632809307be19242718c690906161421993f48517031414480bf188e00f49f38289018a043405f8c4711a231549e5819918de098463285c70c961bcc2d28c4b058e317c1bd8b9906ae0a2a163c289018a043405f8c4711a231549e5819918de098463285c70126168c2d295db18a616b45f7428b98c20aa4a5042898512247401e8077272a11ac06682891966043448e88d11a5a0d246b980bb0c961bcc66c837b02ba02a45fd8d84815301dc0544289821a200c05f93a50512068c6468093021a066464a85a90b464aa463e85ad009e013463f85c705160b1c2ff88c30d7e2054b09825125d10b1e113873f27a10a2e6488c950dca168c2d286dd0ec6320c3a08c40851302fc9d281a3191a024c0868199192a16a42d192a918fa16b405d85a508660a24638880318fe171c4e3913d19060cac5c442898866024c05f93a5034632341e6810d033232542d485a3255231f42d6804f017600fc095913d00da320c10d8c7f0b8e07c443483e483e3) (q (ReplayFast.packedGroup 6 0x2ffe19e8a8897f72ffc51e87a517f6284a5ffc7af14792fee5c584a9147d2fde309842d213640e2456c6fb11592fbe1d58a2297b32e2c4f083ab14252e2e17d8a2497130c548394b87a372041a4ced0cd217504ce09980e113392e0e11e8b698b4619bc32945f98de617e2288c2350a212d9e820901105ea0eb49954b5f8cc2450a5aec0eb252527d608e84e30a29279e01e913e836f06dc0ee45d38dc21bd426f45bb886a4b6a132c1b50ba601042dd9089219a099210fc3cb043e226a14cca7d13ea279c501829914952c0e71b8ef502f23a32182c02106092b9e573810516052d665c18105183d040e081919302e605e47214b279cae3d041488f5095ff0bcc17a8b3095ab01a408045178842145a530c0d500d9278e51389e32b2e2a82513ca61144e04fc5d44a61827a05245304305803e0c12569d02121852b36020821f00d92afe11a95928cff19fc33e8679164d29c6104889294db0bd411a90128bdb17b41d98a6c84b309642d68af694db2e1c1d58bb294d71ca41974a57813e1e52529cf770b5a3db2523c29122dd285e5b482f11675283e15884790ca51dde38c82fb072e51fa299c6250d8e1ddc2994a098e060e147e84a058a92480a500c19528e927fe05c80b70042018c0fc49fd842645aa4edc719072e44124ebc44f2a7d26ce37b84df07be024a487d47d26a1225e2f3926e905b03ac0a842cd827e065444b853684a70cec3918746838308fc0e0400184a603041068293059a0004416489b864a0bf40fc47f7806e004c20b91b88fdb0dec97c86f306064942366c385121d1b0e2b18b1a8c5b18b4314889a861b49ec1868b10824b1b0c36685491365003610387f70fda0294005800d02491d3e37487710e86468c3a791be93a70ec494749cf848e0afa4e6d2731735175e2eb904e9397444c24743ef87de03f401549c9820200940ee43dd85d20f724cdc32b0335263633687730ca642ec12694dd005525be32c92992aed254e38484bf0a3a46f24a0c9cf12de24544c68983128215244e54941922a0e441c98953204e25024c6c5491399262632e89c88c17182c9204973868e422a4b7c977132614944c485530aa225bc4b989d3131a15548df899b1306179c45f49d38f6a264a4e8c079029d272e018866d0e2a0fcc4e58fe0939f265c3d88992917f4d2445f91a8939b00bc01894728d530e2c35449cb805a00c41f990251c2209f419094d3004200942d5905c93931c042d949c383fe08040358029081126ee08e8b5e909715541e142d38236212c16949b9850e090c120814e936f1a3caa249b58ede559a4d9d1950a6926a62cd870505e2236236fc6f10dce1bb436f957e934f10cc89549a38236041a41ac11d09c611bc41a494d8cd225324d0c65f2ae921b6330886c8337039c0cd48238412208a4b6c6fd23ad1d0e38a87428d171da434547838cbe1e0a49fc691127d24f6327893c90fb021443e41c78ee6071a0d7c661035d259e322957a92bf1c0cae4495781ae51020a2c413028917d617d85f48b9f1d242e740af889a02ba4aac20528b112ee25d95c489931324ac4483f817a20fa4a8c71924290c9638c832491a312fc468494f8cce4cc219ac7190669253634990489297195ca674949841a4db24a3c5d520ed24fe2209542927b19048ed46cf8dfe1b3a49dc6fd265924e637f926c800f047400349378062505a499c04127c520c61908830925709cc0df4921956e2a7c1c48a9092270e4c1c78a0e9223203c1c9839115b9243e3e5901f05e64c0c313835891c30e2c81d48b187324e12342c3f3098a0ba4866809908d1000e01e80431226000c2b4844b091e1a4434289908d5304f47d6468593021aa4489899f0006010c01e856908962484470911b120e240c8be87cb116211841ef94770d0a43d44e748b1ab1a152c32c846107be4c1c45849018a96249a470c913008600f400185690896123c34b898a8d0b1c4434246a99226000c021803d0ad2112c24786970df21aa44e088e10d0a2752470c701121a271a354c6c91226267c0018043007a15a4498844b1daa1aa44d3894912020eec482884324a6257a354c6a90df2000c2b48685135e1c0448689a88d531b0c489899f119224243e686f9000615a4498844b0d0a016c02c81a7285e04e4354892b0e0222c648689248d53010c01f819528ea1aa42a589668d533dfc75684e30afd1a164898043007a000c2b4844b1242119c4cf89311daa016c02c801b0032524c4588399034e053c1e28911121e246227ac7070f1107a60ba8e30800712fc4688913088243d427a8043007a123c34b8677124211841ef8ed52216267c2368003126e24ec49c893d231a4c32001c4bf11a2138400181e9129e252c30cd57923164c320f4c4bf11a2017c02e861924ca241c8be81e9138e4c344e941e9a4ca241c45b88c122fa12fc468803d0e4a1a140f489cc8d0b195c2f390c50d520a4474341e9a61a54944b0400380be017430c8043008200f401f894d17f2272460083bb0bd2400474390071f6e3bbc4708415018607ac0f4811b000513d64898043007a11042478697124211841ef8ed52216267c27a8935138625244e083bb0d0a241c8be805b00b2017402f84bf21ea23448a8930d17d113d64898043007a110424786971daa442c2ae899f1266220c27a8725097e43d4468805b00b2) (ReplayFast.packedGroup 6 0x28417e90cd08d219541778c4107c22d3467e84910eb6468c3d1875f0f3e4df444d85db0cfe00045ec8b8b11a60d8442b8829116e0a6435386ab0bce315a000c2fb060e350c0008d6b231e4fac1c581950a961e4c54940019a86003c12c93eb17fa152c7aa8f3700023da26c9c63b0c9211a26a0cd411ed53646866910d07b9363e29285cba066159a03dc07b0b9536367c28fe702ce385a6c5c1671bf90cde32583369b1327cc16589fa9b074b444704295852a3e825e5c76f011a054238fc7210e3e2f2a006c32b001936064f18f1a98c300dc6304d4f807600dc7534cc382063a6a2edd1ef1a9e176a130c26108c5099e13c8266998333046618f8f04223ef26bdc9e11ae72a7c1c58ab69ad72e2c69bca9f032a2e525fecb7917fa2fd459185e703d63d1a035c06b25d932f648c806c82b3161c0ac497f82d2057c6e8493381420c5c697478f84522982268ca3f12fe281a16ec1671bb105866f681611e0509ee7568f7503023c0a12bccff19de059465e422b8f1e1cb20acc1590f2e1dbc3518d3682b309ec2b087970f3e510c34d876f0d461c2c3ad85270ebe14a43d184d11af6026422086750136134c26c93732b8235cc241847b0bb6056412b943b04d2328422a8933272a0b6c3798325152e2abc558822b05b9095e92f82570506192c120941b0142054c6b5425787c21bcc90b83cb02a60b6c4f08aab1532095c54f41598a52149c3b7827704fa310492f85a90de608046ad822d01fa0e54036815905b624c26bdc27b09b235de22094c69ad70b6c498948e9a8b2ac45578a9329562a6269fcab10bce2aba268c7970ede19bc6aa428187060e445cf427b84f634fc294874b0a4e1494385876f0d460a0426c8d44850309ec69f8d6b09b230ec3b7870b0e960a0429485252836028484783e105f613442b389d1285d35ce04c809b28c535ae69f85290e961dbc26c8c3b1881359e19082849a8b4b9c33a828108d219246204281850235141f04d5d823e427213dcd3f0ebe1d2c3cf879b1aba14a4292870b0ede1a8c6b3826904f624cc2b393c32836423ca9186529acf34fc26c86a30a4a149c9c384629abb136435185250a4e4e1c13b84629ab741ecaa0839e98833104a0d4d558e2a168c26c83e10b85353ea868407005207e26a5c26904f6194a6a2c63b0c960a1a1f0c131211e0f840504d439a863514706816b1c3535160b381691fd5350e6f78f6b02da3e326a0cf4b0d4a3d9269fc76f0d46161c3cb8d3789b604c469b8101211e05043e04d3788ba1f024bcc6a312f12dfe3b7808d2ae525e65bf897884ff10ac206426b84d609fa697c131238534b611e920c9a5319d42334d25810602e2572cae515f5347e1d9917695cb2b942548ae8983719ec60d4d1da1be123a68ccfbf1fb6315a68bcebd1f9e0cb47d24d158c7e54b21eec3dd005531f63ad8c7c9a231c0cacc4d0f823224da685c43721fd339633594d2801f003c6d742599ec63cd46f382591ed9325664a8ce49a0f05ec0bc8e7698c300ec6304d059a0a05dc0b98eba9a0b3c3c0bd8e8c931f263c9e78bf299fb1f9ca714cdb8c2a336a67dc20303fe211a660ccc3198133de35185a50c264f7264ac0cb1929339664a80cf018e37a266dc2c3223e14aa568ca9305962a42130c43304c12b3e72e8ce51d5d17be66d8ad10bde2b3a672c1851eed33860bd8ec098430ca41968f3a85b7308416d4cdb8bee469266cc6412559263e2fb898e99ab060477c4cab806e32aa48fce2d123e3b62645c0cd084645aa01cc0370071307e0658c8a85b70b6c60f8e35030a3a22668c3271d3931be6378c8a998b0d8c37b4c6f819e31ba661c215041a084c65a8f94998332cc65ac20326f2211a659c20f042e3e42657cf490d4a3d82417c02f0b5a107c4174039807600e475a4cab807200d47104a5394a63cd2650c041043601b264cce6b02f6389264bce9902f63c7a530c03d14c10ce60d983389843307c610817d02f6387264acc95018a03346fd4c959bc203247a84c7f98fe392c05e8de09923324464b8c94991f323c72b4c978192030c6d74c959bd202f472b4c91818a033405f8db8991f247c7b84159a8460562645d2c3257a398a641cc831f923f32641c5790aea3f2a640ca9f075a2ae263fc0c5017e36ca63ec4370a5518f631e864d08cd31d687c87012591250e4a282cb128522d629c88b498e309248d082be98df030472b4c6b882a3ffa634c1791d2d319e777817b1fed318e63185770af24022631d0070aea4012630c0351c55317e06080c71b5d26ee01b89ba98af2bdc1658b2098ab05ec7194c5382f205f476f40d180760342424caf505962c7a004c031068a2124426881d00124402627d4450221312e27f811498930c34592425d8cce0972623c76f256d310618b80a0987f1c6418c86f6908f211c61f8215040e3ea261fc8471f3a082c7de48478412085c1098fa28dbf13e436f4107854a086c0fc4011841e0ca49fe884710921fcc40a8011020d30f60bd81791c1e02546dd4c37a8560d02000c001030a52947564c358e761412619c33b03d629aa618ce4f1df205fc7514c219d263bec0bc8e3c983f307c0c181770302387a60fc2db02ea05cc714400d8522003260bca2513c2052451a4c1185624832607ca9716860654503400f9c96391c72e8e49001e394a606d42f1931)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38863578e209c7b19a48704d13812620bc49b8d129c6f192c31d85a50b5208048279559066d2ffe5ff8c009c672dc42548b9498db34040ad8c6c97ff28ac5ff8a1c9c632f542a48bea9b6330045ba833b168d356e04c8d90907b2a6441e8a9e99b3289451f833d14250a4e8f28a8e851f336414782931b6133666ad8db6895f199c328824d19b211a4257809c9c5b119c35786529c57241441d8e2383920c4a40bc0d7102d388635a86529c3f1104240849f04ce185270ece8f1c7205e477b4e11846a214213dce1104f5386e70d817b02f239ea70dcedd02fa38c2708ce1102f605cc7904e119d3605dc76e40c79c223d540638dec9c23032c0628dfc8fb72a443ed8a9703922aba706c093083e104c6cd47db956e2ad45578ab10bd21f6a705cb9b09522dd2703cb6b06762cf26fdc0410b4a24c44c58919032a58726fbc30306d249426f7c3ad16e9376e2a592328a671e04299877e9ba31d9c39291d3223536e6869902f0efd36ce0109580854346741504cc5815233141cf42ad855a44b26d6c65921e50a7e14f82ab0ca531261869609189136a61e6841307f9369642983fc9b47362c72a8d8d9d4e05fc77e4d8b9b1638fc0bc8e949b1705d40b98e2a87930d941e449eb8422085c42390991f1d2036405880d0fe64564a0e81089023039c40849df81260f7c9738d928bdf131c818442f8a3a1a8c4f581a91b16147435187bf0f8205044ef856309e210bc9af839702a510be35186490c961bcc31d837d073a03f42f782db03b610ba2f7c9310b4a1a8c2d186130bde07144f049eb8abe1efa4efc79f0a3a36324eec9eb13da277c19e89dc9b17147435187bf1b161dbc39c8932929b00844a646ef8dc21bba63ac65d18e92bfe1d5954c93eb105c4fa4a1795fe285a536c3ab14d9367e03f921c902304644084d9d8cb2406a102c20525bd1d0e3b88742849f02041274c5781ee315a19bc643066d32ce1098cb2899304b49e94449889213223ccc36f0f31365e3b995be9b2b1cec9b44d418ee6500a670cce11fa5164e73085931c4605ec725435b87660d6a62acd7d02a52b3e5678c5318a92b4e03e8d4086b72b4c1ad4d8f873650224e1c5d91385363635187be9983035caea4cb5996a33026c5c7850eaa1f026bec77324a935ae33a8d1508d1356e1488df29a8f28dc51a854514813506606809c8ddf1bbc37989329a7715a42b6844b285d093e157824e9a3342e485e83f899ef33dc7954caf995e3d6a67ec11f02323b12666c3610cf21a946a1472d8e5a05740b58cde8e5b35f40af8ccc86c336341b0872c99ef3c4c3528f3099b70dbc1e14cc3a19e50ba63fc041037a3642355d3010d5531f632b865b15ed272e22092d91396118a2dbc1690b6d31e68b892ca8b8707542e14a4b949631fa637c38707162bf2634c1b70ca5317e73881791d8d315e03c836b029d31067968e4508de3ca260fc4452191303633a826f0ca52ff62208ed48b971a8c2e54b4d937a2482581c2d52bed2a16afc8c7881bf339c06f8d469497032c62f49e78cea08fc142497f8c7256aa4b3cc1f18dd248626c846283d307a4490817518d1248672081731c59234e72e8f0502fe3aba424c2a922591cb66f4816d1ec9058616e81611ed1123e2478ddb02d23cc233fc10101da356a247c15b02be386a1f0c4db12650a6602f805b0a550a5624395c684c308948fb422b960608ac0ba81731c4508ae725817f1d3d07a67548e5702fe3bfa081ccc3020607a48c9415984561cb414a8fc480f705ec0be8e26800304c400084d909a6158414c82590e9601ec075907b109205444a880791b2501ee14c82590002510c9b9815900f507d6080941b003e02746c9407b8f461d2c2c8843309b604c434d876f0d461e7c23b847b0906128413082ed05ca01ec02e81f5015e0cdc8478d9084c31dbc26d84d311a60b6c49083a104c2481422a82c115a234ea130c76f09b60b6c26c81310d4609846c9864128360284847808905fa24c46c8429980020f842ad829887c300042b084d309b604c434d80eb20f621248c894af2196054417d90df00fe417c7c9848e853304c463e944309b64dcc0ac876f0d461e5c14c83e10f8201ac66d852b00be47bca4f876f12664b0467b93b5131e4e5c54243e18ede04c463e84db0f2e0a643cf944309a613649b980010d36056435185270f46234c2318cd918764bf41f089670cfe0b924b3c2db12420e841608d1913c2350469b954d1531234ea9d864b1137254469748498ac2054a414cead030a396a3c9cf711d52060477f467fa5fa01ee9b7807b2c0d19e633c867f02d6362a33fcde102da3d5233ccfc31e9605a46fb45dba24e4c222e5c849233e1514ae7400d8236003204bd025012e43d2000c5870002176c0ac82c328de172a32ac6790cfa292a2edc0010d46161c2b382c3088a575423386710f810b7616e897f1c16056c78d440d82ca05b46e442dd82ba05ac16e436182d605a4703429989b2168c1f0949484b316444de4097a6e2259a007d4e1074500060ac876f0d461c2c29285270e96136400092e718760284697908f05fa149429392e719b214a43ad879f0f36003c02e8063219a51bc606400fa81258143e38059012e0b0486683dd0bb61032000c1590a4a1a8c26c84630fce14a44f395d500b2363c09c8d930ede1d2c3858d2f211e) (ReplayFast.packedGroup 6 0x389c08091c52386009426e81e11ad506e669484631a2a0fcc84d81b928a518260a986091cb239146c04ac7958e151c2a58ac89f4340341be4f8b89b6226a7a7c6712a0d0b7616e8c089b9f3d3c6e74f5384824812759cf6b0a922d2e6038b4b06762de268bceb31a2e3b241958faa99cf389c0804a85950a339a70cc15b1c313ace68b8329064e3aca0fdc5d903f520be108882e9e9f3dac2a38e9e9e9313bc6974df99bf205a47a644478cce1dcc223824d1c591abe3578e589e733ab46e3815b1d3502d606580b49deb0ca43a0942c9d3f2fa49e48b429bc312fc28249b39f9e3e2c7df48bb85764e34a0447c79e9e37847a68f491ea63a7c77a8f39005a0c9c1048e830fed19be3b9955a881b1c1c39a851d13650b7638e9110845309dc45d82290f8d05860b082dd081a19ba7cecf211f2b3dd40ad8e0e9f2315dc2b98deb02c63c0270acf2f1c2a056c7c444eb89e613aa571c6a509352b6e92f90a1057518263048ae315b53a0e0908e829f1f00a40128ad508112efe5c78bbf09522daa7c6cb4307062e52668ccd11d4130a66148cee9f1739cc764800d1f5539b601d80351cd93e1e21093809c0f381c5df4515884214527c2c12d238531a699282250cda31a2774c39f074a5504a9b86f306062672715cffb09c63ba2382c7051c553d9645b8f649f0314248ec4f658bca367213fc27f1ec93de626d8d2e84a71bfc12944998e3a1bec24c4adb87162b6a56ed2a515ba2cca7b6d5cf17b53d562a5854717bd2ce63858773167135de8d1933523612ce62d286970e6654bc7aa4b0d87e6409413e8d7695db0edc5b7428185022ccc1c58b4a8c132b8c3048b3895c70e341c1839115d9244e586891307222b8a7aac73320fe0da490486f69cc712e47314dfda0322be26e6cf551bfa05a40af8dcc9bfb3c4c0ad8dfc9eab3bd47aa81631bc138067008dcf9eda05a40af8dce9edb3db477b4dff9bfe05a47ac4f6d82c6378a205c02908153dae5a08b6f06762f727b2d133081d3d6e3818b489ea319848914f4b8956199c2334b618e1240941f9852503aa1a1426f4b0d96c20e345864af3870e2bca58dc3872b050b2e1658b1a9e8f4e341ce4dd18b3a3742570d285208918261c1838715c107de0fb860929e531d617a9229229a0cca428c2f310a248ca415c8db10564a22428c8f121e223dc3b284b90a925442342c6750d090c2645486ff0cae17dc18483488dab189c8e046358bce31d229bc77d11e243c40a385490a6e14d431a86d510a13d0e26192269e830f7c79dc71123f5113e228844f035a00aa765c6e51d953cb63e8911a9e531a3439e4f1d8e5e0bd48b24e179f0a3cac0ad8e1691371dcc44d4f0fa7460f82782c3992b79183e1f9860e876340841d84efda25223f41714eef8e6607f237ac6f51d990036060800c9dd70ca45b849eb996627ac7ca820d1f793b7e38c957e93d708544f54ecda4120df2044c24d01113b2e36e86f30de226ca713c06900c212d2114c2290ec51e4e71387929d8353e491b4acb95963c047b981811d552e0e5c1823d273d060e0c18e4c9d7747d484393f29d2f1234a434e2f9c5e540a4abc95700465132742c4171d09060e77b81831eb1389e713817702e63b62713cf1d02f63a5a64bc17502e6389a4d1c32913452b2e9188c96958f2b2c2a48ac69d6b0ba48874eaf920a22a4483917d0bee0cd437a95a69bcb17dc19a48299c3620a4aaa466f9bca058c77c45c38cde170a754cdbf02d6370a753c6fb296917b62f68bb315420ee45b24d5188b2354274cc3132a8e1df274ac70305e62142741c11d1d053a162128f809cb3037472c4e8382463a82740c11f02323b0a139c2731a51369e7408e849b43369c6d04e59a40a11520cdc0cd0335369e2bc8da6964f2ed459385770ae639641488f429d033a0c2bc8e5a9bdf1a7c16046db8db61b8c3b14c838dce137a1d8c3b1225d2ede338871693db27ec91c89ec976b320c9598bb51ea1285639387291429237646e8a8695af37bc56b49f9951e244c4fc4b3b976e2cec1c58b60964f2c9c64185751f620a447404bb58ae63d4a3a9c7530e921bda56bcb75176a2b5a73dcaeb071e2cda738ce7b1ce215cc2ba8f709d1b10647fc4e159c2a37ac2bb8e1898c7318c7c38f8d0ae63e2a717c17b02fa38ba743c11b1d5539be0bc8e6e93db27b41da8a228bbf177c9b74e7b9ce23fbc2bb8f729cef3e2477581791d092b6e1c98ada852728b41498a8a9ce33fcc7f885791ee9399e37e874499fb0b1c67e4e638cf640f429d4e619fba397e0b48f629cbb3ab47bf84e31f11395657b838d14712b7695292a715b939167228e549bdf37bc5cd4cfda93e33f272bc665201d391e0bc8e8099fb391c3de4c6f8e1647ea122c2451f8117ce67e85f31d592bf64888a4115fa0e345a54ae99cae31bc5748393173d395e51289f30712290272acfe91ed215e47f34e478ad2391c2678e550ada1a44ae883eb10fa414a722ce450aea15dc7f24e478ada15a469d844b0ee2199c0758e469cab15a472a90eb0ad908fe11f802a9cab34ec2b486690ee203acab986910ad9394e07595729c971c2c9134e498ee243f2723c9d12ae6191c7164e438e024d326a3ce4317be151c6a34e459ece15cc7b24e438a96151451a4e319c6228da720c549146d38ce7198be89c7f2fac5ca83851685)) (q (ReplayFast.packedGroup 6 0x567418e831706421bdc09b82850ca60b6429e8e01294a208416d8ac71f3a2b7479c413781520e6c3dd876f0e321e5c3e0868f0cd20e545bf83170dee12dcace837f045e13041a894a504f604da1a8cf551c6104de5558a9f156e2b1c54c8147116901ae09b806b06a1160e1ca8fac81571dc483a40a98b06192c37980ab015218240a0834b06fa1e7c3048583015605041a5911701260f7c3df825d0ad518263dd879f0b0602ac05486f318f655022c1c583293e18222c1c609015602a43b983990b061e143c3879b0f2e01f435c4583815218242c180ab07321dcc3c287bf0d5e000c2f7893f291a0da40d5906b0ad11bbe35686b300f918262c180ab01521dcc30487bb0f8256743cd87970cce550494e807d0dc21ae6682809c8c13160cace87bb0f363ba402d867e8be71ba437745ef8ad616362f7856c8b07160c33880a90b1a403c3b98c288b1b160c72b80ab0152160c1cc858c8b07160c3e0458d889e51ba2c1d35f0b0602ac054907b16ba016c030946f298a48644db92168b071f6c3e0415982b22a4a227c06120f502ae30480ab0352113c1a681bd19d6331c0ad8c5a889f182405581a910ce1bcc054864b06fa1b943788b030f3e445c9d1856b0ad2122c28240ab8c1202ac0d4834d02dd0c9e5688ab2837306e419483271b823a2c0ad8e9c837333541958df31e7e056c78540ab8c1202a43b98867035206e416d80ab06ee3b0437086e91a0902ae3048867035206e416d803d015254dc05587730f821efc3cb8785069a423c13d8cc31b9d06e605593b0835b194c4198d24815718240d4834d015605be0de8e008157182405480ab0f3e1e94aa086e10f2e06a4347877310ce470c16d80611d824ffc2c683a4815718240dc860901521dcc0d487bb0cca02aca9b816f048e546c1be81ad060637dc227856a82df18241a68e01037a0d34433860901521dcc16d827b007a18846e781ab106502ae0d486090f76219c3c2866501520dfc3b983a706c60d946ff84e1097e345483586f7069a26dc1e3871b1c02194c6048e9f087202ac703816f037b2a5c55a833b153105be1d3879112061ffc21c8195037a160c0168ded1b7e05bc7c8817f0f29160e6e68213032a050c1d3879112121f3421c8583192a17cc7c88a5703d117ce0ca81431e7238540818f031efe0acc3fb832b1e89160e0ca8d4f092211e435c85831496234c7428d6a837b1afc8bd81031f2207a20a1c11b02463aaa055c609069a380474f828d01521dcc2369451106606f46e78f6b0206369c64885f31e72484c0558143259937fe2b490af0ad933be677818102f63bda677cea102ee3a3a66acea51b8a056c7494ccbaa423c5262fd20d05b520b670e882d1c9a05fc750482d82ea05cc712460981521dcc0d4860910592b761948a98905b20b47e5882d1cae20b407580a90f76567456e844702a12b769b5907b00b601a407593630ac2157c75d8d90905b02a43b9882d15ba30a63df87970f0e1e143cd808d154219ba56ec82d0f812a86043854102a120b63ed87a50fb61994054882d232252bc7d4856b0cde03ac86f482d81521f6c332854106da1dcc71647db81521dcc1d286690f761a3c33785d50a8220b2304d3a31d950b5662f8f60837b11dc71040a9835237fc0548add073a06f42d285a31852332c677940910ce057c16a949f0fb506f6054839d293e1f040de80a9073a2b746ff81a915423ea4ace87bb0f2e1dbc4338f7913ce2b1c30441bd81520e740de49e79d0e3ec466a8ea2815337fc0d480a91542279c0a08281199633bc4f18d37032a2a724f3c9e701524f626c0cf5906563cfa696c0210032007c121925093cf219c55080a91bfe06a414089e70f761dbc97e959d05b6303656381a91ed23c6c69b8a9d828e2aaa4f3c0a9037b37fc0dcc1a902c102a61cf87850ce605040548dff153a1efc3cf87970f36219c1f091c3211e01844f384bf0ac626d48f48505037a06e469695a4837b115c60641b99c4e016c0dc94671d6a4bbc94281bd29bd279e1cf814101522a743df87970f0a470c847879b154219cc6ff85671b02541402d848308f611dc70f94671b2209ac4f34a9d95420e7c3c28141015237fc0d487a50ad215ac4338f491f92127c54e4fc9954215ac1cf8673028202a46ff81a925fa20cc11e83c518920d346e78f9c954337fc8194a9d878644e416d8c491ce22fa455084a9153937fe6ff839d1f923f2ea4f87c09f9337fc1ce8e5702a605543dd879b01d64d7c0a78ecb010a414a6ffc15501d64d7c7d68ecb1bfe4f643e0814f010a05547de956c9bff03ac0a7808502aa4d7c7658fad20e6054c2a081a9073e19ccab9879b0f7e52ec71083c5189239c474f8dff1fa935be49b8d6e9f871e5c3cd8b7e9f7b1ac435b95729f6f39a47ab4e7d9cfa314c7bb4e3b9d2205e471d4fb182f605dc7484e879ec63b240b98f188c4302e431080b69baf375c7978e199c323e225b4c26d16d24262635c423084231aa740ce831d023a1c7ae4d0580c2470a3e3cd050f8d3eb607589d09f5710bc0004fa98d1e1a442b54fa780d227226ebcfa71bae05a47804fa782be058c6f54fa58cea1284a824fa3a10a10220f2c1b7216a0792787cc47183e352a6c0cc47183e30325c1cb8326e135ae3a0927c9a2b13bc78747e780ce5362158c2b1106506e676581b90fce) (ReplayFast.packedGroup 6 0x62e14181f482230444581411f8b0e0b1a022c5a5058e14741bf80090b4601143d487af031628e451d8a331482197438081138e5627a2022c045092200242d185a5022605043d18a39147628f44f9818b0cbe179c34085f082270b1c13480450866277c089851d0012047a186c5a30b5209f4186403b81260f7c2d1803b2bae248a08fca370f7a00042b08a870a8a298a089c0450b4a169c163851d1f260024049803119fe3664086803b08261d7c3ad8d611b56085c08f9103022632dc0b9817919ba4554649430d8642078a17fc00114790a76671960b2c062bda12bc5ad1471071668f89e0833300ec01a8c8c8013002413481a88013024c1ef86490c7611a40048137272a2344163804504d216942d38f93001204dc9ca81c5033237ec4c041c5801209a409b9395008218ec27a86430c9616948cd899912b626044c589450a9607ac698413785ce095a004c093053a0b1c004935f0b060d2a004c2c702620114219851d01ba16942d38f930e7e024c1ef86e50dd61d7c3ad8e0d026e0504a04809d2c0a07d400c8203060e0c840e29373002e093c0044137858e04c4134851d222e0bfc07e81db026d00260498d13001239b209bc2c70ebe09a432586f326e615a4000879f0f520df409b42ff8ad21e7c33f4137866e04da134c6eb0a4a3b2a0acd4a500fb00e4054830d08a2140403e82fb0f3e0dda03ec30d08a2140405480390f4a1a3c3b792fd02b2199c03e936f05b209a46a58f0f20a6110c39c9271077e0bf4a4782ff05b624d44418d731fb9056622880a90ede0e6c0ac8739062a49c20acc39b02b2114418685010d1e199c81986c10ace442c95a92b111bd0e6e228876f061a4bf428080390f4a0e6c2af879f05b635cc606439b807211443b7830d25fa056428087a50d1e1e7c16d8d730cce40cc60f86c10ace56e483688bb073626ca0acc0a908a21dbc347830d1cb2115411e849f013200e433491990a024bf43d2903301fa159c6ca93ad0f3e0b6c0ac4501815200e47d687970f3e25449058f7d28de016490444658e5a340465f816519e11146054871900722792186c039061a0582213d49f15d10d064c389950bd2262a186c0a900720c34075871913ca0d0429f868f0f2e2544327905281bf037c414434182a64b847be430d807202a438c879f13c906b65f489bf0bd2270206fd58f1cbe380a01cc1a9294a02a418e803901be200c05481ad0f820504172809307be190c324864b0c764ec41628d8f08d1037e0548039035a1f0404983df0c9218ec9d88461072e0504321864b061a363c1a580dd013a0b045818019026e2b4406f430d81260a761ef8d92835b06b401c809307be192432586f30c761e94ace829d084e0c341be883908c90c3601c829d035a1e9421383a104ee1fba14ec039053a0112168c05f00ba42da14ec039015206b43d2959d01260f7c324864b0de618ec14e839506fa0d2c234429d87420a747d6911705a24e349ed8b0302b10b462d285a91c6e080424194b8853b192c31d8d66835b00e40d6809307be192431d86bf08c106b6054831d015200e43dd83970c8606b414e818b0c86192c1e18e330f3a0af41868cf31b0a15dc6c341ad807202a43dd8141072e4f1c0d6424f849e33ac08d8c9a849f046408f8ca2835b062c35186eb07863b2c00b80930062190c32585a50b5213b49ce8e0d035a0b0467d830d0402354c69e8cf31912349c08f8a46835b024c1ef86490c765024234413796ea16942d482010682271201cc1a9026e00e43b69140807302a445a80390f2e1f6a01cc8b5026e1404410837f01521eec1cb8787063a0c5c05487bf07861c6483584e90d460c1ca528039035a15aa01cd4091c02120c24388331d2e093c64a81b91532256401c41ad8152502470094a502860c1c2ae942f0f0a1abc3228451035a446429e828d1b9a084c1688ae518122efc343958312d634dc4b48f7b22dd140645a80a90e3212fc28082fb072e26d43dd4501815222d425f88210e320c5c93889b50a020f0c16d883c916b208405488b505f60e5c3e0959d0f761e5c4a88ecd0982442c2b348b5826e0e843c3882101521c6469d879b0f2e0c5ca29893323f6159c45a8e59221122d6054871923f6159c884847708d12086054882111a600f403f8a57072e1eec45a855f295e21ea52bcd9f11a702a438c8821097e22d41cb87871f861efc0a983c30a820c5c075864f09d23ef47109137189239c471948b5826e02a438c83a10f761e5c6be4157976e055ca6b4821815220841cb878701521c647e187bf0c9e1bc2410c137074202a43dd879712a214fc1b687c1291a159a3ffc13f027a2e4a3edc31724e11e563ca8ab48f8f06e454c44f98a0213e44a84795955a1424554478588f2120c82346f1988e37fa1a0c341162e2dd235ccdf91f890b460a182d08d5f1944a17464f8c8e193c3208e528c13056c6fa434196ea2a54551403980721f1c3c98acb08423a0c1a08cef19950d060dc907885a3084c16890930681050e08f81428a7b02eca1f8c94826f06a409b42ff85fe0e6c16d803f189636421cdca9915fe2a7a09bc0a907361eec3e0868f0cd21c641ca879716fe1dbcace813704ee09bc82994a525fa0b6c1608a9915562a7c55b82f515fe44720accac702b104de054839b0f761f0434786690e320e543cb8b7f0ede))) (q (q (ReplayFast.packedGroup 6 0x19be004866e89d70024275498d80123e2a4b5c0091f09111e004844692d300248e1489b8012226a4adc009187d25460048ede928f00246a84245801209124a2c0091f81177e00485de8ea700243a9493580123962499c0091c4124a60048e48924f002471e492580124d6a491c0092ae524060048cc4853f002414f48f5801238b21f0c00907c1234e0048ad29177002462a48b5801235f2133c00904cd0a560048294913b00245e5426b801209aa441c00916fd20d60048d2e906700244ce48218012313a40bc00918e1200e0048a0e84cb002413247ff8012263222fc00908bd1fde0048832838f00240e347ef80123eea3f6c009102d1f6e00489b481430024050479d8012365a3ccc00929351e2600492508f0b002486c475f8012546a3acc0092ac5175600485d48e5b0024837472b80125572386c00925f51bde00490528de70024a5d46eb80125312372c00928a51b76004948c8da700244a846bd80121c32357c00928350236004808c89f7002427d4687801249c207ac00901e919fe00492fc8ca7002494a464b8012309a324c0090eb10c8e00483228c8b00243cc4643801240fa31dc00911e918b6004908e8c57002485d45fd801241aa274c00909d117c600490828bd300244a345c78012194a2d4c0090ded169e8138336869704fc1a588af11962dda2d2c71905f63e822d1c38b172514de1c585368b3304fc6d645838e3a1ca450f457798be0df229ec6930da514465768b1c8a030eac88e44ed827e299c5d644af82fa3afa24fc89d046511463ff83e9953a2a7a1f1ca3f144a12a450943cd84ae1e421cdc557154d0d2e38e86fb202a530a19bca9107262ada086c6690482043219ac669047a0b646b39260861b334c0b98cf485ff41b415f42e7a67e4e2a170c0eb25210b46004877312a2470a150d12d0012035415042cd919255dc3948a9a85974d4451242c787162e6a14ec2cb15e10a6638e91cc84d31c743a2425793c20ee4509424f97de28ba10cc67b0d0e29320fbcab707222a5a0fac3c305b5077e2118ae283b70e1474a41ad848212ba08fc2f1023d004608c80108333026c7d241978d7a2b820c5c2f5263905062618e4a826f1a640fb4097a362025a069c0d3249d047e1db8c32802305ec008410d8ee61fb2069c62b0c59029e08e87f68127030c41a404b882e26ea01dc66d13dd00ce3308510802f151c1664009823e06a4004809307be168c2d285a9023e00ec02e804100860b4400b8cff2c3a340c4e089c7277a077c0a0890113a9005e01d80090b4616940258017124a24a42f48926802f00ec020800905a2024c1ef811f0dd63b2c14c84e10066012c2d285a3035a364c053803f002e010c0b58197007235ba025c03b007e005c00482d10086010404983df1976366c08c8d93014e24da019c00905a2010c706803f002e01040198093006232dc6988d991b56046410583cd0b8e36943e4403b81260f7c61d8d9301ba0b1c219811f0012192431d85a50b4e00ec0698d03083e04c44de939500da138408681370b3209747d18cf9079a0f8c430885307fa587410c8ca100950436163809307be30ec2198d9301ba04c403682030012047c01d89bd01a6340c20f80310c92168c31d85a50b4e0c3421793bd07d221a445185fd021a1664491825d1f4633e4b0e84f1079a41f400b824f23b9043608f8009007100ee04983df18760b1c08f8009137a13c401d85a50c7619242d3809307be00240cc811f1b264e541638c3b086604c406e806d0406062c2cc825d1f46107c086803103b6093c49b8cb12842335a0edd39d0c964e54379837b0dba18ec3c4843301ba04c40368203021a4ecc0718d13050604645748ca68077169431d86490b4e024c1ef80090332047c6c99395058e30ec4de84330262037403682030316166412e8fa30bca0434186803b1a26046427880930b46095c64f4199821a024c1ef8c3b1b2603741638433023e002409889bd00da080c06984ed09e2366c6878cba81a7024c1ef8c3b01a60b1a0c5c00900720b9a071c0e3086644f2088c5e90669012e325863b0506024c1ef85a3053901160e1905a80130b1c29281a90012024c01886f30b4616a41638045022207d43ad818b007e00cc0208043002e093c0cc8e0d00960c9495495d904a242aca0b8c648097012c0c5c11103ea01140ed82c70c7613d413480090a3a149c0c582ff0f79076e16381310222076c4d382030222308c163875b03ea219c127833683b70444163813101260f7c32481010fde007c06d94628333066410b820b1a4106666b182091a65062e379832502620b82088c045058e002404983df0c86192c37985a50b4e30ec6c9843301ba07d40c5832502620d2c28e80fd1f26076c1cd806d04320afc0888a852c3a280a088c09307be30ec6c980dd058e011437981f5031604c4219832500120d2c1cd806d040603f40ed851d272604442d285a71f2606647068031021a440c9b9824e8737002448c434b81260f7c61d8d9301ba10cc1128cbc831707d404983df1b260b1c00486430c921bac2d185a50b52169c36e875b196a31ec0c581e316d2219c28e8017049e24dc7c98d5719ae32c4695899b19f1062e04983df1b260b1c0988c3b01ba011431d86e50c961bac0c54337802e024c2d285a70a3a24dc7c98d9b273a344a0fac75f058d) (ReplayFast.packedGroup 6 0x2424403858b158e010c01e803f0aa61c940818be9105239741a08139074e2fbc0c6897108de3b8a392c2430e4e19dc33d878d12061f2c48c872502d6266487c88cf130d1c9612187270cee19ec3c689071182069403e87b90aa619ec121805b003600642609033119e040409c814f0da62024399896112ba40d44b1467780fa2642121c6770e4a06944c590330485262e39281a500fa23443dc49758eee0402392c67708ae25d233bd1910aa225d21a0c043007e38ac801424380fa24644d689a51362090c4d7407d958e006c00c8c3302a2006c619801900fa053c02c85410aa23d2c7a987712636117c3468c3b0cee26ac39283408cef30ec3938341803630cc00c807d029e01642a08bad1e963d4c3b8931b08be1a3433b8c3b0f1a241c460898b177e233c1a04bad8f6a01f65d68919007e01f488588d10ad930ee5d6899e986740cc01e803f1262040c61989190a9225ea5d6c91900b6016401f87ad034e1ea403e4981923206544c041a5ab9615542ac855b00b2016c0d28019003605445d6898b12ea0fdc4b84c3393321ecc3d7891900b2016c0d2803f00f930a634785c6984f0e641bd46ab8cf61aaa611c2af1a7512ce38e84b2981b0a7c1e34bef808600f427181791cfd2fa601e803f1ced0f3e08d83ce97971fcc3ee92e3021515ce2b98e2e977f154c2a88971269225d25d6c043007a00fc6d14b7f8eba4c625b4c67d2b6d2d9e07b9479029d2c5e907838b172d2c0ea5e8bea95ff2d8c1c58a1295e31c64a4785a894cf08d41c48efd06b1194e33a8652923f19b481c46d7967e2db419d8bce8a770a0429d8a408b9f1a3c37b453b8502299c1408a068913323c683891e88af40cc38882af0b0e15648f483df0f620fcc36b845708cf2f745f0861917ad115e36b82af0e22161c8f483f30f620f7c2ac845715722abc30c8ab488af1b5c38882af29260dfc2c7858b0b0e1ec424494a50ab2155c09f846725aa0b6c1e184570eee2bc222bc76d055e1ec4a5287110b16163c2ab92d503d20b6c2c391e908ae1b5c1f986712926156425f83c70786091c14f877706c6117c1158e070b5217f42e786a51881119e09f871123d20fcc33883df08ce10e416e8c090cf622643c689df120e240c3bb929b22fa43441a68c7d0a76380436389dd0c3216cc57d81c9169127765f98b4506762dca4e6c0c313991b5e38882af2926161c8f483f30f620f7c2ac87b30aae40cc60086d717b527360648e3525aa372236bc37f0dae2acc6028bf111b622644838b9b139a45f494d8dfc902f04f41ad4489855e46dc15787110b0e47a41ef85590f6628f451f8a430c3228e2242c3c31ec511265218a35113228921b4c1a902b10abe1b48449293e10043d7803913ba1004a4f876d0e22121427484f1206611241b483c303521a8c3d7803917f619942b5876d05b61fdc15793db2aad0abe16d82af1e8d1216a528401293e1ebc01c844906d22774a4f840103521ebc01c9033089215ac1b48a370786205a200d49f0f0e1c44a4f9033089215ac1b4876d0f7e1cd4272862d062e23441ce82fd09121004242823f0b8d205e16d8acb04f6120c3c9c5730f251126224949e8afb02e440b80b288931e8c01c856306d21122226cab307562e6a224c7110f4a26fc18b84491f5628f2224c3050e7212fc8f4857d07e603b4af481011d6a4dec7c7930f2a190da6224844d137e0da425f87390da61db43c387a30f3602a42e38919226111363cf9036889340cc388876d089213942fe844c95ef11040e3444da53615ac49f87be8893527c224824d206615ac226876d15fe12243c385c688930c0418186e9206615ac25f8af70056112420094a509b2141257fc6e9097e1c4444d95e895ef1c4402d82d095e30d344164aed972a22645f64ae3946e00e4a4f4ae18a3a000235ec7190d7a357a56ec55f00012b4e3d491f28db31b646414ac780b601640d24aa588424bc21e7c20906560f3a3eac42102461f52551c2b3036a479a54ec3170b5110b619581192589102e21681fb0bb2102a54dc4830fd914462888be0952b10d45664a8d81e2049a542c47b23e9299e1c28a24933719a44cd4a639cde3b1252fce471dcd295e081836729e1291e9938a40941f14746af46bf99020ee41d58ba085d71afc1754a03820a271242fce91192e3a8a311c54505ea08dc31186c70a8a0524463912f11e221643bd889f0c4a44820a2c41510be0512094c7651ea10456094953081eb03d408a49bf897e1c443ed47998e6a1e62444cde5270511ae1d9838508d61b34478890320390b7e2a282de817348344df80b88aff525c5b3959a89cb1cd438584bf0b51066e44f87cd11124bfc2bf857b033613924f7cd55237d0bf625f87350a3a16a4282831710cd074e17e81d293d31ac42e346bb8d7620fa3bec6610ef9277e5cb8b9d0c322e822ccc29914be1c8454642438a92166211fc243047d114e22c84530b8d275642189c48be319a42f849c78d1200ca0e9c1d306492716391927693831cd443d86d2937f020c2e349bb9ba605ec6de49b595622a640f58a92936704145bc48038572200a4cec0d7235902ae09f81471549002600480aa8563002415844f9801213e24cdc0091a59115600484548ddf002437741e580120792378c0090de1193e004864e80fb002403e4159801205624cac00918d1)) (q (ReplayFast.packedGroup 6 0x4d7c0808f7318de01a4030845b1ea6027424481410ca6024c7b740c982aa1cd4369935f0e1613946f09133000500d65568047294a06a404580eb146e00d40bc80c916e204145e3873509924a4403f853f0aba1b4c2d580b2899303246db8b5d1c3614fc0b58e730e1622d20c9c06128dd03260758fad029e01fc6db4035946e2ab40c8819302aa371433f8fad16ba386c1ed816b1d9220e462b94110b263afc109897d1c5200d439f80c91db64d7c26c8649060e3b5c629841f1ab9032671480352292108420e848908b63b5a045c047294a06a42648037005a03ac39f8155155a28dc55085012822022c00a8f59023609947b980c92292136e10789691e69032605e80c91ca245547b8426589a6136c9af84d90a3a17cc324832114a617045ac408b8a02022c01680eb032606440b4882922aa4a446cf8ff10a7e5384132935f09b219241908fed18ce20bc7cd4265a8223f540758ff308423fcc0c881930e7e31bc8a482130412085c10786b91f5e319c1328f9a8a03022cac78e60899328dc75281691db9011e0d48047294a28dc5568efb0a020b6c33f8dd302d23c82023caad146e13240d494a511a6011c6f34969842608247a688311e7d234e0b9815b1b892276374831712d1132655685010cfe529426482da8a031dcc3b885008d0f060c0bb817d1c7114065138cd285cf0b9c28087a917cd14062af889d05ce2ab439c876f146e02a425f86870da60bbc1b48c2d170a14045d8489d8706138458142e785ce0e0c5f542e7913a157c5ca8775155a28dc469835105cd234e09f8bd485cf2f5439c94db05ce1c0c25f86d31685227651b889d071619643ba8aad0abe0d446c18b70913b0d540c48bea90431cd425f86d310cd0fbe99e877c857f554433385f8836f075c1f74025a34608941f9866b03ba4dc40db8021004a04040308615013a25fc23493ff057d205e2ea889c900b053401547fd8da60f0a386c62d20e1184e8f4909b1bc1163680890e5142516260828a128a670a8ca7943f794620fdc51d44c585b208f4ab741ed83da20943fe43e9898a0c0c2d443838f462b8a17ec5450a650abe09f854925fd06262af8153055d061e25c8dd0828f06245bd86a3028e1ec42e481891572285c1e181a90e0e2e845f688170d7e04f491281951df621640a9880705fa2c944028187178604142ae8bd2831317240a387b10eda062454f8a99152e1ca41d683830b12243c549813907d21c342c641898cf617241e181470f621c1c3518d1f0c261ca485c8903203e062440bc37f2925062639481a9207634dc5ca8f750a8e2e4c81982fd02722c544048189172215745c74613965e2d8c1c184cd85e6205a17ec76d0e1a19cc22284cd2b6a3e8c17e41478d461efc2e4949f08ce051c0a9861284df09bc97742fd8eda527c38887bf05fa15b21d8c3b121f5184e22b856e88cf40cc2c58fad176d0f161e29274828f0e641bf8147089227820a3cf4f04fa40943d88f4f073219cc3b684410136234c34b870d29ea0f7c0a983c51892277c23381470d46184c4c78f228beb0ef41ed45238d1e17c2113c421084a3ff2095c12b1041016612094ff0e3241642fa936501b6089c02c8b5d0a4647520d6c78907d606b200ed033029a007400149658e323aba1acc2f506b1192e02e864a921b11143d4890d1c4e183a4b1c12124f9000e0018b6692c3000c578423f800608fa4aec00313810436001810c81c7000c0714133800604ca4a1c0031a39055e00181569263000c5b041978006065a307c0030c1d1bd600186f49233000c6ad48df800625ca468c00319f9233e0018cc290fb000ca6b43dd80060f7243dc0031b2120ce001883287df000c1f747ff80061ffa342c0030d091e26001887c8bf3000c2fc47258006269a33cc00311bd19de00189d68077000c01d4645800656c22d2c0030f11100e001840287db000c1f644a78006129a258c0030961133e001913c88ef000c82243db80064d121a0c00324ad0bb6001920885d3000c903424380064ce2115c00310f507d600192188357000c32241a780060f6a0d2c003226101f600181aa80db000c874405f8006133a02ec0032199016e00182e880b3000c845402b800600aa00dc00300d90066001876f0f5a1e7c3cb86d30cce4d1400c8003268a482400d401980061b4c347876f00321692021c04318423602021ccd11d4900fe0a18e831eb900f63b787390d0d006e36e85668033132c2ea8150800724c40d2800300b6016402181a7003600f401f801905b6464429f810100831e5c36940198f3e000e0d2805b1232016402181a700fa006401e803f00ba017c0fa9191000612d424086eb013a0bb411580411286164c1b386788083010401e89ce8457010c02c805f00fa07d48c88003096a157409c898113b226b4a3a896483eb01f44c8807d008600f402d8059034e00fc3df87bd0e0e090c11581f50005090e02c81a500fa017478282ec83eb0694021807d00b2017c25a848108ee18ac33881c71285069600d8019029e016c02c8043034e00f401f82db00fa1e7c69d840111a21eda021c01b003200f401f8ac7034a07d4021805b003625d42c5804323222edc02d805900ba017c2e4960483eb053c0fa40438b0e06944cf8677048619ec393878d1206434402189191332530c4bd404384861c9c33b867b0f1a) (q (ReplayFast.packedGroup 6 0x29402b8c8704f601d40738f9501c2386408e80ab01c638040398329134637b43fd87f3109e202c77a8343091e1cfc09181a1018e033415281971c2d048e2b8803881c70874ae640ab840602acae68e0081c302946438c6d012317cc050874b0b0e00e2039c057014a321c70080ab00ea039c13d8f9513461fcc08d8037154a385c06b807304360a94175407380ae029464380751c02039c13d8f9513461fd48ac80730122022c1318dcc81230c844189371018e094404840ab841e084c04588311b990296643816080af321c0558161063a3804190808b041e0c1ca52827b00ea015c05240ab90ce321c055812f1c0206e4433827b153102ae055810081b724941a940ab81da03bc6438c6d10ce02ac065c925069902ae13d87c71c010296707815b190e3dd204ac6091e89022e79b815b1be101d66e3815b1d5901c6a52827a80af039c194811b186e268a02ac0ab1591014e0c780d504f621249ff82a925464f04245893d124d0146073803702e603345c3404f80ba54e2026c31f23c500ce13a85b52ac100c650d8a2313e21a040194029886a128400d400d8cda1c541f9936723461104234910904ba037404e84352c0a008430d80ff2a69002e0058d6909b235d4018800d294a32940288d79009a3174a518ced005215d40628169101a0672026c00b1ad2116c006403189c200340058d69294a32942718a851ad900360068d7500160992006c00d294633b2006cd71294a3294622800d02f232146bc867f18ba05a4018800b1ad2529465284e109c64fc46b64031a94a32940bd8d6502e633240bc8c85012a34e42bc80cd084200dc02886cb0c5218c4362802d00ea27f44428875112a12540ef80310a2a11d43a288a910ed00366b8800d0af20334210800b1ad25294652804d09c2138c6b693f123ea32142368553009e53b43f8404fa94a3294a06942919922d7462e404d80a20742018c59f0b3a138c1fe400d8af22ab2005c59f0b36002c0068d75083a0f92014d4a500523292006c00b0b3e166c0068d7f083e0f92006c00b0b3e166c1f28437026216842cd8055009e106c2098d711ada11dc69c800d19da04b4070881f0036419c40a8d0d039e0734183825104aa068c62e400da94a3294006802982e605e466491551909003621b8051001a321406b847f009a1f7440581a10ae216ea006c13108ee34e421b94a5194a00a433c8acd1a9a003469140298b42167406e8c5d0052348c14886bb03dd00a62ec8029094a1d6c3f44029a5ae00a4a1c400ba94a32944348861104a457c0458ced0016104402a841d0836107c2098d751ae235fc6b680311a72013406b80dd190a31740bc883f28520a34148846d1386348a026d4a5194a16842ce81310cf22b346a695c31a4500c6005841f1afe106c6b8841d1aea04c423b400b811633b443087f310d2206442e8031294a32940058d7500ea04c402b80bb01960334029804d1a7235c46918cc901c610b46a64057806221740058d75294a329401b805100ae01c469c8213040e08541068d4d1a4635fc686876121020c7c1a94071a94a329401b805110ba00c402b8203001635d4098881d0e4a35c40388c8514c210dc6bf83d90422348c68682a5079501c60058d750262022c67688650fc621844298031014a35b409980db18ba01c4a1b81691af102962cf859d08de0fea03ad4a5194a00dc028817302f205ec6648c851aca025469c80cb00ae081c10a820d1a4635fc5518d0c80171674a528ca510c2214c0f88d6d006221740458ced00ea33243f9915f10d2228c40c803700a204d4030812f1a9a048c6bf804d00ae083c10482131a1a348c69c81b50bb207ec472828d054a3594642817b1346002c05241f189c636a2026c5a10b36013406580c51a723174a37892b04a207346864135806221840458ced00ea33241ef813518ba141c46292ea826b00c4430808b19da01d466488650fc635e4062850707be05a404792eb00de418a03ac7f3294a329401b85a10b3e204407384e30f8635b403a8073190a512c62e408b90d22094096808a8267217443494a5194a00dc028859d0b3610aca2a820300ae030c0678c851a721e3c65084cf044235fc6918d4d03e23432096d4a5194a167420e841b083e104c6ba8d711afe35b409a80e1152a04cc8338d231a9a0814686408b90c200c4a528ca5006e31142d0859f025a039407587c301163322096c031025a2174080858f294a329401b805114164f5c05d8d3900ae084c1068d4d063e34320e8c50f22c64dda091c59d0b361d0410b84250bfd014e06680cb1ae234e410d872480a301446768119194a03a40908d7500a6167c2ce859b26e6074427084d91ada50146b4405180a23534091811b1aea223c652408b80ea01cc642867f18b901460298c450b3e1674264886f00a232949b9886709c21c6418a83fd09f635b2028c05300a2167c2cd811d1aea507c045881b10ba0f9413244c980a601442cf859b102a20740458867194a04741f28d7504cb13646b4408b8b42166c183831f039e343201fcaad1556151455b40358e7e011c0aa8aad146e52940d4808b006a3a9400a8de70cfe3eb45ae80791eea14b429f80c90992482c36981bf29d22b9c3988967091215b42368495110221fc8b188630a9a0e4c7b1941104ca00fc28b8f728993394403c8ea501d6) (ReplayFast.packedGroup 6 0x16e42848493148904d61ef84410d36442449a846881c34dc407041338e161cd44108612825b1a3c15f412791ee22a447d87210a12094c0cd4123846a0e240a4904b05be0d7c44f86c911f606ba08dc1492512412c47890f105bd04661d682f50e5215fa04cc7270972480447887810c3e1894a68405b8e323d0c02d80fd047d016e33a919905060a1c0ec80990136016c322410ba59e026403641098c060032083c305000503ee00e863a81df11143078529237d039e22091a3204a2c344ca8697001903967b98ea509c63dba070c5e3296e177206dc18f0206057c2db40d595562dbc0828bc4819b284cad18a24819702dc3488642818f15640c440c58ed63c7205ac5711a8d02c648989f8815f0eb448740ab8882251a053c6b70bbd02960aa892280a71234029409588a2305a048c6e11139022e37f830e81071e9c1c1408187164c9a03bc4d3131901d6269889a80e7110c9894071882e089a032c77307d1015e338815680ab21ac184405381aa0a52028c05d0ffd012e29385290035009e333846080272a341bb8303024d00461f990f50cda4d9c2534005800a19fc3b78771004e00442c785688023009c0029409002609dc33f8d490702346c10693db051a00443b8876f04a2340403893731972046405a85710ad1009e002867f19be1dcc3b892d5002601dca23855713c600e428e8da103523402009c0052812004494e867f0ee2114466f4011800a418433f400789da0152002cc87000a529474d8dd91e060584009830706420c747848f17004e001c0258dcd04aa004479082b313fd012e152912c800f009c002816100260c7478b83211e12083c1838f0319be529474d8dd909063cac02580071e5e0f840288f1301aa0a940588021020d014610780c5023200dc01682552802004420a84231e423c9c79882b309e6102a025c00509063cac013816100260c7478b83211e12083c1838dd91e060314a528e9b023200dc01683291e420acc0258021036202c406a8dcd04aa014446a8f2f102a13643e98f24809700147958f031bb200b408391e71b9a3cc467b82550846545a013c00502c2004c18e8f1706423c241838dd91e06337ca528e9b023200dc786832b00963cbc1f0802700a6015c20d84d91e49015e10780c50781009e0d98e9b0656083c78180c5023200dc02b8f2b004e105420d8f271e4a13cc8fa405799be10cc2c887ec80973a6c786832b041e376478180c5023200dc016800700963cac06b9181051a25543ee87c9082202cc8c080230106020403a404b8366083c210802783da2524146912d1e25001e6ec8f03018a3a6c2368007004d004e0028dd91e0603140b094a51d3600b40098023003e020c040907102023c5c03481311e5e015c0398f0d06560194a528e9b023200dc31080751e5615e47c3804b09c2101c7934075806e337c3f6857100963c9ca26840909c256842e893810b8e107422c8f2480e700140b08013003e41c478b8057020204c4797806700d2020c0108dd91e06337ca528e9b0232041c6e680730c420a3415982b704f62e0c7848255016a15c42bc87ed1e5501ce01080af03f101962368051000e3cac23f8f2680af082410782131e1a3c244188f12802700146ec8f03018a529474d802d002641c40808f1700c204c405980b11e5e015c10482131e1a0a94789405780a2014e2418f2a80a315e4025802789163c9a009c00500a23c94a238f2b1e06004c7978579084203b40728dd9018a337ca528e9b005a009c2458f2709c6012c10180fb0dca067c84b80531e2e084c6e64027800a014479294471e563c0c0098f2f0af203b40138dd9018a337ca528e9b005a02cc02b806509ba012c04a8f2680a30014a238f2b1e06004c7978579084203b40778dd9018a529474d802d07be01cc028805727de2202039c46d09163c9c271814480af03b4077800519be44640598dcd01b6084c78b40519e563cbc2108cdf09361254351846d223202cc67b806500c61d4c8da861c802700140b08cdf01210016643816118da001418e907101de03b4065400580e6001464381610072015c028801318da52946f0848b09ee2b0c2a193ff0cee01843574073800a015c3cf8d3a80a3321c002816100ae1b9c01c87a10e6a15b42b484870a85004e0028c8718da05841f0892109de321c0b08c6d07c21d2c4de4005990e3804636816100ae014431f80ab109237340028e170f3e004c26983e10a8613bc2b7401398da1e7c1098849018e529403a80371c321e1c009808b005e1f544128073078d02562fe93fa802718fc31c832104d60e92002cc8700ae21246e68213018e529403a811b01ce035c8c080b3051a0acc01180950656161470c8005014a255ca4184e10b8a042ca9481f2800b029c00980052a5502ae2ab848b190e3804a5280750906385c2ad855308da029405584e30b0e3862055cc87294a01d408d80e700ae0e9c055813f178902ae20a8ac5158204243fc887128660ffc1e883d323c2436a052cf7f02b6384a039c28d05660ce404a405180ae1e7c6438c6d00ae014440194a080a3321c700807300ae21246e694a51c2e161c70c8421042601d40738849018e304463683c705660ae404a857d0b8e0cac0328959079e0144270908680a3046c07383cf00a23972039cc8718da058402b855b05620f243fb4057a94a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec38e8905115247f4557920f155a07be2a589e08283154c3dd408f811e2ae43b890330cce1ed42b681390a3a13940a081f505de03dc54f83b11526091434985d50055023e3b890330dba0974aab83eb011d07b62d381f683bf0da44f041d1a4422a420e7c37f027207360578a98837308d411b8a910e562a4a0dad11b156106ce01c89e0835f1c5ca57887c83473efc75c832d1f3d06765bc8c0b156e2f4433d88088337257446841978e1616a4269876283271dbc614418982ce528c75641739a3e093a090c1212295056e5de8eda816336dc6e281791bcd01be1ed86d2801f468c1f9866d21ea11a421a92e68013195cabc86190bee477c48383df0a0e22dc97586a700c21244a31400393e628d4004806f13c257441f58667001e40cc3b881732a925394a04946f28e2000c03180610312056c05884e501d6529426e945f0bfa10c400e41898646064c3a582c282b740cc0b995492ba20fac3b8815b011e1b720add03302e65524a378061001e056c51b856d227640ccaa49471037e2ed4a3780bb00c2018cae883eb0cce539400194090d4611143b880eb1f5a1374a2f87ef0bfa07fc4fd8c61164e0b246d3829101463ecc48d849682e757441f59033088a1dc40b9415baba20fac81984450ee2056c0b9c1731265056eae883eb0cce40cc3b8954929ca51bca38800300c6056c0c4819389de0c8a0c4c1170ee244ec00181171d02425c372415b8cce02c6378808f8f123eb2037ca35001257441f58667001e40cc26087710f6a12ac2a8954b29ca51bc22789611f5a1e2479486f6803b42340388c6b14bd002651a9033088a002400e8671293e119c331866f0b1641ec0c992d8803b28d4004800f034201bc1bf801d011e290c51e8a39147e196c0cb408f940e02c41c78a86803b0dfc2a88553034240cc292814115d2007407d87890e660dd41d38a43147a28e451d8a3307ee239a037ca35001240cc0ad800f034615442a981a102720e842c5858f0b0e06244f085510aa615c4819873f18de03aca528fad23ea3c440a78c9129e201bc2a788a5114e458c3f2808f1c0a38244fa8dc2831316640c48a8903362a1a0adc00f0346154c0ad952715122a1c393819b843205120adc1a30f72161c2a980fb18de1c6c39983df1836066c54786351505002651a800f034240cc09c8a3d0012527c0ad87b7035e067453d8a29015e28620d7c771003a03ec272874b11a1067632d8771036613940ce8a150cf606bc0a28a208367196c17781b3151e28bc3808e1083670bbc0d78a1106b627820d7c67b0e52568c0a28a2c82b7109c0d1800f293e00740ad863b0e361ccc52188c9120e290433d870114de252a0d1ca3903431dc43a7866d13dd065e38e89652af1056ea4f800f0f6d02c60078a07016231e41c7867b003a2a2c0ad957914f226844834009947a28d40078009032d062632d8293033a19ec2c181450311065e0cb8a34833f0c5c272419d951e29ec5118a2f0e020bd4708419786fe003c0668a42801328dc81984c10ee200741b3836d032e1c4433881570b5200240d4856d0f7e1a7c240874b13da39c20cbca43003a056c0cb80fb0e3628e433d837f0337051452041978cf600740ad9033029a0dfc32d8a370312065c2ae842f03360f7c30c8a3e832f19ec51982992aee241445481450fae2a2a0c4ca7928d229da0adc0ef0e85055e388801d0f321efa0a2c65f1c85003e2af8555146e0514503800f02ae1c440c4815b00022964000819d150d056e2b0855f0aaa28dc0a28a07001e47cc0ab86f90e2206240cb903302b605340cd419da04623dc4548c010a12094c5ba419787be0fc48fa91ed032e23e40ce9019116621cc8118a5d15022944545885b150d067652a8a77149229d47c08a72832f0f7c8be88c12032065c52a419ba066111426092eb00c2389ca31415b8312055c388855f001e47cc0a28a070982155451b8561206604e45128c79074628cc11a82f306be215c8be88c1032e4bac413815a832f0f7c1f891f5203247b45248a7512f24d24539418982ae1c4437c855f001e47cc0a28a07206604e4ae885cf07be0fac1178789144a31e4179835f10ae44a48be88fd20321df453c4157a066055cae885cf07d605ce3c4864e82af051400781570abe47cc4f0856120664d7c43391fb23aa47d40b941578abe47cc2aa8a370ac240cc351800123f6475483d882723ea47b49878e2712f2318a007c145140e155451b855f0ac240cc09c84450ee21e8c385890d0e6218ec07d808d001e31e40a780850b9e055c000907b12d6056e7138e4482af29d45438a2b0cbe08d40ed41458aaa158481981390ee21c640a2815b0f462434398863b011a2e2c5ec815711ba29d20adc7190aaa157c819815b23f60b0ca378b4c82b7051426c815a82e728745268a5914ea47b423e810514fa0b5c772415b8abe15848fa83f123e640cc8738555146e278407e8157143a29646008a7523da11f4082850914fa0b5c77641578cce1a3c00c80a4828b40cc2af90e70e32155451b89e10ac21a8c00091bf23f647541ef91f5028a055c52d91ed08fa293c50f8a7f12f2041477241578e32157c00080ff23f6155451b90330ee21e8c398863b01f606a40488ae90c9e39143cd8452828b0004351873f23da11f438f865512f2051452a8a4914e61424a8f41459276) (ReplayFast.packedGroup 6 0x23c38c86b50b16583a0e6c7730b4a06d6126802a811f03fc0478347036a1c643088d5f0f521ed4468408f85f61dcc27284b105f61c643b9808f0036128c2b382430b521cc42b6408f836a0bec38c8773094a159c121808f0b510716328824d04960f720dac2fb0262071438c8773039a1944126824b036a03f426c83dc836b10cc27581b4839b0bec09881c508661c640e681bb0369073612f82fb038a554412c87190a3227920e2c74b05f61dcc05041b58b0a14aa0d9c1c51485050637184e5011f1cc4468403f8a3a1cd4a528de0804b023c55481411556009455981ad039a06cc3da87af155a2adc01f8098811f05045558025156606b40e689e1036612fc39a87af156e023c6dc87d1036a2a9a0e6c1ad156a06cc3c580251566050455581cd1552484455b87b30ad107360d68ab50e3a27840d9878b02822aac0e68ab70df6491c09c809503a207dc415839b0f75074655b89e1035a050455587eb29fe2ac419b8f2c839b009455987b303bd06d620281b4836727840128ab302822aac2a48547156e1ecc55641ad9572055e0128ab302ae1ea40ef4157804a1eb4559403f93c235ec19b81f729fe482c09c83a71651009601281410b0e00fc0008568807f009401f8587039900fe55b814115561f1455b802502822aac01f8aad0a3214945548001156a484455c403f807e2a9c0128571036623c4808815715c214741668ab882af2adc0128ab509322ae42b18000807f0094283814102ae2ab40d68aa90a3a2ad40e88ab7007e22b20e8c157004a06b455481cd885e527a0d6c157155a0504555802509c2000455c88f30a8e27820abc587004b05045558025156e07345548157157219ec85f890321a206b455388eb13c106b60ab8ab9004a2adc0a08aab039a2aa40d691b3155e1c0450289e082af06b40ab87ab156907360ab8ab50e6a12fc0e688f1004a2adc32c81d1011e1e020e8c02503a1073601281cd03a3050455587c5156d073680890f1035a050455581d1155255dc11981cd157107460d68025156e19640a08aab03a22a9c86a8559157107462ab81ad82ae009455b8141155624bc4968aad007e06cc47c88f111f621e445b90f120221f340ed8aa703a206b455c41db8cb210ec33e8d9d09262da4119847308e215ec2c08215018210644b141b3828200fc55b865903661e020e8d0f102ae2ad43988141004a00fc55b8aab0ed2158c55484b911ae4bfc318879f039e2a5c38193411531073e09c809503731bd43694157804a1a8c39f87c1004a2adc37d865902822aac0ab8a9f0a6e27820abc025037223c40ab88f7156e27840e78a9703a2156455441d18df619640a08aab0ed212e43ef8721154e01548d98aae839f009455b8141155627840dc88f102ae1bec32c871905f606ec55487df039b156c55341bb897e1f6a0dccab70df619640a08aab0f8a1dea0abc3571571009601281570f621e8c611402582ae05040128095037627840a08aab155a151c0dc8f2e83771e9c41e41b988ae1e52012c157156a1c443b686a3293e3c143bb837f15222a5c54c81bd0cb61bfc39186cf155e039c81291a3154e00942f2867d15a24ca20d6d0e51531055ea4f8157156a05045ae94af02a61a8c555876906fe0daca08839707322a5c83d8a910dfe019c30a81dd035a2ae44df8aa9153206f425c82f1062220dc9a08d091a6a095462c41ad8282054c1cc8397295e41ec03381dd00d22a4454b8157156a2d7409c87110d4606b455484bf11762a6439d930b0c3642cc55741ad8f16050455584e11cc615a421d8f4f154d055e0a080eb02a201fca5781530d46055c0d6871b0e661cc455c8a99293e488c1cb839920f62a44033861503fa0aec5498ad1136a0edc92c41ada93e05040a987110eda16a47828a910dca52bc1bf9411072e4c1454b8ce51532179455782f10f05055e0a0815306d6527a0a0c00902ae1e8c004815702822acc5708555155a1304398863b0e1640cc2b08aa7156e27840478b890a960b8c3b18f6511f1055e004855f00121554004814115662aa455a8561154e2ab43f091f3155d050600487a902822a7c004855f155215543d28ab70d1e15845538ab50f2a40cc5698667037204e4557865d12da076c5588a970e6e1c644414141801240cc0d685ce811f27840fb86d31af5002604780090f7a055c0a08a9f206604e40478ab300122ae46bd81cc8283023c0048ab702822a9c5598ab9098227842a88aa92352240c3e5895f152e1b4c3998ab1117e17948d18d3e82af023c3dc800980122a7c0478ab3157240cc0e7949e8013055c55a8ab9011e2acc33d84c1206611140d0814d00122aba0abc141011e1ec40ab856c82832ae40478ab3028215745549577120e23040dd81d103da2a7a0f7c5071e8107b6a4f867101de2ce457b8d4483a306ec0478ab31572157455495771206407c22584c10a8604e40e88a9708ba278454895851531074617983b1152649740e841bb8aba2aa40478ab30aa62ab455c8ab703de2adcabb89030f9625bc0d9d20f155e07b44f04141811e154c3df408f82822adc332900f0f66023c0d941419572023c55a871d09821dd437d8141154e236c483890522fa230445491fd155e19740f8855126362aa41ef91f528c216bc55885e50d1a567c31981bb0ded07c655a8ab9154e236c48187cb0982)) (q (ReplayFast.packedGroup 6 0x48602a8bed060e00947c684cd1729038618380e081cf015405f83070f4603860548a3e819f4094a6e80e0817f015406780bf146d034e02a8aec819f034c06784bf018e1e7422b40cf8e7e0c1c1a680cf0242034c00080e7017e529451985090b123b0a090c0d30f4a048209dc1ff1d4239340c28f58824302fc51e40e7817e2782069c13b004a1cfc183808b01a624144658a1281a7033c37f883b0e7e0154388910506fe540450940cf8676284c05fc73f060e022e05480558f6603543d88c090406081402a808b18022f3412d8b47004a0ee4465810513aa2412045c055040a1ec406a82dd181215c43b6867b0432033c335870f270a0dfc069878d120a24244218887100e00941dc81cf01ce0bc404595b313262f3c5ee8105222a12e4915813f066208242739475031a02fc09040e796822cfc09f8e6301ce10ec59e41cf940e022c51f40d38342033a045c8a91076529ca75808a819f1ec410c834d00aa081410180d505ba30240f78907120a240c067917d107622a4868898317e626144ee8b451792073c3a287470bf6141c2e480d317ae3cec1ef821c81a722a43a3850b05e21d143b385710972034c49c863126a6163c2c58ce91ab2057c64541ef81aa1ec4604867b05ba1e32067c21900aa081410180d50f62302416e80cf293e0dfc1cc8025077207bc5a4821515f5033e48288a9110e241c45b917d1206195c3b382210dfa17dc98694b10b620fe4aca8e6716822cfc10680cf067e009425c8105126e139a110cb49179e2f7425c89a883df241c8be91f903de4c3210cc25b0405015610187b101aa0b7460487b316ea2ddc11080d50f6230243d98b750cf608145b68b770ece0b74597821916e6089c5b790bf0972015448242278c3207bc8ef421981aa1ec460487b316ea08145b681a1142600949c2876d16de04fc73180e708762daa102c219044e08145b94227843203543d88c0905ba080c3d98b7516ee088459795790bee195c37f890722fa16bc2c3871123d5088622e83970e260bec4768c7d074e22245b942198406096c10282030f62035416e8c090f6600941dc85870e2217248f483df043242e4483890522fa20ec10ec21d168a4c345a4421d843a2fcc80c8afa843b0bc40e7833b261a39541884219804a0ee451e8c0117e22d1c57c9281071a08561788704840b080c2a89385040a488c22b42058f6623b425f938511621c3c33587b128f6115c45d907b0e761f9a101c2030aa2054c22b420381aa1ec46048025042a1afc10187b3270a0dfc1028e0b04322414421833d172204144e2931116650866abc8c08842b1ec406a87b304064e141bf82051c1608545728c0907c655e45b18c091206407c8168024842b4e141bf866b181211741f180251a3e4e0c4828903107622a480f8215165e52a45b1421598120cf459994a7011617940e185be840b30245ce8b7718020eb49a8867b1206560c80f8218840703543d88c090f6608145ce8b7717e630041d693510b3619ec4838903203e080c10a821995f611745a483e32952009210ac4b729322afc21c85310272461a101c0d50f6230241028b9d0f6630045bb9351120a19ec5f982f50ece0b741a48b4908ba2b9410183e2840b03543d88c090f66382c10280251a3e4e0c8fc89070a0e45f498683df0e2247ec8f480d529ea15ba102cb9709522dca101cb9d16362dda0fec025032a2f520fdc7b901aa1f020e8d1c70009073e37e86ff168903ce3bf87810d8e1b24313853906bd035607987a701aa2de45cf80250756290409e8559294a0744a65816f8a5a054c3cf8e9281ab07ec37d80f30f5a03545b18b750cb215545b78537142503560fd86fb01e61eb42ad85590aaa03545cd8b93171e2e4432c816e81ab15542ac87970f3e00940fd86fb0f5a0eac17a81fd17b6035432c8203168228d40e790a284071b3442089c483fb0bd41d5855903f61c8c37d8765223a28cc25c9043286212e4a8541fb81e61e9c3d58b77180e2e742aa802517ba0bd41d5911d147d05be3ef8a2481e7163c0b7879f0f4e1eac07981fb0aaa156c012827b03fa0bec941857683f71eac3d387ad02de162c2ad85590aaa080c3cb876f0e32023417d81fa840704e46d88b4b1c0e3dac21d86d726a6227c47d82031692257c26842039ed61b5c5a586590df61f7c26841fd9d661342079c0f30ab2439a079c79f0f4e1e5c2ac86df01e61b4caa0416f8b1e05ba0c1c69d216105be0b781fd0f3e00942ac81831c9a3d640c293731d41060e2ac937303fd05d60c186871e2a05d4735416f83fa1e7c0b7855b0ab2043c8e38203004907de65781f719c21a947eb817b1d8d07de75b817b1f7105be0b7855b235a01840fb907a82df15640fe81f70f3e1eac9418abb01e605bc101ccef1e2a53f47ac41fd83ee1eac1a641f783ee0bec38c876f0b161e5c2aa81fc83ff32640bc84ae83fb02340fdc15100f21b9423141f78f3e0bec1be928324161eb40fb81fb0ab648320fdd4a505b507de32886470c820bec94182e50ede27841938dcd126a11843cb86e483eb1baca57883282df05bc4f041f38e6617820f8c719153907b63a580a08053003c01490f483bf1ab435985c683b70bec3b984e483a326cc5e8408f83a2023a06bc77308f2035c3af80ca83a31e5c3b9871905f616a412182e90e321a3c35a8816811f) (ReplayFast.packedGroup 6 0xf0c0fd82470d26117c8f4403f807e3aca069c6e30dda31ccaf4409f8146162c2c785870ae2375c31e809e819b057c066409f82c2529408181e901b6024e069819f02fe372401a811d0842138425f850f111a024c8ac809f2abe13f412881af83e20e920cfce8902c636fa0c4c035074904ce52b8828814752942a884bf000e054c12390cb02aa161c2ab81330d3230d405184e517120dbc170953125ae0b12051c0350aa2001c0fd94af0146054a099c0350aa2054c2c38557026607ec5ae80eb088e0542051c7ef01d60172003c035000e2c8c2a880070146152458e40cd82d2313204fc09f1b163632051d4a50b1e155c0e880cc800f163c2ab8551000e07440518e5b026a054ca52882914ae059c5ae8dba826b529408140a3806a155c00381d10b1e15642a880a3026a04e409e813f020630546098ba324ca13e448195bb169d04d62ab80070ab2154401a80a317862ee45e088af24c9033606688288253295c0c48dc681a738d40b18dae819f12f43e14007800e03362ac83c6800f155c003912d0b1e1544a5282db02aa054ca5790cb01d600ac05b803505ca07ec942920b0e6a1aba05bc6b10d6e1752003d4a5000d0246669815f19e9001e2c5858f0aae154406692650776240c80f87cb019e001c2a486a9236e02442d190f9175502462a4947b00820b6c5ae92d901d6054441984471ed9001e2ab858f019a0eec067858b0b0e15642a88571000e010416d896709122d7416d947b2b1e03aca8e815128223a04048806703f232ac2ca828f042600b40b480151ca2028ca774091806a1dcc83d819f088e07ea020c77325aa02dc8e3920d02c20184048837c800f00d40a98041000e0b6c0b492d51ba5033e8548592819b00d42ac8c0b0aa215642a48be0818f10ec91f88f911e21b44094408b800a040a041c03517bd015e2a4834a80ab1c540674041806a13b42c783c4806b00d402080cd05f6015c02a876d0ad213944ed4041819a00d404182ed0081020e01a80cd072e1e7c7be403580aa06a402b8153010600d402b8450810700d4045805700aa06bc0418af303fa3be406387a30071020e02a8025006a022c09a8af5070e020c0694135806a065409a41af80aa00d402b8b95172634dc09ac5471e0503de7788ddd02c63cda066c03500aa02a43d180c700aa033401a87a301510336a4f803500ae0154054876d0ad2054c1b584e4818f01546114035806a022c4f9403581ee033401a8a33140e290c25f87390da6031a07bc035026a1e2c06680551466281c25f8bfb035e03da09ac055004a00d4351878b019a1db40f78a33140e284c4658903203e29b45c584e50f7d033609a8035140e0334a4f8397036504d602a8035140e28dc045876d0f4a1e8c51e8a3f0e42142433894ad147249ac49d8135146103360da8035140e03343898a24819b03343d283550f5e0f8a066c1b5019a022c4f98035140e08d41188a25171627ec1cb91ca819b015451e808b13e600d45038a371426527c1bf8397144a03341ac8a4310aa22a4a5687a314721f5c51f41b5811606d401a8a0713e619c4a4f866306fe2894a4e8a1283df015c51a41b58f3e290a090c62d284a16a2045c08b0242015c02a856881171e8c045414793d20a1a045c45d0115048609086e100ae115c7828152824326fc22e8121099606bc045c08b028d06be3b6840c811711740454121835e06d422e805503520f0c090917900ae025477d41b58482309a0d7c67300ae1db40a98151010e0e6490b8079181a26e20c6c46f1f8d03de4ed83e280af015402b80f70e321174a49852d0072000a07bc055031a015e33884f500ae111402a87a3208e1ebc383876d0ada1e6407b8c57035e389c04841ab83e214020c6c0a9028f00d45034141889a2dd2090c055006a303a02bc5610aba015401a81211846050402b921c824301545038b4301521ebc5a3949f028e04841ce414180aa276c02a876d072e0bec0f688d081cf54dc0da837c81c31c6490581ab29fd03061d482f5046e1f3c422829b052e0cbc19980c104260b4a064c859020a04f40ca91fe817f15140a488c711e2563436386c924c614d2057c10509ce06341fa809f17f900d605f805501c200d4064852d0e0e02bc7828002815f032438394930f5e00d451e80e72b5e0dfc5218a25015e284a064c05501ce1c1c3b685690ad61cd406480e700aa15a43d78400806b039c3d78055006a1c1c2b487350802039c02a856b0eda0326046815100af1db433894e50902175201ac057019200d402a830701ce02fc0a086e70e961d343a4873311a20e742b68055078600940ca81a9089649742a18c491b66439c73880151ee63ddc7ac820108f6085c02180e526fd050602a87070eda18b461191c90c75015e06483070f5e1c1c02a876d0e6a1574316810108ae2744713805681930c1c01a80e70192048602a81a9004a1304611935f11a21e1c02a88d10ada112c0e38543078e19bc8738481091a12247388573105100d607380550f5e2f9c090803502822f1c3b684e5293e0dac22b414180aa0c1c0128bd5027e039c3d78be702422fb433d8e63215a189421d88b3119a19c40a3949f17762bd459c8d7717ca225c5f1403581ce01543d78be702422fb401280fb18461ba43a5814116e20d9c1dc8034839f1ccc07d40c9898e115c410814d0191))) (q (q (ReplayFast.packedGroup 6 0x1f0c98a881307be16bc2d982110395002e0008a4301c628940358a350972029451e9577120a240c3e5946b140e002c8138a390b361c040628a1280170004052806b146a290c51e957712061f2c80f89070cf6038c512801f026a27cc04c800b0a5e21b2052c00101d2000416c80a5146e1ed41f140a5800201ac51a8a4301c6289405a934b01321c04052406b800201ac3ac80e880d700040bf806b0aa628f4000852d1486038c5128a312352240c3e5946b140e000c8d48907118256d451d88bf206a036a035c7b507c600064f080bf00d6000451e80e3144a1ea451f86fb0eb227cc47f8a12817f01ac0008a3d01c627845128a35012a035451b80b525fe048c44f89f311f60b6490780f3014b28e41bf957d044101ae4fd806b017e28d44f08a25075e038c3118a1280d7000451e84e101ba03540d489e10d1e1dbc3d482c300d6199c81980cb014a17548d582010f2e04ec11f808c81bb27ec0008a3d01aa28dc27087a9147e14244f08a250402158406e8a308003000405fc0d5146d000607189e1144a000407a8a07044251ac47890f120820b7c05f8a3481eb1c64011873113c213843b78a25142603d41d5810501ee158451a809502dd03de000857109c2159c05fc52d01ed008e351819080031a8c0c880e3144a27844fd8597140e02fc51a83af0ae206a427080010ede1cc44a883bf142604147528023206503de395800281bb11b4146956b021e471c94b8aca81b7543c51c40c181aa290a018c7b50f5228940d980e301b600c40608aff1446286c55e825516e6182c50340c18f6a1ea407180db006203044fd8693146e28940ec8a091156281c481860b0f9628e4907872d016900c60d98a37144a007c01880dd0a8a000a06ec1191485036e3d480c113f6181c28980f70a7a11ec0ec85130f5203044fd860701ee14f4214813701c606cc5128255140e036c0fd833501ba006c46f81310db507ee38c853d085208f434986f308aa0f5c26284070636283a0ecc7a9148503de3d480e99486007c5128a13293a27ca06dc66905b208f414181d90e32498430385130a7a10a406e88df27d2006a060c0e301b6094439f86a3144a284c074838503f61a2439490e3121603040f381eb1fbe28ea074c8e9225223f448590f921c616f453d40db8366289400f80db01d2288c4e389f081d323a4894890b21c6290a06dc0db01ee03a4344958284b7026c00d42598e2a0fcc2e1868509bd09563668903070a18bc893901c840b176c3544071a1a21f2c17e402f98d600bc038900483a30a7410281d11eda4c7c97f4253a2f21212127c0930ec5092ea9b94f906f20ddc323824d06063652124c27115b50916351873f032108fe385871909a108ce2a993ff235a50ba117c15f02d638ea113d4a51051024e049874d062a18ea0cec0d5035100d601a819c816b00d405a4221806a291a10ec0350a75086601a8292842b00d45a5420f806a0a02106c0351675082601a8350840f00d457e4205806a172a101c0351c7d080601a959c83ff00d4aa041fb806a4b1a0fcc0352a7507be01a8b0a83a300d48cf41b5806a463a0d7c0350f75064601a81fa831f00d43db417f806a1ef20b1c03517e904d601a83a0825700d45bc4103806a2c8a07bc03513ed03a601a8a2081c700d452040db806a2a3a069c0351625033601a8b8c817700d459540b3806a300a051c035073d027e181802a81271dc43a687570e1900fe01a85610aa61ef2017c423084a3a32011c18f146e008c2488e70804727840118179031e28dc0178e710aea455473c402f905245547f84023946e3b6c2ba8edc803f00d4574400789e204aa002c0250b1e161c2ab85510146008c00292d501a6001ca52803501da03f4272834d1d6620b2003d2d50269001601180a3000e162c2c785870aae15442b881611bae03a4002810303d2036c0178092800b00d4074801f09c2001405991190176373404f815f032205a46ea8dbd006e05ec6e982b31b96081c01f8f870a92265a04fc0051b9a03a40b084e1033e00dc08e809f1b923bfc0168f870426081c77b80e31de5027e0748005033e04fc0b181811bd2379c1598ddf040e00fe08e803709c225dc7c340238146163c2ab809f25aa0014011802f819a32fc0b18c508047155c2c5809f0146001496a858f02c2504c70085871bae001c14684e10ae252940118e8102be05a46ea8dbd084205ec2878dd311160acc6e5820906562f2a011c0a30aae027c96a84bf0b1e0584003802f09fa07c4080806900c202cc9ff80230492102434c85c70cea00d40d78160805f00d405185870b1e155c04f92d51bae5294002819f023a00dc2c581612826380400384e10ae23dec01f8317064203dc017820f270202ec64a93ff055a23bc13383a0807f00d42c780a30aae027c96a800502c2504c7008551007d027e05180070b16163c2c385590aae15442b8809f026a034c0bf81b5006a05ac0af84fd09fe13dc16d81f91c7505fe01a80d303a213f427f84f705b607a40f7816502fe07e6a0981f1105a24043858eb282ff05fc72741ef89c23c044e68e8908420474287889103de00d477c8e8905b61ff41409071048e52fc416837b1d660f9c2e995311d9e3bc20f7c0351d12504c0f8882d074a0f9c13e8ef082ff05fc42f41d181a606d6a5282db097e00d448e85050e6a) (ReplayFast.packedGroup 6 0x2c4456c936b161e0bc4381902311ee20ec0158e23164100ae38487730f2e0234028401382ae4dac03294fb247a4a741bc83770c82093437083030056546494e8ad9247a2c3c081838f26d6078c59081c91e0e3e5c0bb81811e66004c7584089a6d6485c181883280e72b3c73e4065833a1e7ca52802500ca06443cb80fb01aa20a4033c209016a28da032c191051a1e5c3b9806500ce0bec039929d040e279a039c79700ce0c0c17d95370f3620cc0c44067837207fa032d1c70ac24a44385808c808b0524022405d8a8a046a02cc3bd0305015607791f2809f130c0394045a0960d74313904c80770e5402c400f8cce23d2004c00f180a03545f38025001228f409f80b301aa00f401d8195013220040b8403d8a8a390201dc009016600ec2a48a3c807728f4059839307220094004813f001e00ec6028b4715f21e5c81386d317e212dc853403b858e02ca014c13f0a924922007ca3d004a2dd439483b9001202cc2a4923a80170e4c4fd400983222f6c8198bdb0052009402794a50aa6149463791f50076002483d8061235a318408b806702962b544139073029a155439f8445001603ec0e786170e3625042c5802f007a09443758d290d420a34007921b049242542c9896713d60b3a007cbdb009e154c00481cf0076155438580290a4a31bc8fa800b01f61c6c83d803d0dd61a842c584451a523d0c3c4814d029621ec03083df26d6003c1558044807b02cc57c89110079013e5ed8009009e1cc407d404f97b61304014804f02724fe2027c0250052013c5ba403b97b61304012800900522dd436987970076029409c804f980a2f3451e8a0117cd00ee005803a80972014467403b801200ec1ca8af917b60dfc26086d30e661e5c38d803d81662fe46028bf10d02051201dcbdb012600245ed84c10da61e5c17d90ef0a4a31bc1ef8325038606dc007c02516ea003c059890722fa26245f84009973600a45e680090f1606b4059800917b62dd40148555028200ec5f3400997b600240148bcd16ea0f0c0bf8ad70e7e00a4082803d21ce163c2c38edb1d4a162c025403d878605fc56b873f007a163c2c3858b1d4a2b2c025d02b1db100f601493728077000406488e080532f6c2af855102fd003e4658c04801740948d182250016003c084819900960962007c00b2346409411280290c361a5c8d984410022003c0f2876f031d003e008800b2346409411280290c361a5c00791b30f0a0172014c00b2366004400783f3234640943368069086a18343029553001a040483d80ed0051002e8d1804f001610dc12c402984fa09b41bd805c8017409402781d5234608941f9871500161a1426f813104b600ea005d1a3204a0894005861b009e075400791f300221c5402a803d00521744419805d8152000202ad1a3204a089430d91f30e6e1592027c00f001647cc008902523460894027805d0c36159439b869500a9017681291a3044a00447d3404fa04a468c11280110016003c7d39025234608941f9861b009e1b6409889c8809f40948d1822503ba00841f98055012e25fc256809c8017003c8d1860325ba03bc0088715001624c4014803d0e62159201ed1530c5900a681281d507e62464673804e80170044059800b03de203a005d1a301de180c00785e5016600a45838b0916022c14005849e805300448d180ef0c06003c2f280b300522d4c5aa8b5b16a2127c2a48a06805302cc3308029204a468c008826101de070c01e80b30e0619843b98753204612dc47b883b06260bc45c28b7d26422e0201ec0b30e06180c00791a30bca00f445e89030f560174615911b18490176059805d183a044c60c405da69246a4621403d8e064cea014c6030022003c8d185e5016600a401e8b99166e2e9c5758ba526921c0c1f7403d81de180c008800f2346179481281c301661d9401e8661046a01745a98b5516b62d442ce8683269210ec1a7405d8cc240940e1870305e63a6201ec0b315be2c245808b050e060bcc189914f269100a673d838507122b7a008d02503ae468c112871501fa03fc02e80110051003e81291a3044a0fcc3368715001e1dcc01e82fb204e075c3f584e5001a186c5fb843501fa071443d8321009e01e41bd403d801e1dcc8db8715007a1cd42728065060201443cd817e807b003c8db803d0f2e063a01ec3f3097e1c5401e88670ee6468c8e280650b5237840348301123e1744028403d8ee646dc25f9025234608941f9866d0e2a146c28f8d0b00361cec03285a9060206948fb840300a24d7404d869725b24cdc660836b0111003e4a990250e2a46dc00784bf007a1dbc39c8120807b02a45ff400f897e4094007803d0e6a256a01ed1b7204a0c6401e818e801f46dc813864d001e1dbc8db8109031d03ce1f98715106a47a2074c2fb06490376099802480a7014c15040db992a4554525404d84460132065c6512b21031626086d301f602a205fcc31192e38ea052c7351a7501ae03581348133228447e82fc80d71b4c0c4400b8a9227ca000ca33000228940718a43001627ec0358b5f13e501ae0358a35001627ec512800114861304818813928ca284a035c00b13f62894071800114861c9c4e98903203e135c50387cb120e45f448282510d1208dc48a89170ed612e48138a390b36197438088b90c6e1a2c8b28a37087e10f451882f905ee)) (q (ReplayFast.packedGroup 6 0x29406281ad00a219fc03d80530172035c0c88063057a019409881e10202413a028c025027601440ba405981c628fc51a8a33016a0164093877e801309043b994ff072a3df401180a5011e026c0bd81132332038433f80a3031e04240d380810ffa175c00440a384820e5409b8f7c8137008c04b808184820e547be8019078d01ee0c987730fee4672036c2d51dda208c7da4069848201b41ba405d8912164c3528072807f1e7c07c4029aa3a01ec0af4013a94603bc00980291f5a02ac03492d88053017407780a30102083c01280d500523d8c43380eb1d463c449a3401380ba03bc0518081041e054c012803f01aa158401491af1ec6393c4338012807f03bc0a9805d01460204107809b004a00fc8d7886722f2547204dc0ef016e032406e91c701360204051805d004a083c62488672a3902de077809b02aa03ac05580b7029d057e9a38ea2815701741078081014603bc012886701d6193c78882c11892547204dc05d01aa03dc054406981de03ac0a780870c9e05540ab80ef02a641ec03080690c9e4d7c0aa805d0b1602a404d80ab18dd04fe0bc8db481df028c07740398072009437186ed0ee2311c022851d0a0a122c639412582d2057c4dd4107886a2a6a077d4a3043a0094040886713cd02063cf83c2808b15ac002856e805301740128195036a00a402e802504062e5409e80ef008a1e7c051802500ba2e5409e82030102049478c4081808a02043989509020e18ea092c3ab16e103be0a9805d014606a40fe8ef8808b00a402e8025008a03bc5d4846b185d03be02e8203008a1c0c01280ef05e611ac2f693230cba068461c40ef804a2ecc054812512061f2c87c80ef175d04964658b64808b009459a901716ad00a60b98203004a017409f812500520b9c2a48045181e34dc5e3870310a101162968153004a017409f804482e7017401281950a5a054c09f821d008b028c0d48ef8805301742a48025027e01140148173298622bc44f88cb11f6376c596417380ba00940228029027e080c59a87030a9204949234045808a017410680251766065405181a904a5011602e820d0a9200940b9804507562cc20b9c05d041a1524012813f0e0605cc825921f0daa0b7a0b9c5ed004a0174106854900890206054805d804a289450382f302e600c40e5805d01021c0c1c281cd14ca072453441cd804a28945038081070a017444c8a42810301740b981cc80bb072c0b98031144a00040128559146e038c0408a3500ba28fa0e5c0010abe2894503817301c60e14381803105e6072c01241cd806208620e5ca43147e07261d984b282e705cc00085590392289401280e3010211220e4c1c302e7038c0e48a25140e0bcc0128703070a072c8198659144a04e40b991f08397157c00041c9946e281c512802501c60e1468888f121e2410416f8a348063000439a8030838b19644f98a431426139411887290d56346483284910bca079c0f58a3b0e6607cca79941529ed070e2a88000837b13a42b441b9878e0aac29941b78cfe0a1202bc9410fb1015602a80d5036d015626880a9042a30240de84d100ae3dac26085530aa2381c36b91a9120624243e588072062015409c89dd21f2483c1c8816b20522cba0dbc0a909a10026577800880171a8c00540118d4600420d9c3690011009e0138008835b148c00440318062002205bc0b70011069629e8008807f1a8c01f4147828e0022047c08f0011068e0ef8008833b073400441938326002206bc0d7001104b609680088333552c0044191898a00220c7c5f10011006600c8008821b04340044183933600220c0c6ef001105feaa4800882fb1bc4004415982b200220bdd56d001105de351822882e3238c004416f928a0022053c0a70011055e4998008829324a40044141924e0022007c00f001104de4db8008826325340044123929e0022090d17f0011046e49f80088233555c00441178de60022089d4c10011043e36e8008821332a400441038d464a12080c601001103e6351817e81ef1ea400440f58f6a0022076c6b300110376349800881931a4400440c58d1e0022059c68d001102963348008813f199c004409b8d4612d204cc6a305c9025e16c8008811b12ac00440658d82002202cc6fb1eb501460788aa0802f0c0404f400b8f2e1dcc00b83bd0d3a091c04b800b0322019402880590bd64a4433f808d01f21c64384806b21320a2a028c01701aa01940d483bd00160dfc04b80510f2e0264035861501f212fc93c929101b9026600b8065077a025c34e947b01d620ca032c2470d3a0ef494181f90cea17e200bc06513f61e5c00b80c50aaa005e032810300a2005c34d878500ca009458e801700ca27ec56c929f11e243c415786c2802f01944fd801701aa2c7a00bc065163a00240328b190876124c00b802480a306443cb80fb00a1025e3cb83bd0e5617d4035800a81131e4c565405181aa019a015c2a520da3b52005c00b0f360222009c1851d45002e00594cd040e002caa883030dc20644009815701aa1e5c00481a9005601440338b7105ce024c0a68add049e439c68b906d18fd01463cb80fb016900aeaa883031fba3da40be817b1cea3b4c948855f21cd002e0328ad90206002c00480d500ca2b6432d8b1105ca004c09c936b0f2e06443cd802b00de0bec1a0957126e607440d1402b8206) (q (ReplayFast.packedGroup 6 0xc400f81d30c9500c67ab8ea3065200fc7b14019877e087c021401182060a9c133400d8e66103a001c07701760ed4066400181c600443c5800d003215a4001800d000202ac0068011003200043b9878b000600c4123810f0add00c600189fb01ea0044012868913e61984006801900021e2c001829924d252cc4838a0722fa28fc37d946906fe023c2b78003013e1dcc06491b32a0e110451c80a70245006600c8251016d006600c89f3001a000400180aa8033003400080110f16000c03289f2801b003451a8003003228fc018873501f500660068a350aa200443c5873f035d003600880190a5a1e2c001803b146e00f402c83cd120622bc3e58071027222e41bf8a390ad605c4086800c80b300443948a128077004400180f50b06006400180f5001227cc0088025079a00641aa89030f96408c5038b8b0cc21fac00180f5002228fc51d8a13236e3a9c51c837f02210066008800300623362008ca43002200045128003006203540358067146a28fc37d8025012a158c518938b1142227c89488fb142648bc0c540118006290c00880f7001100460018a4300d628d406a80110032281c033818913e604b42b1805913f5004600c8a070022000c521806b146a0354033809f007606244f9812d201627ec08d8059818e28c201dc0d5183e06b200cca4300060062008c00314860064521800301aa28dc0358a07002200ec004820700b100ee00180f68023000c52180f70006290c0358a3501aa281c3818067001227cc0c4924b11e21e7c2b190f1049628c409c938a8007000c00580010abe000c00580d500ce28d40008a25146e038c05e87190376284c1778bd914ce27cc8138a39117223c48789041246a0092001c0bd00fa28cc00080e3000653fc4f98011018219ec3938a39028a0dfc64e4003827201f401280f9017a28cc0718011018255dc484880712061f2c48288870e4e008c2928001147243e41bf80030972398c21c843b1462127401d8a1304ae02bc062403b80b609cc01d400381c601f405e8a3300220304abb89030f9628e487c80230002000c51a81cf017103164f689fb004602f403e800105f61dcc0718d89038901f607c8023148619ec29085510ae21cfc01284e101c61d9412b80c5144a01f41e18095122e245451a8a1308923c846678f1f05961ca417a924318ee1de4286890311b212ec11c823b019e222a062c02303b602f605e80130016030606080f8817b281c05e80e31a22163447840bd818a032c06080bd01c5032e0138012818b004c00580f90046081c1bf85510026090439a85210ee652fc079810b09c902f6009800b01f2008c05e81cf14661c9c00982070482008c33d876706fe1dcc5038a350f1a149425c89051206434433a825920fe28e4518834908760bbc93f40bd940e28cc39382070026002c01180f90e0619ec51d80b9146a1e342928187120e0c2c8be82592a7a28e205cca3b001603e41bf85530126017c51883f70b16161c0a6814b117e17342f285e703ce54c451c81c107d902de296800280fb070c0a9406d9b7e06146d7401d803a03d2025c0d502aa01f200ec023016e05547d6836f00462d74121837101d6529405a80050b0e249474087530aa6002c4b3873f0ae2009463783eb0096073c22f91f5078e06c44a082b518c200741468847229201b405c86a529de063473240b994be3e0a05bc15508c6333406a874909aa1b943fe836f0025026e04d8150816b055433f9155199a03ac04d929081532d7400980a90016011424e836f219652bc3b992d908c603ac37283f12522250ca0c8022815303540548044815703d400440a980261dcc1b8810e813714fc2aa877100fb336c3a9407787760ee4069401b845a006a035c7970136130403e801310ce01dc3cf8561002600942aa80f702b2002451b806b040e279c014899d1c8901f604d88270ede004c4b5807d012d028e07b8158813713042af86d3000203dc2aa81b2812f1b8438c870b06f600240c4407b9c5e056a00ac13b1d02318441480b1005a05a426d8e51002a3dcc07280bd28b901560038027801603e2003c0090ee6029407a80f7000e0dac01390cb295e01ec02a80f1033a15aa02ac0550ad101ee3aa81bc804f09040a48007001203d41b580f70ee613942b6400780f6009c07881510a8200243b9802701e2001c12081a3031e045409b8374800f1dcc0034027801203d407b80270a3a019203dc0a504821dcc0438079028d019612080a502f9009e00480f501ee0294120817d001203dc07a82410ee6043c2b587350ee6052c0a68445098e055c2828d41004d0156004873504821dcc2b58183028208ac9434009a9460022028c45f00c50026004834d00aa014401282410ee602a4433808100ca3d7c03d813b06ce3edc0b68de316ba15541e3802302dd01ee83d80eb00c201ea040c025105a19fc7004065804a41ec075806100ca01ee119929080cb04ec1b38e6902d6298a031d10925ca15ba028c051001201545038773004603042c182570f22241442188a9147e1bfc13485e500c6284c1788a6b03ce048403289fb023e28ea032c117012e032c23c81a480c70024503802500a2030451f82570b061e4448288431466280c50940518012018c0d7800b035a01541a681a90f3e121c0284063835200241a6805504821dcc01181af0402) (ReplayFast.packedGroup 6 0x94a30006001406a80a2800b002c1e1800b001203ac788864f1f5a52940a9801302aa0094002800302b214fc8bc8007016202940d5873502f9002e00281af001a0024075805502aa000c550800b06da0624a0881a30e32283c04f817c8017001400480030062002c37086e906e601d40d1876280174dac002800906ea002c04281ed0335003600281af00120554001836706de04dc07585e9006203b400581ed0d7a2342005c00500124d7c27288d0800b002400180051f5a06640a94007804a45e409a80de800b00240aa80eb00062a840028b5d25c2003a002c0050012162c00180f5000e055429f814d02fe027404f806300c213741f582d10f121cf405980168013002406c800a8013002c001800d01aa0094a52808b000a0044004940905b600543b98137078e091c00bc0d5013e014200ad4a5004a002c006808b0012502416d80d50785002600180f5004a035400483c322f20b6c048867e8023000c046400d801a34ec006800b000652940ac870b097e147426f88c307aa004401c84648023000c28e84bf0e161cd4a5280250cfe139431682db0ffa0f0c838801703021d8a006c0030145002e0018119001a06a4005400d800603540cc80448017000c05185ee8007004400680030016035401294a5000a161c2c59033008a110400a82db078e0f0c1b1836500462ff434f87730c56062404b831d0032118c4e587330dc9006622f86d90ec605dc17f4015801603540019033008a162c006848d003219d41378785002a004a00cc023001603540019033008a122c027858b001a062409a940906420c5c18e80fd01fe1dcc23186e501ce0fc43a483c711de0acc056801a802b529400180250022003400580d506420e541e19179002a0c34656401580a606da008c58f00150036005858f0006002ca52802502c2119433f808b045e02fc0b28e890b0e3c0408e858b03d2108471a80c301aa15c4006804508da12544409163048a145a006c00300160584232867f294a009416d805f1095000e005858f0046002c06a80eb000600344e8858b00220f1c00e82ab03ea06fa008c00b001a161c07589d100f2000c0088069037d004600580d500320554006867f004a089c00190e7005205ac5ae85870b16008c07589d100f204e402e8749006a01bc0348910801b000c011800b01d60034008807f02a2154c8d780b5235a010403094cd20f500460068003003200948738011002a04a4754816902da3a8a00ac0030016035400c8025001a439c2c583610022007c6a18423004600740dc83c7054632ac64885870e7e00540998021187a37b2010c00b128215c400c90e71956059c7c480211e89005600580230e7e03540dc894106c2350c21183c7054632442b8801502d205b47b38f3d004304741059148802b3244012801502d604fa00ac0151bd5007e00580d502aa0f1c0758aa10046162c001801d053e012c3ae809b0a7e0084054803301d1005608e800b06c2108406a83c70546377c011873f0ae2350c0dc820b12824522008c019004a439c06f8029044e05ac0b6806c801b000c00580d50032009487383c322f2367c06f400380063eb400640038022002c06a8019243603aca0980230e7e055401290e706d6000c2a9853f0b16161c3a9805d235a018483d870b05a247ec18383210e664fc44a0867f0016161c2c5802f0ae2006401290e703ee32cc74080db068a224c4268ff501a2440401b8ee080070db4008800b01aa15c400c921b01d6504c1bf80230e7e00948738b5d02a201fc099813b0b26292c2c58587008a050c109848900f611b46f784210d4a000c03980b1002a41b40168cab29dd004600580d50032486c07594130046055441c800d06da0dac00894af02a2021c03f858b008a007c90580990d3e0b14015821b1dde065a00fd07b0312040c13c81c6802320e4006836b001603542b88019243603aca0980230e7e055401290e70aa614fc2a0858b0b0e46bc3a984891d0201ec648813b00e6108410b801f20f6062431d80110a2e1ccc6558056803f154c8d7873f0ae21c64037873304fe25046309148801b002c06a85710032486c075941300461cfc0aa802521ce004c0a98d9f22f2542438c83170b0e154c29f8015001a16a200cc0050015000e00185490a21002e011801f003200940d480f90ede002c7d5879f0026529416d827b0cfe04940cf8027063a4c14040810701123bac02340278032004c0f8873101f1007e013801900260c5c38c80f90ede1cc42d4853f02a5006600c801f001600c6097870b00621cd43a888d0806301d416884bf11a1007e00c812f0e1601340d48013062a007c07c876f0e6216a405086e50c7612fc26193730e7e2dfca4a82091fd63f847f48f991da616b45f185031c8a28347f1401f8032004c18a812f0e1601340d4809301f21d345bf876f0b521b9425b801f00264904104803100760e2c58b8b9711e20a24878815d0a6900ee0b181b5051100c62d18082803303e40d4873f0ede002c39880130e3218b45708763004a529401d803100322d8c5b88b1102561964102403b804a004c18381b51a6e06541c5813d05ce2dc45e383ab0e5e04140248ebd1da229c463a4031804a002c0188b6316e204ac1c595ac80631a7400580130ede)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33059 : (runProg 6 (evenMask 217) (s33059,get4 s33059 0) p33059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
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
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h74 h78 h79 h91 h96 h102 h106 h110 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s33059 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z7828 u110 110),(R u1 Z4 1)⟩,⟨(R Z969 u91 91),(R Z4778 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1802,(R (R Z5647 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2693,(R Z6835 u110 110),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z213 65),Z3691,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1123,(R Z4896 u78 78),Z1123,Z1123⟩,⟨(R u111 Z2011 111),Z6054,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2817 53),Z7022,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),Z3881,(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R u121 Z1279 121),Z5144,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2234 111),(R Z6336 u110 110),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z2951 57),Z7302,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z717,(R (R Z4444 u32 32) u96 96),Z717,Z717⟩,⟨Z1505,(R Z5484 u91 91),Z1505,Z1505⟩,⟨(R (R Z2478 u47 47) u64 64),Z6562,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R Z3182 u64 64),Z7472,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R Z4811 u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z5802,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),Z6904,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z291,Z3741,Z291,Z291⟩,⟨Z1158,(R Z4972 u79 79),Z1158,Z1158⟩,⟨(R u102 Z2060 102),Z6182,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2857,Z7191,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z564 4),(R Z4024 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u74 Z1331 74),(R (R Z5241 u32 32) u96 96),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2274,Z6406,Z2274,Z2274⟩,⟨(R u57 Z3002 57),(R Z7366 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z783 u32 32),Z4520,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5520 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6660 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u111 Z3256 111),(R Z7574 u110 110),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3574,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5854,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2741 117),Z6926,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3789,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1179,(R Z5021 u79 79),Z1179,Z1179⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6238,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2908,Z7242,Z2908,Z2908⟩⟩,⟨⟨Z605,(R (R Z4137 u32 32) u96 96),Z605,Z605⟩,⟨(R Z1415 u32 32),(R (R Z5344 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 Z2336 111),Z6466,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3072,Z7417,Z3072,Z3072⟩⟩,⟨⟨Z859,Z4656,Z859,Z859⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5606 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2610,Z6751,Z2610,Z2610⟩,⟨(R u128 (R Z3316 u96 96) 128),Z7646,(R u128 (R Z3316 u96 96) 128),(R u128 (R Z3316 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3632,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1101,(R Z4876 u78 78),Z1101,Z1101⟩,⟨(R (R u102 Z1971 102) u110 110),Z5994,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u53 Z2762 53),Z6973,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3858,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1224,Z5086,Z1224,Z1224⟩,⟨Z2189,Z6286,Z2189,Z2189⟩,⟨(R u121 Z2934 121),Z7273,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z660,(R Z4348 u91 91),Z660,Z660⟩,⟨Z1473,Z5417,Z1473,Z1473⟩,⟨(R u111 Z2441 111),(R Z6518 u110 110),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3098,Z7442,Z3098,Z3098⟩⟩,⟨⟨(R Z914 u66 66),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1715,(R (R Z5631 u32 32) u96 96),Z1715,Z1715⟩,⟨Z2663,Z6781,Z2663,Z2663⟩,⟨Z3373,(R Z7744 u110 110),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3467,(R Z7844 u110 110),(R u1 Z11 1)⟩,⟨(R u4 Z978 4),(R Z4793 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,(R (R Z5651 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2701,Z6843,Z2701,Z2701⟩⟩,⟨⟨Z225,Z3722,Z225,Z225⟩,⟨Z1127,(R Z4900 u78 78),Z1127,Z1127⟩,⟨(R u111 Z2020 111),Z6066,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2821 53),Z7173,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z515,Z3885,Z515,Z515⟩,⟨Z1290,Z5183,Z1290,Z1290⟩,⟨Z2248,Z6357,Z2248,Z2248⟩,⟨(R u121 Z2974 121),(R Z7316 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4449 u32 32) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1509,(R Z5494 u91 91),Z1509,Z1509⟩,⟨(R u111 Z2487 111),Z6594,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R Z3209 u110 110),(R Z7479 u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3540,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z4820 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),Z5811,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),Z6908,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z304,Z3756,Z304,Z304⟩,⟨Z1163,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1163,Z1163⟩,⟨(R u102 Z2068 102),Z6196,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z2881 u64 64),Z7196,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4040 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1347,Z5305,Z1347,Z1347⟩,⟨(R u106 Z2284 106),Z6418,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z3012 57),Z7381,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4600,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1564,Z5559,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6682,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u128 Z3295 128),Z7586,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3582,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 Z1065 117),(R Z4853 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),Z5962,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2747 117),Z6933,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3806,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1183,(R Z5034 u79 79),Z1183,Z1183⟩,⟨(R u121 Z2123 121),Z6253,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),Z7248,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z615,Z4228,Z615,Z615⟩,⟨Z1436,(R (R Z5349 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2358,(R Z6480 u110 110),Z2358,Z2358⟩,⟨(R u128 Z3083 128),Z7423,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z882,Z4680,Z882,Z882⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5619 u32 32) u96 96),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2634,Z6764,Z2634,Z2634⟩,⟨Z3327,Z7673,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3639,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1105,(R Z4882 u78 78),Z1105,Z1105⟩,⟨(R (R u102 Z1975 102) u110 110),Z6010,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u117 Z2783 117),Z6982,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3862,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1232 u96 96),(R (R Z5102 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 Z2216 111),Z6305,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2938 121),(R Z7279 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z667,(R (R Z4369 u32 32) u96 96),Z667,Z667⟩,⟨Z1478,(R Z5430 u91 91),Z1478,Z1478⟩,⟨(R u111 (R Z2450 u79 79) 111),Z6537,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7449 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z924,(R (R Z4747 u78 78) u79 79),Z924,Z924⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z5635 u32 32) u96 96),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2668,Z6787,Z2668,Z2668⟩,⟨Z3382,(R Z7759 u110 110),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R (R Z4799 u78 78) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,Z5727,Z1818,Z1818⟩,⟨Z2710,(R Z6859 u110 110),Z2710,Z2710⟩⟩,⟨⟨(R Z251 u38 38),Z3729,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1135,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1135,Z1135⟩,⟨Z2030,Z6082,Z2030,Z2030⟩,⟨(R u117 Z2835 117),Z7178,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3954,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1311 u10 10),(R (R (R Z5209 u32 32) u91 91) u96 96),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2265 u42 42),Z6370,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7337,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z759,(R (R Z4456 u32 32) u96 96),Z759,Z759⟩,⟨Z1519,(R (R Z5512 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u128 Z2497 128),(R Z6614 u110 110),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7510,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3547,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),Z5826,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),(R Z6913 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3763,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1169,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1169,Z1169⟩,⟨Z2073,Z6206,Z2073,Z2073⟩,⟨(R u128 Z2894 128),Z7205,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1364,(R Z5326 u91 91),Z1364,Z1364⟩,⟨Z2313,(R Z6434 u110 110),Z2313,Z2313⟩,⟨(R u121 Z3026 121),(R Z7393 u110 110),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z811,Z4620,Z811,Z811⟩,⟨Z1568,Z5568,Z1568,Z1568⟩,⟨Z2582,Z6718,Z2582,Z2582⟩,⟨(R u128 Z3302 128),Z7618,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3589,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1076,(R Z4857 u78 78),Z1076,Z1076⟩,⟨(R u117 Z1917 117),Z5972,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),Z6937,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3828,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1207 u32 32),(R Z5044 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2164 106),Z6258,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2926 57),Z7252,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4248,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5369,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u111 Z2428 111),Z6496,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3088,Z7428,Z3088,Z3088⟩⟩,⟨⟨Z890,Z4697,Z890,Z890⟩,⟨(R u1 Z1672 1),(R (R Z5623 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,Z6769,Z2645,Z2645⟩,⟨Z3341,(R Z7693 u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3645,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1113,(R Z4886 u78 78),Z1113,Z1113⟩,⟨(R Z1998 u47 47),Z6034,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6990,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3873,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z5118 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2222 111),Z6312,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2942 121),Z7293,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z675 u10 10),(R (R Z4428 u32 32) u96 96),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1487,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1487,Z1487⟩,⟨Z2454,Z6545,Z2454,Z2454⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7455,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z941,(R (R Z4753 u78 78) u91 91),Z941,Z941⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5639 u32 32) u96 96),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2672,(R Z6802 u110 110),Z2672,Z2672⟩,⟨Z3390,(R Z7783 u110 110),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R (R Z4807 u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),Z5743,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2716,(R Z6874 u110 110),Z2716,Z2716⟩⟩,⟨⟨(R u102 Z264 102),Z3735,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1153,(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),Z1153,Z1153⟩,⟨Z2055,Z6172,Z2055,Z2055⟩,⟨(R u117 Z2845 117),Z7183,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u74 Z1322 74),(R (R Z5236 u32 32) u96 96),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u106 Z2269 106),(R Z6386 u110 110),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7353,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z773,(R (R Z4464 u32 32) u96 96),Z773,Z773⟩,⟨Z1535,(R (R Z5516 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2507,(R Z6638 u110 110),Z2507,Z2507⟩,⟨(R u128 Z3244 128),(R Z7527 u110 110),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3564,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1871,Z5842,Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z6921,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3780,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1175,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1175,Z1175⟩,⟨(R u57 Z2095 57),(R Z6220 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2902 128),Z7228,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z599,(R Z4104 u79 79),Z599,Z599⟩,⟨Z1397,Z5338,Z1397,Z1397⟩,⟨Z2320,Z6453,Z2320,Z2320⟩,⟨(R u121 Z3037 121),Z7411,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4636,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1572,(R (R Z5600 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2601,Z6725,Z2601,Z2601⟩,⟨(R u128 (R Z3312 u96 96) 128),Z7634,(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3595,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1093,(R Z4872 u78 78),Z1093,Z1093⟩,⟨(R u102 Z1962 102),Z5985,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2755 53),Z6941,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3835,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1212,(R (R Z5060 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6270,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u121 Z2930 121),Z7259,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4317 u32 32) u91 91) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1469,Z5407,Z1469,Z1469⟩,⟨(R u111 Z2433 111),Z6509,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3092,Z7435,Z3092,Z3092⟩⟩,⟨⟨Z901,Z4720,Z901,Z901⟩,⟨(R u65 Z1700 65),(R (R Z5627 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z6775 u110 110),Z2649,Z2649⟩,⟨Z3355,(R Z7723 u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3684,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1117,(R Z4892 u78 78),Z1117,Z1117⟩,⟨Z2007,Z6042,Z2007,Z2007⟩,⟨(R u53 Z2807 53),Z7004,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3877,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),(R (R Z5123 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u111 Z2228 111),Z6322,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z2946,Z7297,Z2946,Z2946⟩⟩,⟨⟨Z710,(R (R Z4439 u32 32) u96 96),Z710,Z710⟩,⟨Z1497,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1497,Z1497⟩,⟨Z2472,(R Z6553 u110 110),Z2472,Z2472⟩,⟨Z3177,(R Z7464 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R Z964 u91 91),(R Z4767 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1787,(R (R Z5643 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2681,Z6820,Z2681,Z2681⟩,⟨Z3427,Z7818,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R Z7833 u110 110),(R u1 Z5 1)⟩,⟨Z970,(R Z4779 u78 78),Z970,Z970⟩,⟨Z1805,(R (R Z5648 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2694,Z6839,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z214 65),Z3694,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1124,(R Z4897 u78 78),Z1124,Z1124⟩,⟨(R u111 Z2012 111),Z6058,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2818 53),(R Z7023 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z493,Z3882,Z493,Z493⟩,⟨(R u121 Z1280 121),Z5158,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,Z6342,Z2235,Z2235⟩,⟨(R u57 Z2953 57),(R Z7303 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z719,(R (R Z4445 u32 32) u96 96),Z719,Z719⟩,⟨Z1506,(R Z5488 u91 91),Z1506,Z1506⟩,⟨(R (R Z2479 u47 47) u64 64),Z6570,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3183,Z7474,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R (R Z4812 u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),Z5804,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2723 53),Z6905,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z301,Z3743,Z301,Z301⟩,⟨Z1160,(R Z4975 u79 79),Z1160,Z1160⟩,⟨Z2062,Z6190,Z2062,Z2062⟩,⟨Z2859,Z7192,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z566 4),(R Z4027 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u74 Z1334 74),(R (R Z5245 u32 32) u96 96),(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨(R u106 Z2279 106),Z6409,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3003 57),Z7368,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z784 u32 32),Z4528,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1551 u78 78),Z5534,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6666,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u128 Z3291 128),Z7576,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3575,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5865,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2742 117),(R Z6928 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3794,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1180,(R Z5026 u79 79),Z1180,Z1180⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6242,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2914 57),Z7243,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z606,(R (R Z4140 u32 32) u96 96),Z606,Z606⟩,⟨(R Z1419 u32 32),(R (R Z5345 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2346 u110 110),Z6470,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3073 u64 64),Z7418,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z864,Z4660,Z864,Z864⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5607 u32 32) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2611,Z6754,Z2611,Z2611⟩,⟨Z3317,(R Z7648 u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3633,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1102,(R Z4879 u78 78),Z1102,Z1102⟩,⟨(R (R u102 Z1972 102) u110 110),Z5998,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u117 Z2780 117),Z6976,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3859,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1229 u96 96),Z5087,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2198,Z6294,Z2198,Z2198⟩,⟨(R u121 Z2935 121),(R Z7274 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z661,(R Z4352 u91 91),Z661,Z661⟩,⟨Z1474,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1474,Z1474⟩,⟨(R u111 Z2444 111),Z6526,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3102,Z7444,Z3102,Z3102⟩⟩,⟨⟨(R Z915 u66 66),(R (R Z4744 u78 78) u79 79),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5632 u32 32) u96 96),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2665,Z6782,Z2665,Z2665⟩,⟨Z3375,(R Z7750 u110 110),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3469,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R Z4794 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,(R (R Z5652 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2703,(R Z6844 u110 110),Z2703,Z2703⟩⟩,⟨⟨Z228,Z3725,Z228,Z228⟩,⟨Z1128,(R Z4901 u78 78),Z1128,Z1128⟩,⟨(R u111 Z2021 111),Z6070,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2822 53),Z7175,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z517,Z3886,Z517,Z517⟩,⟨Z1293,Z5188,Z1293,Z1293⟩,⟨Z2252,Z6358,Z2252,Z2252⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7323,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z730 u47 47),(R (R Z4452 u32 32) u96 96),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1510,(R Z5500 u91 91),Z1510,Z1510⟩,⟨(R u128 (R u111 Z2488 111) 128),Z6602,(R u128 (R u111 Z2488 111) 128),(R u128 (R u111 Z2488 111) 128)⟩,⟨Z3211,Z7481,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3543,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u68 Z1016 68),(R Z4822 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),Z5813,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2727 53),Z6910,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z306,Z3758,Z306,Z306⟩,⟨Z1164,(R (R (R Z4983 u32 32) u79 79) u96 96),Z1164,Z1164⟩,⟨(R u102 Z2070 102),Z6198,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2883 u64 64),Z7197,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4044 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1349,Z5312,Z1349,Z1349⟩,⟨Z2293,Z6422,Z2293,Z2293⟩,⟨(R u57 Z3013 57),(R Z7384 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4604,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1565,Z5560,Z1565,Z1565⟩,⟨Z2560,(R Z6694 u110 110),Z2560,Z2560⟩,⟨(R u128 Z3296 128),Z7588,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3583,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R Z4854 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1911 117),Z5966,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2748 117),Z6934,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3823,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1186,(R Z5040 u79 79),Z1186,Z1186⟩,⟨(R u121 Z2125 121),Z6254,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),Z7249,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z644,Z4232,Z644,Z644⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5350 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2364,Z6486,Z2364,Z2364⟩,⟨(R u128 Z3084 128),Z7424,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z885,Z4681,Z885,Z885⟩,⟨Z1659,(R (R Z5620 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2635,Z6766,Z2635,Z2635⟩,⟨Z3331,(R Z7674 u110 110),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3641,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1107,(R Z4883 u78 78),Z1107,Z1107⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6014 u110 110),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2784 117),Z6983,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3864,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1233 u96 96),Z5111,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2217,Z6306,Z2217,Z2217⟩,⟨(R u121 Z2939 121),(R Z7283 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z668,(R (R Z4371 u32 32) u96 96),Z668,Z668⟩,⟨Z1479,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1479,Z1479⟩,⟨(R u111 (R Z2451 u79 79) 111),Z6538,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7451,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z935,(R (R Z4748 u78 78) u79 79),Z935,Z935⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R Z5636 u32 32) u96 96),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2669,Z6788,Z2669,Z2669⟩,⟨Z3384,(R Z7764 u110 110),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z5730,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2713,(R Z6865 u110 110),Z2713,Z2713⟩⟩,⟨⟨(R Z253 u38 38),Z3730,(R Z253 u38 38),(R Z253 u38 38)⟩,⟨Z1137,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1137,Z1137⟩,⟨Z2038,(R Z6086 u110 110),Z2038,Z2038⟩,⟨(R u117 Z2836 117),Z7179,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3958,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1313 u10 10),(R Z5220 u91 91),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R Z2266 u42 42),Z6374,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2979 121),(R Z7339 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z760,(R (R Z4457 u32 32) u96 96),Z760,Z760⟩,⟨Z1520,(R (R Z5513 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2498,Z6622,Z2498,Z2498⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7518 u110 110),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3548,Z88,Z88⟩,⟨(R u53 Z1030 53),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1862 68),Z5838,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),Z6915,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3775,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1172,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1172,Z1172⟩,⟨Z2076,Z6210,Z2076,Z2076⟩,⟨(R u128 Z2896 128),Z7217,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4092 u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1367,(R (R Z5327 u32 32) u96 96),Z1367,Z1367⟩,⟨(R Z2316 u47 47),Z6442,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 Z3027 121),Z7401,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4624,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1569,Z5571,Z1569,Z1569⟩,⟨Z2585,Z6719,Z2585,Z2585⟩,⟨(R u128 Z3304 128),(R Z7619 u110 110),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3591,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1087,(R Z4869 u78 78),Z1087,Z1087⟩,⟨(R u102 Z1951 102),Z5974,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2752 117),Z6938,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3829,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1208 u32 32),(R Z5045 u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6260,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u57 Z2927 57),(R Z7253 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4261 u32 32) u96 96),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R Z1446 u96 96),Z5386,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u111 Z2429 111),Z6498,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R u128 Z3089 128),Z7429,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z895,Z4700,Z895,Z895⟩,⟨(R u1 Z1674 1),(R (R Z5624 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2646,Z6770,Z2646,Z2646⟩,⟨Z3351,Z7699,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3647,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1114,(R Z4889 u78 78),Z1114,Z1114⟩,⟨(R Z2001 u47 47),Z6036,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2788 117),Z6992,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3874,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z5119 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2223,Z6314,Z2223,Z2223⟩,⟨(R u121 Z2943 121),Z7294,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z706,(R (R Z4433 u32 32) u96 96),Z706,Z706⟩,⟨Z1490,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1490,Z1490⟩,⟨Z2465,Z6546,Z2465,Z2465⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7456,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z942,(R (R (R Z4755 u32 32) u78 78) u96 96),Z942,Z942⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5640 u32 32) u96 96),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2673,Z6809,Z2673,Z2673⟩,⟨Z3422,(R Z7787 u110 110),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R (R Z4808 u78 78) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),Z5746,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2717,(R Z6879 u110 110),Z2717,Z2717⟩⟩,⟨⟨(R u102 Z270 102),Z3737,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1155,(R (R Z4957 u79 79) u91 91),Z1155,Z1155⟩,⟨(R Z2056 u38 38),Z6174,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2846 117),(R Z7184 u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4005 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1325,(R (R Z5238 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u106 Z2270 106),(R Z6388 u110 110),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2999,(R Z7358 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4465 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1544,(R (R Z5517 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6646,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u128 (R u111 Z3245 111) 128),(R Z7535 u110 110),(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3566,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1885 53),Z5843,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),Z6922,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z334,Z3784,Z334,Z334⟩,⟨Z1176,(R Z5005 u79 79),Z1176,Z1176⟩,⟨(R u57 Z2100 57),Z6226,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 Z2903 128),Z7229,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z600,(R Z4108 u79 79),Z600,Z600⟩,⟨Z1398,Z5339,Z1398,Z1398⟩,⟨(R Z2321 u47 47),Z6454,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 Z3039 121),Z7412,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4640,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1573,(R (R Z5601 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2602,(R Z6727 u110 110),Z2602,Z2602⟩,⟨(R u128 (R Z3313 u96 96) 128),(R Z7639 u110 110),(R u128 (R Z3313 u96 96) 128),(R u128 (R Z3313 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3596,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1097,(R Z4873 u78 78),Z1097,Z1097⟩,⟨(R u102 Z1963 102),Z5986,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2757 53),(R Z6942 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3837,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1215,Z5074,Z1215,Z1215⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6274,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u121 Z2931 121),Z7260,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z654,(R (R (R Z4320 u32 32) u91 91) u96 96),Z654,Z654⟩,⟨Z1470,Z5408,Z1470,Z1470⟩,⟨(R u111 Z2435 111),Z6510,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R u128 Z3095 128),Z7438,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z908,Z4724,Z908,Z908⟩,⟨(R u65 Z1703 65),(R (R Z5628 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z6777,Z2660,Z2660⟩,⟨Z3357,Z7733,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3686,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1118,(R Z4893 u78 78),Z1118,Z1118⟩,⟨(R u111 Z2008 111),Z6044,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2808 53),(R Z7005 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z3878,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u121 Z1268 121),(R (R Z5124 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,Z6326,Z2230,Z2230⟩,⟨(R u57 Z2947 57),Z7298,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z711,(R (R Z4440 u32 32) u96 96),Z711,Z711⟩,⟨Z1498,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1498,Z1498⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6554 u110 110),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R Z3179 u64 64),Z7468,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z966,(R (R (R Z4771 u32 32) u78 78) u96 96),Z966,Z966⟩,⟨Z1788,(R (R Z5644 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2684,Z6823,Z2684,Z2684⟩,⟨Z3428,(R Z7819 u110 110),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,Z7835,(R u1 Z6 1)⟩,⟨(R u4 Z973 4),(R Z4780 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1808,(R (R Z5649 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2695,Z6841,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z218 65),Z3696,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1125,(R Z4898 u78 78),Z1125,Z1125⟩,⟨(R u111 Z2014 111),Z6061,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2819 53),(R Z7027 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨(R Z1282 u91 91),Z5161,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2239,Z6350,Z2239,Z2239⟩,⟨(R u57 Z2955 57),Z7305,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z722,(R (R Z4447 u32 32) u96 96),Z722,Z722⟩,⟨Z1507,(R Z5490 u91 91),Z1507,Z1507⟩,⟨(R u111 Z2485 111),Z6578,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨(R u128 Z3197 128),(R Z7475 u110 110),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),Z5807,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),Z6906,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z302,Z3745,Z302,Z302⟩,⟨Z1161,(R Z4977 u79 79),Z1161,Z1161⟩,⟨Z2066,Z6193,Z2066,Z2066⟩,⟨Z2878,Z7193,Z2878,Z2878⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R Z4028 u78 78),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1336,(R (R Z5246 u32 32) u96 96),Z1336,Z1336⟩,⟨(R u106 Z2280 106),Z6410,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3010 57),(R Z7373 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4592,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5538,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6674 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u128 Z3292 128),Z7578,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3579,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),(R Z4850 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5914,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2744 117),Z6930,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3799,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1181,(R Z5028 u79 79),Z1181,Z1181⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6246,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2916 57),(R Z7244 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z607,(R (R Z4204 u32 32) u96 96),Z607,Z607⟩,⟨(R Z1420 u32 32),(R (R Z5346 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2351,Z6474,Z2351,Z2351⟩,⟨(R Z3074 u64 64),(R Z7419 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z873,Z4669,Z873,Z873⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5617 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2613,Z6755,Z2613,Z2613⟩,⟨Z3319,(R Z7656 u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3635,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1103,(R Z4880 u78 78),Z1103,Z1103⟩,⟨(R u102 Z1973 102),Z6002,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 Z2781 117),Z6977,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z387,Z3860,Z387,Z387⟩,⟨(R Z1230 u96 96),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2212 u47 47),Z6298,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2936 121),Z7276,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z662,(R Z4356 u91 91),Z662,Z662⟩,⟨Z1475,(R Z5424 u91 91),Z1475,Z1475⟩,⟨(R u111 Z2448 111),Z6533,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7447,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z916 u66 66),(R (R Z4745 u78 78) u79 79),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R Z1736 u42 42),(R (R Z5633 u32 32) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2666,Z6783,Z2666,Z2666⟩,⟨Z3376,Z7754,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3470,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R Z4795 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1816,Z5725,Z1816,Z1816⟩,⟨Z2706,Z6846,Z2706,Z2706⟩⟩,⟨⟨Z249,Z3726,Z249,Z249⟩,⟨Z1129,(R Z4902 u78 78),Z1129,Z1129⟩,⟨(R u111 Z2023 111),Z6074,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2833 117),Z7176,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3930,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1299,Z5192,Z1299,Z1299⟩,⟨(R Z2263 u42 42),Z6361,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 Z2976 121),(R Z7328 u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z731 u47 47),(R (R Z4453 u32 32) u96 96),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1517,(R Z5508 u91 91),Z1517,Z1517⟩,⟨(R u111 Z2489 111),Z6606,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7484 u110 110),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3545,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R Z4824 u78 78),Z1018,Z1018⟩,⟨(R u68 Z1854 68),Z5819,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),Z6911,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z317,Z3759,Z317,Z317⟩,⟨Z1165,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1165,Z1165⟩,⟨(R u102 Z2071 102),Z6200,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u128 Z2890 128),(R Z7198 u110 110),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R (R (R Z4069 u32 32) u79 79) u96 96),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1358,(R Z5313 u91 91),Z1358,Z1358⟩,⟨Z2295,Z6426,Z2295,Z2295⟩,⟨(R u57 Z3014 57),Z7386,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4608,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1566,Z5564,Z1566,Z1566⟩,⟨Z2576,Z6715,Z2576,Z2576⟩,⟨(R u128 Z3298 128),(R Z7593 u110 110),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3585,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R Z4855 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),Z5968,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2749 117),Z6935,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3826,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1203 u32 32),(R Z5041 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),Z6256,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2921 57),Z7250,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z645,Z4240,Z645,Z645⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5351 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6493,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u128 Z3085 128),Z7425,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z887,Z4684,Z887,Z887⟩,⟨(R u1 Z1663 1),(R (R Z5621 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z6767,Z2639,Z2639⟩,⟨Z3337,(R Z7678 u110 110),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3642,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1108,(R Z4884 u78 78),Z1108,Z1108⟩,⟨Z1977,(R Z6016 u110 110),Z1977,Z1977⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6985,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3866,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1234 u96 96),Z5113,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2220 111),Z6309,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2940 121),Z7285,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z672,Z4377,Z672,Z672⟩,⟨Z1481,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1481,Z1481⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6541,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7453,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z938,(R (R Z4750 u78 78) u79 79),Z938,Z938⟩,⟨(R u102 Z1744 102),(R (R Z5637 u32 32) u96 96),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2670,(R Z6789 u110 110),Z2670,Z2670⟩,⟨Z3385,(R Z7772 u110 110),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z989 4),(R (R Z4804 u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),Z5731,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2714,Z6869,Z2714,Z2714⟩⟩,⟨⟨(R Z254 u38 38),Z3732,(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1146,(R Z4933 u79 79),Z1146,Z1146⟩,⟨(R Z2052 u38 38),Z6094,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2843 117),Z7181,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u74 Z1317 74),(R (R Z5222 u32 32) u96 96),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2267,Z6378,Z2267,Z2267⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7344,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z762,(R (R Z4460 u32 32) u96 96),Z762,Z762⟩,⟨Z1531,(R (R Z5514 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u128 Z2499 128),Z6630,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨(R Z3237 u47 47),Z7520,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3550,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),Z5839,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),Z6917,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z330,Z3776,Z330,Z330⟩,⟨Z1173,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1173,Z1173⟩,⟨Z2081,Z6214,Z2081,Z2081⟩,⟨(R u128 Z2899 128),Z7220,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4096 u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1394,Z5333,Z1394,Z1394⟩,⟨(R Z2318 u47 47),Z6449,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 Z3028 121),Z7402,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4628,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1570,Z5583,Z1570,Z1570⟩,⟨Z2599,Z6721,Z2599,Z2599⟩,⟨(R u128 Z3307 128),Z7625,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3593,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,(R Z4870 u78 78),Z1088,Z1088⟩,⟨(R u102 Z1954 102),Z5978,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2753,Z6939,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z366 68),Z3830,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1209,(R Z5048 u79 79),Z1209,Z1209⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6262,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u57 Z2928 57),Z7255,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4309,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1447,Z5393,Z1447,Z1447⟩,⟨(R u111 Z2430 111),Z6502,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R u128 Z3090 128),(R Z7430 u110 110),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z897,Z4704,Z897,Z897⟩,⟨(R u65 Z1689 65),(R (R Z5625 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,Z6773,Z2647,Z2647⟩,⟨Z3352,(R Z7701 u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3651,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1115,(R Z4890 u78 78),Z1115,Z1115⟩,⟨(R Z2003 u47 47),Z6038,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z6997 u110 110),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3875,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z5120 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,Z6316,Z2224,Z2224⟩,⟨(R u121 Z2944 121),Z7295,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z707,(R (R Z4436 u32 32) u96 96),Z707,Z707⟩,⟨Z1495,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1495,Z1495⟩,⟨Z2467,Z6549,Z2467,Z2467⟩,⟨Z3158,(R Z7457 u110 110),Z3158,Z3158⟩⟩,⟨⟨Z944,(R Z4763 u78 78),Z944,Z944⟩,⟨Z1765,(R (R Z5641 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2675,(R Z6814 u110 110),Z2675,Z2675⟩,⟨Z3424,Z7789,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R (R Z4809 u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z5749,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2718,Z6901,Z2718,Z2718⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z3738,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1156,(R (R Z4959 u79 79) u91 91),Z1156,Z1156⟩,⟨(R u102 Z2058 102),Z6176,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u117 Z2847 117),Z7189,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4008 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u74 Z1326 74),(R (R Z5239 u32 32) u96 96),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u106 Z2271 106),Z6394,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3000 57),Z7364,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z780,(R (R Z4467 u32 32) u96 96),Z780,Z780⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5518 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6654,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u128 Z3246 128),Z7567,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3568,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1888 53),Z5845,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2739 117),Z6923,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3786,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1177,(R Z5006 u79 79),Z1177,Z1177⟩,⟨(R u57 Z2102 57),Z6234,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2904,Z7238,Z2904,Z2904⟩⟩,⟨⟨Z602,(R Z4112 u79 79),Z602,Z602⟩,⟨Z1403,(R (R Z5341 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u111 Z2332 111),Z6458,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R Z3050 u91 91),Z7413,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u65 Z851 65),Z4644,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1594,(R (R Z5604 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2607,Z6748,Z2607,Z2607⟩,⟨(R u128 (R Z3314 u96 96) 128),Z7641,(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3613,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1098,(R Z4874 u78 78),Z1098,Z1098⟩,⟨(R u102 Z1966 102),Z5989,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2758 53),Z6944,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3841,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1218,(R (R Z5075 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6278 u110 110),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 Z2932 121),(R Z7261 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z655,(R Z4328 u91 91),Z655,Z655⟩,⟨Z1471,Z5411,Z1471,Z1471⟩,⟨(R u111 Z2438 111),Z6514,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R u128 Z3096 128),Z7439,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z911 u66 66),(R (R (R Z4736 u78 78) u79 79) u91 91),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1706,(R (R Z5629 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2661,Z6779,Z2661,Z2661⟩,⟨Z3359,(R Z7737 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3689,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1119,(R Z4894 u78 78),Z1119,Z1119⟩,⟨Z2009,Z6046,Z2009,Z2009⟩,⟨(R u53 Z2809 53),Z7007,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z3879,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u121 Z1270 121),(R (R Z5125 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2232 111),Z6330,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z2948 57),Z7300,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z713,(R (R Z4441 u32 32) u96 96),Z713,Z713⟩,⟨Z1499,(R Z5460 u91 91),Z1499,Z1499⟩,⟨(R Z2476 u47 47),(R Z6556 u110 110),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨(R Z3180 u64 64),Z7469,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z967 u91 91),(R Z4773 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1789,(R (R Z5645 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2689,(R Z6825 u110 110),Z2689,Z2689⟩,⟨Z3430,Z7821,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3465,(R Z7838 u110 110),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,(R (R Z5650 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2697,Z6842,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z219 65),Z3719,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1126,(R Z4899 u78 78),Z1126,Z1126⟩,⟨(R u111 Z2018 111),Z6062,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2820 53),(R Z7032 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z514,Z3884,Z514,Z514⟩,⟨Z1288,Z5168,Z1288,Z1288⟩,⟨Z2242,Z6354,Z2242,Z2242⟩,⟨(R u121 Z2973 121),Z7310,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z4448 u32 32) u96 96),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1508,(R Z5493 u91 91),Z1508,Z1508⟩,⟨(R u128 (R u111 Z2486 111) 128),(R Z6586 u110 110),(R u128 (R u111 Z2486 111) 128),(R u128 (R u111 Z2486 111) 128)⟩,⟨(R u128 Z3199 128),Z7477,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z4819 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),Z5808,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z6907,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z303,Z3746,Z303,Z303⟩,⟨Z1162,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1162,Z1162⟩,⟨(R u102 Z2067 102),Z6194,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2880 u64 64),Z7195,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4032 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1346,Z5263,Z1346,Z1346⟩,⟨(R u106 Z2282 106),Z6414,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3011 57),(R Z7379 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4596,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1553,Z5555,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6676 u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u128 Z3293 128),Z7579,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3581,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),(R Z4852 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5954,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2745 117),Z6932,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3803,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,(R Z5029 u79 79),Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z6250,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2917 57),Z7246,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z609,Z4224,Z609,Z609⟩,⟨Z1435,(R (R Z5348 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2352,(R Z6478 u110 110),Z2352,Z2352⟩,⟨(R Z3075 u64 64),Z7421,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z877,Z4676,Z877,Z877⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z5618 u32 32) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2623,(R Z6760 u110 110),Z2623,Z2623⟩,⟨Z3325,Z7668,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3637,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1104,(R Z4881 u78 78),Z1104,Z1104⟩,⟨(R (R u102 Z1974 102) u110 110),Z6006,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z6978 u110 110),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3861,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1231,(R Z5095 u91 91),Z1231,Z1231⟩,⟨(R Z2215 u47 47),Z6302,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2937 121),Z7278,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z666,(R Z4364 u91 91),Z666,Z666⟩,⟨Z1476,(R Z5429 u91 91),Z1476,Z1476⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6534,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7448,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z917,(R (R Z4746 u78 78) u79 79),Z917,Z917⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5634 u32 32) u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2667,Z6784,Z2667,Z2667⟩,⟨Z3378,(R Z7755 u110 110),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3471,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R Z4798 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1817,Z5726,Z1817,Z1817⟩,⟨Z2707,(R Z6852 u110 110),Z2707,Z2707⟩⟩,⟨⟨(R Z250 u38 38),Z3727,(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1134,(R Z4903 u78 78),Z1134,Z1134⟩,⟨Z2026,Z6078,Z2026,Z2026⟩,⟨(R u117 Z2834 117),Z7177,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3950,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1310,(R (R Z5195 u32 32) u96 96),Z1310,Z1310⟩,⟨(R Z2264 u42 42),Z6362,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2977 121),Z7334,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z758,(R (R Z4455 u32 32) u96 96),Z758,Z758⟩,⟨Z1518,(R (R Z5510 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u128 (R u111 Z2490 111) 128),Z6610,(R u128 (R u111 Z2490 111) 128),(R u128 (R u111 Z2490 111) 128)⟩,⟨(R Z3233 u64 64),Z7501,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3546,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z4825 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1857 68),Z5822,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),Z6912,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z323,Z3762,Z323,Z323⟩,⟨Z1167,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1167,Z1167⟩,⟨(R u102 Z2072 102),Z6202,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u128 Z2893 128),Z7200,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R (R Z4071 u32 32) u79 79) u96 96),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1363,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1363,Z1363⟩,⟨Z2304,Z6430,Z2304,Z2304⟩,⟨(R u57 Z3015 57),(R Z7388 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4616,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1567,Z5566,Z1567,Z1567⟩,⟨Z2581,Z6716,Z2581,Z2581⟩,⟨(R u128 Z3301 128),(R Z7601 u110 110),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3586,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1070,(R Z4856 u78 78),Z1070,Z1070⟩,⟨(R u117 Z1914 117),Z5970,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),Z6936,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3827,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1205,(R Z5042 u79 79),Z1205,Z1205⟩,⟨(R u121 Z2128 121),Z6257,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2922 57),Z7251,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4244,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1443 u91 91) u96 96),Z5365,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6494,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3086,Z7427,Z3086,Z3086⟩⟩,⟨⟨Z888,Z4688,Z888,Z888⟩,⟨(R u1 Z1668 1),(R (R Z5622 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2644,Z6768,Z2644,Z2644⟩,⟨Z3339,Z7688,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z175,Z3644,Z175,Z175⟩,⟨Z1110,(R Z4885 u78 78),Z1110,Z1110⟩,⟨Z1984,Z6022,Z1984,Z1984⟩,⟨(R u117 Z2786 117),(R Z6988 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3868,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1235,(R (R Z5116 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u111 Z2221 111),Z6310,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2941 121),(R Z7288 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z673 u10 10),(R (R Z4425 u32 32) u96 96),(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1485,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1485,Z1485⟩,⟨(R u111 (R Z2453 u79 79) 111),Z6542,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7454,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z940,(R Z4751 u78 78),Z940,Z940⟩,⟨(R u106 Z1746 106),(R (R Z5638 u32 32) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2671,Z6791,Z2671,Z2671⟩,⟨Z3388,Z7782,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R (R Z4806 u78 78) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),Z5739,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2715,(R Z6870 u110 110),Z2715,Z2715⟩⟩,⟨⟨(R u102 Z258 102),Z3733,(R u102 Z258 102),(R u102 Z258 102)⟩,⟨Z1151,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1151,Z1151⟩,⟨(R Z2053 u38 38),Z6170,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2844 117),Z7182,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z546,(R (R (R Z3999 u32 32) u78 78) u96 96),Z546,Z546⟩,⟨(R u74 Z1320 74),Z5231,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R Z2268 u42 42),Z6382,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2981 121),(R Z7349 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z771,(R (R Z4461 u32 32) u96 96),Z771,Z771⟩,⟨Z1533,(R (R Z5515 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u128 Z2500 128),Z6634,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨(R u128 (R u111 Z3243 111) 128),Z7522,(R u128 (R u111 Z3243 111) 128),(R u128 (R u111 Z3243 111) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3563,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),Z5841,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),Z6920,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3778,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1174,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1174,Z1174⟩,⟨Z2083,(R Z6218 u110 110),Z2083,Z2083⟩,⟨(R u128 Z2900 128),Z7227,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4100 u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1396,Z5336,Z1396,Z1396⟩,⟨(R Z2319 u47 47),Z6450,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 Z3036 121),(R Z7407 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4632,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1571,Z5586,Z1571,Z1571⟩,⟨Z2600,Z6722,Z2600,Z2600⟩,⟨(R u128 Z3311 128),(R Z7628 u110 110),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3594,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1090,(R Z4871 u78 78),Z1090,Z1090⟩,⟨(R u102 Z1957 102),Z5982,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u53 Z2754 53),Z6940,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3833,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1211,(R Z5053 u79 79),Z1211,Z1211⟩,⟨(R u106 Z2176 106),Z6266,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2929 57),Z7257,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4316 u91 91),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1450,Z5402,Z1450,Z1450⟩,⟨(R u111 Z2432 111),Z6506,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u128 Z3091 128),Z7434,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z899,Z4716,Z899,Z899⟩,⟨(R u65 Z1698 65),(R (R Z5626 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,Z6774,Z2648,Z2648⟩,⟨Z3353,Z7703,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3683,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1116,(R Z4891 u78 78),Z1116,Z1116⟩,⟨(R u111 Z2005 111),Z6040,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2806,Z7003,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z430 65),Z3876,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1253 57),(R (R Z5121 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u111 Z2226 111),Z6318,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2945 121),Z7296,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z708,(R (R Z4437 u32 32) u96 96),Z708,Z708⟩,⟨Z1496,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1496,Z1496⟩,⟨Z2469,Z6550,Z2469,Z2469⟩,⟨Z3175,Z7459,Z3175,Z3175⟩⟩,⟨⟨Z950,(R Z4766 u78 78),Z950,Z950⟩,⟨Z1782,(R (R Z5642 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2677,Z6819,Z2677,Z2677⟩,⟨Z3425,(R Z7792 u110 110),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R (R Z4810 u78 78) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z5796,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),Z6902,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z281,Z3739,Z281,Z281⟩,⟨Z1157,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1157,Z1157⟩,⟨(R u102 Z2059 102),Z6178,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u117 Z2848 117),Z7190,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4016 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u74 Z1328 74),(R (R Z5240 u32 32) u96 96),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u106 Z2272 106),Z6402,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3001 57),Z7365,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z781 u32 32),(R (R Z4468 u32 32) u96 96),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5519 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6658 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u128 (R u111 Z3247 111) 128),Z7568,(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3570,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1891 53),Z5848,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2740 117),Z6925,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3787,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1178,(R Z5009 u79 79),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6236,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u128 Z2905 128),Z7239,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z603,(R Z4116 u79 79),Z603,Z603⟩,⟨Z1404,(R (R Z5343 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u111 Z2334 111),Z6462,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3052,Z7414,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z854 65),Z4652,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5605 u32 32) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2608,Z6749,Z2608,Z2608⟩,⟨(R u128 (R Z3315 u96 96) 128),Z7643,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3620,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1100,(R Z4875 u78 78),Z1100,Z1100⟩,⟨(R u102 Z1969 102),Z5990,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2760 53),(R Z6967 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3854,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1221,Z5084,Z1221,Z1221⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6280 u110 110),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2933 121),Z7263,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z656,(R Z4344 u91 91),Z656,Z656⟩,⟨Z1472,Z5413,Z1472,Z1472⟩,⟨(R u111 Z2439 111),(R Z6517 u110 110),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u128 Z3097 128),(R Z7440 u110 110),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R Z913 u66 66),(R (R Z4737 u78 78) u79 79),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1712,(R (R Z5630 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2662,Z6780,Z2662,Z2662⟩,⟨Z3372,Z7739,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3690,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1120,(R Z4895 u78 78),Z1120,Z1120⟩,⟨Z2010,Z6050,Z2010,Z2010⟩,⟨(R u53 Z2810 53),(R Z7018 u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z3880,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u121 Z1271 121),(R (R Z5126 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2233 111),(R Z6334 u110 110),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z2950 57),Z7301,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z716,(R (R Z4443 u32 32) u96 96),Z716,Z716⟩,⟨Z1500,(R Z5481 u91 91),Z1500,Z1500⟩,⟨(R (R Z2477 u47 47) u64 64),Z6561,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R Z3181 u64 64),(R Z7470 u110 110),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z968 u91 91),(R Z4777 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1790,(R (R Z5646 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2690,Z6830,Z2690,Z2690⟩,⟨Z3452,Z7825,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33059 ok33059)
