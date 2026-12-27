import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s31364 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3260721) (lf 6936714450018637217824) (lf 90119)) (node (lf 1318945) (lf 11543085084) (lf 1318945) (lf 1318945)) (node (lf 16912982202) (lf 138552290541646) (lf 16912982202) (lf 16912982202)) (node (lf 1876195) (lf 1130522266879852612) (lf 1876195) (lf 1876195))) (node (node (lf 7379454317793767374980) (lf 3359079) (lf 108863462883376) (lf 7379454317793767374980)) (node (lf 3825541157) (lf 94568603549726) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 9298167939321234718810) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 8117306059743079727116) (lf 2056431) (lf 2056431))) (node (node (lf 1204243) (lf 11543814188) (lf 1204243) (lf 1204243)) (node (lf 26941189316623) (lf 9372026947921477763116) (lf 26941189316623) (lf 26941189316623)) (node (lf 130855776895118) (lf 1022421578950361108) (lf 130855776895118) (lf 130855776895118)) (node (lf 132507124957360) (lf 103363622961166) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 50031738740763) (lf 15436144742) (lf 50031738740763) (lf 50031738740763)) (node (lf 93089501971846011145191444) (lf 112162400469046) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1843417) (lf 1022424878559035428) (lf 1843417) (lf 1843417)) (node (lf 8523849841) (lf 84672461881366) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1597579) (lf 3440955) (lf 7231979448788838760480) (lf 1597579)) (node (lf 1008894837821472912) (lf 138546787024924) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551866551) (lf 126458870415456) (lf 140200551866551) (lf 140200551866551)) (node (lf 1044961022799544484) (lf 127558583386192) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 12617121852) (lf 80999653353768227677749252)) (node (lf 3154485291) (lf 119857371365406) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1022401787203895308) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 8560145011103226118156) (lf 8389501005) (lf 8389501005))) (node (node (lf 29139004497941) (lf 425989) (lf 29139004497941) (lf 29139004497941)) (node (lf 131404458762415) (lf 126455514972206) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761491) (lf 124804636737558) (lf 1761491) (lf 1761491)) (node (lf 1859763) (lf 6493947549655459119124) (lf 1859763) (lf 1859763))) (node (node (lf 33537319477275) (lf 1026932871938015239) (lf 33537319477275) (lf 33537319477275)) (node (lf 105015777091735) (lf 9298194941127789690934) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126020867820241098) (lf 124805710479398) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260681) (lf 828744800177422358) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3408207) (lf 96768029491236) (lf 188423)) (node (lf 125905692565667) (lf 14630469660) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 8412643151291691417676) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 78074720927756) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81604190059559036492267526) (lf 3359103) (lf 120959567364166) (lf 81604190059559036492267526)) (node (lf 24741897609229) (lf 9371927861033094037534) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458688581) (lf 1130485979371716622) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211023) (lf 5903633721598635327502) (lf 7584211023) (lf 7584211023))) (node (node (lf 118209782210711) (lf 1035927978913873974) (lf 118209782210711) (lf 118209782210711)) (node (lf 11216124826914795094032) (lf 9371954891426951331886) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564237461) (lf 1022421579353014298) (lf 14564237461) (lf 14564237461)) (node (lf 15571026104) (lf 7010510426915794632724) (lf 15571026104) (lf 15571026104))) (node (node (lf 51131384569877) (lf 1144031962022789206) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416639129) (lf 8265069188806141919290) (lf 12416639129) (lf 12416639129)) (node (lf 15101305051) (lf 1022420481854636088) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 118757322850326) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760605869320014184452) (lf 3277145) (lf 8117423167627042734118) (lf 79791760605869320014184452)) (node (lf 127005875314855) (lf 1026933971449659420) (lf 127005875314855) (lf 127005875314855)) (node (lf 56630687899719) (lf 8412724217184495861838) (lf 56630687899719) (lf 56630687899719)) (node (lf 8855486620552901755048) (lf 8117261023746805940236) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214731791) (lf 1105948) (lf 2214731791) (lf 2214731791)) (node (lf 103915728511117) (lf 119858310889516) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472097464516) (lf 1022435872199081998) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718383) (lf 720654011073822734) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155865) (lf 14362386518) (lf 5973155865) (lf 5973155865)) (node (lf 3691421747) (lf 16107044916) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 1022424878290599968) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389369917) (lf 104463537258516) (lf 8389369917) (lf 8389369917))) (node (node (lf 10551816850933027127318) (lf 1080990363332509798) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 9224218816401005428890) (lf 9372026955618059157562) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555735073) (lf 1022435875286089788) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227943) (lf 96767358402586) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155659) (lf 3473717) (lf 91270202834976) (lf 155659)) (node (lf 10625473221738958618640) (lf 1144008871808172060) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638576148527) (lf 125358687682646) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 1022435875957178438) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3506535) (lf 8560280138883256778800) (lf 9597722763)) (node (lf 7046897705) (lf 8855220868584682405918) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 8855464099248444571744) (lf 5436416069) (lf 5436416069)) (node (lf 1859755) (lf 6936768482219049484300) (lf 1859755) (lf 1859755))) (node (node (lf 5570224147) (lf 1026915279751708679) (lf 5570224147) (lf 5570224147)) (node (lf 34637770743823) (lf 8264961095818015064110) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434573) (lf 1022435872601735188) (lf 62127843434573) (lf 62127843434573)) (node (lf 958515) (lf 107761669537806) (lf 958515) (lf 958515))) (node (node (lf 120407194820747) (lf 16107233392) (lf 120407194820747) (lf 120407194820747)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 1022438072698765348) (lf 15101272265) (lf 15101272265)) (node (lf 1729451534465237088) (lf 720658409120333846) (lf 1729451534465237088) (lf 1729451534465237088)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 107762877497376) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 981884780365135900) (lf 11208532131) (lf 11208532131)) (node (lf 105015642808479) (lf 126459138850916) (lf 105015642808479) (lf 105015642808479)) (node (lf 108203214782563847118798918) (lf 1044959922616074328) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552835723) (lf 3506547) (lf 8117450202418946539582) (lf 112711552835723)) (node (lf 3959775267) (lf 138549069316126) (lf 3959775267) (lf 3959775267)) (node (lf 13893214411) (lf 1022418279878557708) (lf 13893214411) (lf 13893214411)) (node (lf 16980517101) (lf 891789697402585100) (lf 16980517101) (lf 16980517101))) (node (node (lf 10268876947) (lf 117656670355508) (lf 10268876947) (lf 10268876947)) (node (lf 131403384938639) (lf 7600977388355065577518) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 15234940950) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 84672327663636) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069845) (lf 1008919575154917454) (lf 51129237069845) (lf 51129237069845)) (node (lf 855785096552530086) (lf 113262180548666) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1126020317460381850) (lf 16845684774) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260685) (lf 846759198686937110) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1237127) (lf 3178833) (lf 7305757420083579682852) (lf 1237127)) (node (lf 1026913085091496068) (lf 16107044892) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14161633475) (lf 8855419052257054507084) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404901) (lf 6936642381429482881036) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 96217938927759) (lf 3473791) (lf 1044956066809086032) (lf 96217938927759)) (node (lf 33538124849165) (lf 95669054717996) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 1022407284896333838) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 675618014800035854) (lf 7449927727) (lf 7449927727))) (node (node (lf 7896026205551489900678) (lf 12483338298) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030849709) (lf 9371981913024715604014) (lf 132503030849709) (lf 132503030849709)) (node (lf 118761350267028) (lf 1022438072027676698) (lf 118761350267028) (lf 118761350267028)) (node (lf 1024123) (lf 8117360107336654782484) (lf 1024123) (lf 1024123))) (node (node (lf 85837127663781805736230924) (lf 1026940570868416602) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665754) (lf 8855401027962940342330) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 1130512370469748792) (lf 16980353243) (lf 16980353243)) (node (lf 3408159) (lf 6493974574551758274586) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1384583) (lf 3391835) (lf 990883183661285414) (lf 1384583)) (node (lf 127005875364007) (lf 1135026961187029020) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486189767) (lf 9371981930616901648462) (lf 127007486189767) (lf 127007486189767)) (node (lf 909387) (lf 6789122472035066576908) (lf 909387) (lf 909387))) (node (node (lf 3288473613) (lf 123151744991239) (lf 3288473613) (lf 3288473613)) (node (lf 130304812884133) (lf 131952938975276) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 15234875406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194641) (lf 6125057700878335901710) (lf 7584194641) (lf 7584194641))) (node (node (lf 14563877015) (lf 14630838362) (lf 14563877015) (lf 14563877015)) (node (lf 12550856883) (lf 1008918473160097844) (lf 12550856883) (lf 12550856883)) (node (lf 118761685827734) (lf 1022438072430329888) (lf 118761685827734) (lf 118761685827734)) (node (lf 139105000063164) (lf 891794095449096212) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 105014166282395) (lf 1144040758115811430) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504349) (lf 123158993305676) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510288929) (lf 1130524465366270012) (lf 6510288929) (lf 6510288929)) (node (lf 3391789) (lf 103364428267546) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 8117360113933724549152) (lf 1138821)) (node (lf 10625756950164884619280) (lf 963865983540641820) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 69823216705583) (lf 139652339056726) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598382910851810972958756) (lf 16845946950) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 10403045515) (lf 3391851) (lf 103366441533496) (lf 10403045515)) (node (lf 15637749927) (lf 102265185058846) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 9298240000213807661152) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 8560081960708442816524) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 11678031918) (lf 14161191059) (lf 14161191059)) (node (lf 91277957943850287122169870) (lf 9297996778346138517550) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 1022401787874983958) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 118756785979406) (lf 811091) (lf 811091))) (node (node (lf 837756402512576650) (lf 16912539772) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 30239992635415) (lf 139650191573046) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696388745191374922) (lf 1022418281623388198) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3293443) (lf 8560009908611962896406) (lf 3293443) (lf 3293443)))) (node (node (node (lf 303109) (lf 3342661) (lf 8117540257918819696672) (lf 303109)) (node (lf 12013854883) (lf 1144014369366392860) (lf 12013854883) (lf 12013854883)) (node (lf 860289795624386718) (lf 131956831289446) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108608413863) (lf 1044959922884509788) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 891820483728162884) (lf 7527046280383705464964)) (node (lf 12550774955) (lf 8265060166213724373022) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 124803965648908) (lf 13893198019) (lf 13893198019)) (node (lf 15906676941) (lf 118756651761676) (lf 15906676941) (lf 15906676941))) (node (node (lf 47832447000599) (lf 126452897726516) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651726) (lf 8265069182209072152622) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569875) (lf 1130491477735243802) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 7010483405318030360596) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888187405) (lf 1135020364855738446) (lf 18143888187405) (lf 18143888187405)) (node (lf 855784546461073558) (lf 125356808634426) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332555816989) (lf 1022420481317765168) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326223) (lf 8117423158830949711894) (lf 3326223) (lf 3326223)))) (node (node (node (lf 139271) (lf 3293521) (lf 120957285662756) (lf 139271)) (node (lf 56628003282983) (lf 981896874993221660) (lf 56628003282983) (lf 56628003282983)) (node (lf 11953940559313576148996) (lf 9298167931624653324364) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404841) (lf 81373255860236) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113811198828687) (lf 3342721) (lf 113811198828687) (lf 113811198828687)) (node (lf 90673421238059478307651596) (lf 100067101294636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344237589254090412032012) (lf 1022413881966198798) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194343) (lf 6493947546356924235790) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797335) (lf 13690830853) (lf 2214797335) (lf 2214797335)) (node (lf 132503030833297) (lf 12482723892) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106587207) (lf 1044959918455324698) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072827) (lf 828743700665794580) (lf 2072827) (lf 2072827))) (node (node (lf 34636831121435) (lf 1035951068658057312) (lf 34636831121435) (lf 34636831121435)) (node (lf 105016045559987) (lf 8855419042361449857082) (lf 105016045559987) (lf 105016045559987)) (node (lf 139103322218701) (lf 15235219512) (lf 139103322218701) (lf 139103322218701)) (node (lf 3211553) (lf 720660608143589402) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384581) (lf 3539291) (lf 6936804530807277813808) (lf 1384581)) (node (lf 8486322024707362447494) (lf 1135030259721961500) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 127008023044291) (lf 8486511197877514797142) (lf 127008023044291) (lf 127008023044291)) (node (lf 614443) (lf 7305631306099873546252) (lf 614443) (lf 614443))) (node (node (lf 5436219409) (lf 138547525812252) (lf 5436219409) (lf 5436219409)) (node (lf 8707709976289488486564) (lf 8265060173910305767468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920481182758551622) (lf 1022401787740766228) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7583965233) (lf 8117315068041846112270) (lf 7583965233) (lf 7583965233))) (node (node (lf 12416458905) (lf 15033491552) (lf 12416458905) (lf 12416458905)) (node (lf 12550824083) (lf 1080983764853276724) (lf 12550824083) (lf 12550824083)) (node (lf 1549287205854838808) (lf 1044959918857977888) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8523800687) (lf 1044916484390387732) (lf 8523800687) (lf 8523800687))) (node (node (lf 105014032031895) (lf 1144046255204073479) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570860061) (lf 138552156323916) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709823844512) (lf 1044959920737026108) (lf 123709823844512) (lf 123709823844512)) (node (lf 3522861) (lf 990876586591518746) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138823) (lf 3309881) (lf 101165807632416) (lf 1138823)) (node (lf 88521290481808) (lf 1080959575597105180) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216672799) (lf 131956025983066) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108474179749) (lf 124809334456400) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624369291) (lf 3539307) (lf 104466221613116) (lf 13624369291)) (node (lf 12416589993) (lf 9371783745845017919518) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 124805710831654) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 103363488743436) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013756563) (lf 1008901982968873006) (lf 12013756563) (lf 12013756563)) (node (lf 97318524510351) (lf 117659421818926) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461298454544) (lf 1130506870629826582) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056419) (lf 6789077440436839301140) (lf 2056419) (lf 2056419))) (node (node (lf 981886983751221386) (lf 17046757502) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015777091763) (lf 8486466144289054965814) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696388194831515674) (lf 1130507971215212582) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3383707) (lf 91269531746326) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1351813) (lf 3457357) (lf 7010510435711887654948) (lf 1351813)) (node (lf 55528894308389) (lf 1144016568389681180) (lf 55528894308389) (lf 55528894308389)) (node (lf 1144019320927797406) (lf 139654083887216) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1044962122311188646) (lf 6051171644292049518604) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 25840603766799) (lf 3441021) (lf 118760409858116) (lf 25840603766799)) (node (lf 11745452171) (lf 9371909846634584522782) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 1044959917515800588) (lf 14698504331) (lf 14698504331)) (node (lf 15906480301) (lf 666610815545278478) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517438318590189256710) (lf 927841587856785462) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695688749) (lf 9298140893534214635566) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832787653) (lf 1022413882771505178) (lf 14832787653) (lf 14832787653)) (node (lf 15638143161) (lf 87970862596116) (lf 15638143161) (lf 15638143161))) (node (node (lf 51129505521677) (lf 1026938371710943318) (lf 51129505521677) (lf 51129505521677)) (node (lf 11511025036863824265240) (lf 139650460008506) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725987057741) (lf 1022435874480783408) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293461) (lf 891795194960723990) (lf 3293461) (lf 3293461)))) (node (node (node (lf 204817) (lf 3490135) (lf 828753596270444582) (lf 204817)) (node (lf 88858040197222780681601030) (lf 1135019264605519900) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369576645) (lf 8265105228598277226574) (lf 15369576645) (lf 15369576645)) (node (lf 15638241481) (lf 5903651734897633214476) (lf 15638241481) (lf 15638241481))) (node (node (lf 7600842271574581174406) (lf 8925904924) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318390292621) (lf 8264979109117012951084) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 1130506870092955662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718439) (lf 84671925010446) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410069) (lf 13825064965) (lf 3825410069) (lf 3825410069)) (node (lf 1080961229026328720) (lf 14630469684) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104419557713788998) (lf 1022418281220735008) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072701) (lf 8117414150532183326740) (lf 2072701) (lf 2072701))) (node (node (lf 17044242358287) (lf 1080987064931844192) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015911276699) (lf 9298167921729048674362) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555800657) (lf 1022425979681292348) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326241) (lf 747682205907861530) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1646737) (lf 3424613) (lf 103365904662576) (lf 1646737)) (node (lf 3288670247) (lf 1135033558256893980) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 9371981935014948159574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 87970325725196) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 1080950779503951879) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488437388) (lf 9371873825534146887724) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532684431) (lf 1022408384810631188) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507124990184) (lf 828740402130911246) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 32437673631771) (lf 15301927012) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538930286613) (lf 1144046255204073524) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777879) (lf 1022420480512458788) (lf 1777879) (lf 1777879)) (node (lf 140204511707326) (lf 6493947550754970746902) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 855771900802187414) (lf 1008893184392282140) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570745373) (lf 123159127523406) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709823844512) (lf 16845881406) (lf 123709823844512) (lf 123709823844512)) (node (lf 3522863) (lf 120956614574106) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155655) (lf 3309873) (lf 7010501426313609642016) (lf 155655)) (node (lf 53328528793629) (lf 918828887084204060) (lf 53328528793629) (lf 53328528793629)) (node (lf 138551150198956) (lf 139651802185806) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892579) (lf 1022438074846249028) (lf 1892579) (lf 1892579))) (node (node (lf 1006739467) (lf 3408231) (lf 990888681219424304) (lf 1006739467)) (node (lf 7046766629) (lf 8043555122140730982430) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 8855464095949909688410) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 90169349013516) (lf 1958091) (lf 1958091))) (node (node (lf 1543675923) (lf 11543085063) (lf 1543675923) (lf 1543675923)) (node (lf 34637904994319) (lf 11677368366) (lf 34637904994319) (lf 34637904994319)) (node (lf 130855776862350) (lf 1130507970007253012) (lf 130855776862350) (lf 130855776862350)) (node (lf 132506990739632) (lf 8117423154432903200782) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 102815008776339) (lf 16107044869) (lf 102815008776339) (lf 102815008776339)) (node (lf 93091568025198314593337380) (lf 113261912113206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272217) (lf 1022425978070679588) (lf 15101272217) (lf 15101272217)) (node (lf 8523849825) (lf 6493974572352735019030) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1335443) (lf 3473723) (lf 8117423164328507850784) (lf 1335443)) (node (lf 123156108083344) (lf 12214255644) (lf 123156108083344) (lf 123156108083344)) (node (lf 105015911243935) (lf 131956428636256) (lf 105015911243935) (lf 105015911243935)) (node (lf 1062975421309026468) (lf 1022438076188426328) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 8117540273311982485564) (lf 81000833945388945089052676)) (node (lf 3959791659) (lf 123155906297886) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 1022405085738827788) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 882782498147827724) (lf 8389500973) (lf 8389500973))) (node (node (lf 83417800140907063963435012) (lf 1089588) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131403519221903) (lf 131953073193006) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794259) (lf 137998776270870) (lf 1794259) (lf 1794259)) (node (lf 1728691) (lf 6936669407425293664276) (lf 1728691) (lf 1728691))) (node (node (lf 51129505521691) (lf 1080976068271767559) (lf 51129505521691) (lf 51129505521691)) (node (lf 101717107859607) (lf 9298239977124063477814) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820241050) (lf 137999850012710) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3293449) (lf 7969822184643240591382) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3440975) (lf 7010591500505180471332) (lf 319495)) (node (lf 125905692598437) (lf 15033171996) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624713411) (lf 8855365009061525962828) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243913) (lf 5682263784414951669772) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81605370651179753903570950) (lf 3383707) (lf 990910671452045392) (lf 81605370651179753903570950)) (node (lf 33538393350181) (lf 9298167906335885885470) (lf 33538393350181) (lf 33538393350181)) (node (lf 42336231399437) (lf 1022401787338113038) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 6493929531958414721038) (lf 7584210991) (lf 7584210991))) (node (node (lf 6715326495144419672198) (lf 1080963973643681799) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11216124826914660876304) (lf 9371972905825460846638) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14832672917) (lf 1022425977399590938) (lf 14832672917) (lf 14832672917)) (node (lf 15571026104) (lf 747678907372978196) (lf 15571026104) (lf 15571026104))) (node (node (lf 51131384569869) (lf 1144031962157006934) (lf 51131384569869) (lf 51131384569869)) (node (lf 101717040758936) (lf 8855364999165921312826) (lf 101717040758936) (lf 101717040758936)) (node (lf 123709890977997) (lf 1130506872911527992) (lf 123709890977997) (lf 123709890977997)) (node (lf 3375389) (lf 120956346138646) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1106053) (lf 3293529) (lf 107763280150566) (lf 1106053)) (node (lf 100617059360931) (lf 1035941170838618140) (lf 100617059360931) (lf 100617059360931)) (node (lf 47834057990211) (lf 8855446074954330406990) (lf 47834057990211) (lf 47834057990211)) (node (lf 893027) (lf 84671790792716) (lf 893027) (lf 893027))) (node (node (lf 3288473615) (lf 112159246352412) (lf 3288473615) (lf 3288473615)) (node (lf 130304812916909) (lf 123156845821996) (lf 130304812916909) (lf 130304812916909)) (node (lf 990904631520952460) (lf 1130522263255973902) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040714415) (lf 8117288046444081840142) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268893333) (lf 14362402902) (lf 10268893333) (lf 10268893333)) (node (lf 3959857203) (lf 16912449588) (lf 3959857203) (lf 3959857203)) (node (lf 118761685926086) (lf 1022425977802244128) (lf 118761685926086) (lf 118761685926086)) (node (lf 114852565098911132447113276) (lf 8560145015501272629268) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10551816850933027127310) (lf 1080990361923141639) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 9224227823600260169882) (lf 113263388508236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321697) (lf 1130522266342981692) (lf 6510321697) (lf 6510321697)) (node (lf 3260711) (lf 8560081968405024210970) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286731) (lf 3408183) (lf 6789194540624220913696) (lf 286731)) (node (lf 87046200935750735069642768) (lf 11677319196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 34638576148511) (lf 126458199326806) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731139018789) (lf 1130522267014070342) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403029131) (lf 3539303) (lf 127555160834096) (lf 10403029131)) (node (lf 11342766245) (lf 10603626526) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 9298185957018279116896) (lf 5973286981) (lf 5973286981)) (node (lf 2056395) (lf 792710505600253964) (lf 2056395) (lf 2056395))) (node (node (lf 10134659219) (lf 1080958476085460999) (lf 10134659219) (lf 10134659219)) (node (lf 34637770711055) (lf 102266258800686) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434569) (lf 1022438071625023508) (lf 62127843434569) (lf 62127843434569)) (node (lf 974947) (lf 108861181181966) (lf 974947) (lf 974947))) (node (node (lf 120409073901723) (lf 16912449541) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638441930791) (lf 126456051843126) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272217) (lf 15235055652) (lf 15101272217) (lf 15101272217)) (node (lf 211114554949728) (lf 7969714098252183502870) (lf 211114554949728) (lf 211114554949728)))) (node (node (node (lf 1089541) (lf 3547567) (lf 108862389141536) (lf 1089541)) (node (lf 11476967587) (lf 1008906378532012060) (lf 11476967587) (lf 11476967587)) (node (lf 140200551833775) (lf 131956697071716) (lf 140200551833775) (lf 140200551833775)) (node (lf 108203214782563847118798886) (lf 14764761180) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552868493) (lf 3252619) (lf 108864402407486) (lf 112711552868493)) (node (lf 3959775243) (lf 139648580960286) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 1022420478901846028) (lf 13758980291) (lf 13758980291)) (node (lf 16175177933) (lf 990868890010124300) (lf 16175177933) (lf 16175177933))) (node (node (lf 83572884127876) (lf 119855693643828) (lf 83572884127876) (lf 83572884127876)) (node (lf 7010555477762724118670) (lf 8265060175009817395246) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 16845553686) (lf 14430134467) (lf 14430134467)) (node (lf 7852564533) (lf 6493974571253223391252) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025421) (lf 1008919575289135182) (lf 33537051025421) (lf 33537051025421)) (node (lf 855785096552530070) (lf 117660227125306) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1810525) (lf 1044959919260631078) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 103364159832086) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1368199) (lf 3211601) (lf 846766895268331556) (lf 1368199)) (node (lf 1026915284114751620) (lf 16912449564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8338874188302428700867) (lf 9298140910026889052236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257893) (lf 7010429357724455305228) (lf 15638257893) (lf 15638257893))) (node (node (lf 113810124972175) (lf 3506559) (lf 15570108496) (lf 113810124972175)) (node (lf 59926403915789) (lf 8855220876281263800364) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132727140365) (lf 1130493675953225742) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735119) (lf 8117243010447808053262) (lf 8523735119) (lf 8523735119))) (node (node (lf 7896026205551422750854) (lf 12483354682) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849705) (lf 9298239972726016966702) (lf 132503030849705) (lf 132503030849705)) (node (lf 120960373522580) (lf 1130524463084568602) (lf 120960373522580) (lf 120960373522580)) (node (lf 1040507) (lf 96766955749396) (lf 1040507) (lf 1040507))) (node (node (lf 1302559) (lf 1026943869269082208) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550600218) (lf 9298122885732774887482) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766861) (lf 124806918438968) (lf 139103053766861) (lf 139103053766861)) (node (lf 3490079) (lf 6789122479731647971354) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1646727) (lf 3440987) (lf 11140726822) (lf 1646727)) (node (lf 6715398561535624495238) (lf 1144034160575987740) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023060679) (lf 9298239990318203011150) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 6936696424625011425292) (lf 909355) (lf 909355))) (node (node (lf 5435957261) (lf 123154362794012) (lf 5435957261) (lf 5435957261)) (node (lf 130303739076749) (lf 138550008840236) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097415308) (lf 16845488142) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584161873) (lf 7010501416418004992014) (lf 7584161873) (lf 7584161873))) (node (node (lf 10805780629) (lf 15033171973) (lf 10805780629) (lf 10805780629)) (node (lf 12282388643) (lf 1008919572671742004) (lf 12282388643) (lf 12282388643)) (node (lf 118211594469526) (lf 1130524463487221792) (lf 118211594469526) (lf 118211594469526)) (node (lf 139104999932092) (lf 108861583835156) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 88521357582479) (lf 1144040758250029158) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860085) (lf 125358016593996) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510223393) (lf 12617277500) (lf 6510223393) (lf 6510223393)) (node (lf 3440941) (lf 104463939911706) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 96767761055776) (lf 1204357)) (node (lf 10625756950164750401552) (lf 981880382318559260) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216705567) (lf 123159932829786) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076771388835266596) (lf 1044959921408114758) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476787339) (lf 3441003) (lf 990893079265935416) (lf 11476787339)) (node (lf 11879653541) (lf 8264979101420431556638) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 9372026976508780085344) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 7010609501709550452748) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403111059) (lf 11678048302) (lf 10403111059) (lf 10403111059)) (node (lf 91277957943850287122137102) (lf 9371783754641110941742) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553310987325458780586000) (lf 1022405086409916438) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 120955809267726) (lf 811059) (lf 811059))) (node (node (lf 981871590588432522) (lf 17046683653) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 93696104730989123407855654) (lf 8265069186607118663734) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388745191374874) (lf 1022420480646676518) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3416479) (lf 90170020102166) (lf 3416479) (lf 3416479)))) (node (node (node (lf 565253) (lf 3375437) (lf 118757993938976) (lf 565253)) (node (lf 8338730055520019054755) (lf 12482723868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1144019321196298414) (lf 138553901154406) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 131407143297191) (lf 15571116136) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891447050372) (lf 3375485) (lf 108864805060676) (lf 918828891447050372)) (node (lf 11611234443) (lf 9298077834343338311710) (lf 11611234443) (lf 11611234443)) (node (lf 14698537163) (lf 1022435872064864268) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 120955675049996) (lf 15906676909) (lf 15906676909))) (node (node (lf 47830836371475) (lf 12214902838) (lf 47830836371475) (lf 47830836371475)) (node (lf 8781505959783715618958) (lf 8486430111093989425198) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832836819) (lf 1022407285701640218) (lf 14832836819) (lf 14832836819)) (node (lf 7986798679) (lf 720657309608706068) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537319477269) (lf 1144027563976278094) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515577) (lf 126456320278586) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 1022421580829409328) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195157) (lf 104463671476246) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204807) (lf 3342673) (lf 792724799251415078) (lf 204807)) (node (lf 56628540153895) (lf 1008918473160097820) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758931139) (lf 9371954907919625748556) (lf 13758931139) (lf 13758931139)) (node (lf 15638257865) (lf 5903633720499123699724) (lf 15638257865) (lf 15638257865))) (node (node (lf 6420178585566483398790) (lf 1089543) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 90673421238057828838834188) (lf 9371765739143089799212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827885064449117683724) (lf 1022418280012775438) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114734831) (lf 7010456380421731205134) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410071) (lf 13691297868) (lf 3825410071) (lf 3825410071)) (node (lf 797232803100295312) (lf 13690830900) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106587159) (lf 1022407286104293408) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089211) (lf 7969822183543728963604) (lf 2089211) (lf 2089211))) (node (node (lf 18144022421519) (lf 1080987063388209157) (lf 18144022421519) (lf 18144022421519)) (node (lf 105016045559963) (lf 9298140900131284402234) (lf 105016045559963) (lf 105016045559963)) (node (lf 16980353229) (lf 1022421581634715708) (lf 16980353229) (lf 16980353229)) (node (lf 3244321) (lf 8117288053041151606810) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646725) (lf 3318163) (lf 828759093828583472) (lf 1646725)) (node (lf 8486322024707295297670) (lf 1144037459110920220) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023109831) (lf 8855446079352376918102) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 720652911562194956) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9731956877) (lf 139646432673799) (lf 9731956877) (lf 9731956877)) (node (lf 8707655931444491223180) (lf 9298077842039919706156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920481182758551566) (lf 1130488178797658132) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 111225344864161882050265136) (lf 91268994875406) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14563942553) (lf 15301640197) (lf 14563942553) (lf 14563942553)) (node (lf 837769598262853778) (lf 1035951066443415604) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12691792317210438467608) (lf 1022408385884373028) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523735103) (lf 118757188632596) (lf 8523735103) (lf 8523735103))) (node (node (lf 105014032031887) (lf 819741997224149020) (lf 105014032031887) (lf 105014032031887)) (node (lf 33538661785629) (lf 139651667968076) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709823844512) (lf 124807321092158) (lf 123709823844512) (lf 123709823844512)) (node (lf 3408175) (lf 10335420442) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3326265) (lf 7010609512704666730528) (lf 1204359)) (node (lf 1008894837821472912) (lf 426012) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 69823216607263) (lf 138553095848026) (lf 69823216607263) (lf 69823216607263)) (node (lf 1062977070778040516) (lf 811088) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 8117450201319434911804) (lf 7453250302387237781643)) (node (lf 15637815465) (lf 112160789856286) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 124807858315334) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 7231979437793722482700) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161240211) (lf 1080959575597105159) (lf 14161240211) (lf 14161240211)) (node (lf 105015240155303) (lf 119858445107246) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461164236816) (lf 855766399216762902) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056403) (lf 675621313334919188) (lf 2056403) (lf 2056403))) (node (node (lf 8043618172539877081226) (lf 927853682484691020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101717107957927) (lf 8265123229802647207990) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 1022424878693253158) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178761) (lf 6936768487716607623190) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1613957) (lf 3490125) (lf 6936768495413189017636) (lf 1613957)) (node (lf 55528894341157) (lf 13690830876) (lf 55528894341157) (lf 55528894341157)) (node (lf 9371806279240076607646) (lf 139654889193596) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1071983720075411622) (lf 6493893502061884063756) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 43433863553039) (lf 3473789) (lf 120959433146436) (lf 43433863553039)) (node (lf 12550758563) (lf 8265123216608507674654) (lf 12550758563) (lf 12550758563)) (node (lf 8043708269824413548682) (lf 1022398488803180558) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 8117234003248553295886) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 963870384875814966) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11215841098488869093392) (lf 8486511175887282241582) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832787605) (lf 1022418280818081818) (lf 14832787605) (lf 14832787605)) (node (lf 1900760) (lf 6936714443421567451156) (lf 1900760) (lf 1900760))) (node (node (lf 51131384602653) (lf 1080981565829988359) (lf 51131384602653) (lf 51131384602653)) (node (lf 1405154423445192728) (lf 7600977394952135344186) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332555702301) (lf 1022438073504071728) (lf 53332555702301) (lf 53332555702301)) (node (lf 3162391) (lf 108861718052886) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335889) (lf 3178841) (lf 7010609516003201613862) (lf 335889)) (node (lf 88859811084653856798556166) (lf 1144026463994478620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369609413) (lf 9298122896727891165262) (lf 15369609413) (lf 15369609413)) (node (lf 15638241449) (lf 6493947545257412608012) (lf 15638241449) (lf 15638241449))) (node (node (lf 7600842271574514024582) (lf 9060122652) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915460059277) (lf 112161729380396) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 1130511268139532302) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 6051252710184853962766) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972893717) (lf 13825515598) (lf 5972893717) (lf 5972893717)) (node (lf 1080961229026295952) (lf 15033172020) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12618104419557713788950) (lf 1022420480244023328) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389566557) (lf 103364025614356) (lf 8389566557) (lf 8389566557))) (node (node (lf 34636696870935) (lf 1135030260460388448) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224227824150620029098) (lf 9371954898024021098554) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321753) (lf 1130512370738184252) (lf 6510321753) (lf 6510321753)) (node (lf 3522851) (lf 6936768489915630878746) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1384601) (lf 3457381) (lf 8117423173124600873008) (lf 1384601)) (node (lf 3825541159) (lf 1135039055815114780) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 9298239994716249522262) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941707) (lf 6493992581253686394892) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 783720902088310828) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 8855419034664868462636) (lf 1433647) (lf 1433647)) (node (lf 130855776895174) (lf 1022413882368851988) (lf 130855776895174) (lf 130855776895174)) (node (lf 1085498367919587504) (lf 101164599672846) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 50029859676187) (lf 15435874309) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339638464533) (lf 102266795671606) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272279) (lf 1130506871569350692) (lf 15101272279) (lf 15101272279)) (node (lf 17114808510) (lf 7010456384819777716246) (lf 17114808510) (lf 17114808510))) (node (node (lf 855771900802187406) (lf 1134993975837704220) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 139100906021037) (lf 125358150811726) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859683) (lf 1044959920871243838) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 127553684439066) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 286727) (lf 3375413) (lf 8117306070738196004896) (lf 286727)) (node (lf 53328528777241) (lf 1008900880973791260) (lf 53328528777241) (lf 53328528777241)) (node (lf 16912982188) (lf 119861129461846) (lf 16912982188) (lf 16912982188)) (node (lf 1859779) (lf 15235317828) (lf 1859779) (lf 1859779))) (node (node (lf 1812045835) (lf 3424615) (lf 11811815472) (lf 1812045835)) (node (lf 3825606697) (lf 8855211861385427648542) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 9298239996915272777818) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 747674509326467084) (lf 1958059) (lf 1958059))) (node (node (lf 1812111379) (lf 11543830572) (lf 1812111379) (lf 1812111379)) (node (lf 34637770743847) (lf 1026916379263402030) (lf 34637770743847) (lf 34637770743847)) (node (lf 1071970524325265550) (lf 1022425976996937748) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958563) (lf 104463134605326) (lf 958563) (lf 958563))) (node (node (lf 120407194820755) (lf 16107217008) (lf 120407194820755) (lf 120407194820755)) (node (lf 93091568025198314593337364) (lf 117659958689846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777865) (lf 124805576261668) (lf 1777865) (lf 1777865)) (node (lf 8523751521) (lf 6789122477532624715798) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1597587) (lf 3506491) (lf 104464342564896) (lf 1597587)) (node (lf 2617548835) (lf 927841584031383580) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866543) (lf 138553498501216) (lf 140200551866543) (lf 140200551866543)) (node (lf 65427989127207) (lf 15235481688) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 118759872987196) (lf 81000834017446539126980612)) (node (lf 3154468899) (lf 126454441230366) (lf 3154468899) (lf 3154468899)) (node (lf 6107537483) (lf 1022407284762116108) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 8117450174931155845132) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182728842672787832836) (lf 1105972) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 96218744414351) (lf 138550143057966) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 1022435872735952918) (lf 1728707) (lf 1728707)) (node (lf 137454121795762) (lf 693635711844433940) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 15944730714125) (lf 1144026464464650316) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015642841239) (lf 9372026953419035902006) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126020867820175514) (lf 1022438072832983078) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3326217) (lf 101165136543766) (lf 3326217) (lf 3326217)))) (node (node (node (lf 581639) (lf 3457359) (lf 828752496758816804) (lf 581639)) (node (lf 774711505958748292) (lf 15301640220) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13624729795) (lf 9298086866831360507980) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243881) (lf 5903624713299868942348) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81605370723245044590043142) (lf 3408255) (lf 14496235600) (lf 81605370723245044590043142)) (node (lf 26941055082509) (lf 8855464062964560855070) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458688525) (lf 1022405085873045518) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523735143) (lf 7010438366023221690382) (lf 8523735143) (lf 8523735143))) (node (node (lf 7895918115861830975622) (lf 1135007170716205110) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318524526761) (lf 8855473078959908634670) (lf 97318524526761) (lf 97318524526761)) (node (lf 120960776290500) (lf 124804905173018) (lf 120960776290500) (lf 120960776290500)) (node (lf 15571026104) (lf 6936768486617095995412) (lf 15571026104) (lf 15571026104))) (node (node (lf 85837127663781805736280076) (lf 1008926172358901850) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1531963) (lf 9298086856935755857978) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 1022421581366280248) (lf 139103322218715) (lf 139103322218715)) (node (lf 3490077) (lf 127553416003606) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1187975) (lf 3342681) (lf 891803991053746214) (lf 1187975)) (node (lf 127005338427555) (lf 1080977167783411740) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687883331) (lf 9298167932724164952142) (lf 56630687883331) (lf 56630687883331)) (node (lf 893003) (lf 6051252709085342334988) (lf 893003) (lf 893003))) (node (node (lf 5435957263) (lf 113258757996572) (lf 5435957263) (lf 5435957263)) (node (lf 130304007577741) (lf 125355869110316) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 1022438071222370318) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 87970459942926) (lf 1974385) (lf 1974385))) (node (node (lf 10805780631) (lf 14630469637) (lf 10805780631) (lf 10805780631)) (node (lf 3557187619) (lf 17046683700) (lf 3557187619) (lf 3557187619)) (node (lf 118761685926038) (lf 124805307826208) (lf 118761685926038) (lf 118761685926038)) (node (lf 139104127525053) (lf 882786896194338836) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521357615255) (lf 1080990363466727526) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548349) (lf 117661435084876) (lf 1548349) (lf 1548349)) (node (lf 6510288977) (lf 990895278759051324) (lf 6510288977) (lf 6510288977)) (node (lf 3309863) (lf 7010609509406131847194) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 6936768493214165762080) (lf 286739)) (node (lf 10625756950164884652056) (lf 918829986595848220) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 69823216705591) (lf 131955757547606) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280644) (lf 1022438074980466758) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476770955) (lf 3309929) (lf 7010609525898806263864) (lf 11476770955)) (node (lf 11879653543) (lf 100066161770526) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 8855473106447699329120) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 8117360102938608271372) (lf 1663147) (lf 1663147))) (node (node (lf 10403094675) (lf 1135001672419213319) (lf 10403094675) (lf 10403094675)) (node (lf 91276186993368266130636814) (lf 7600896323561772761134) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192783) (lf 15234924564) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 990869989521752078) (lf 974931) (lf 974931))) (node (node (lf 120409073868947) (lf 16912523388) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638441930775) (lf 131953610063926) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 1044959919126413348) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 8117288050842128351254) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106501) (lf 3195205) (lf 990879885126402080) (lf 106501)) (node (lf 12013838499) (lf 1035927976698888220) (lf 12013838499) (lf 12013838499)) (node (lf 140200551833759) (lf 138553766936676) (lf 140200551833759) (lf 140200551833759)) (node (lf 108203214782563297027211302) (lf 15235514460) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 774698310208405636) (lf 3449251) (lf 12751339582) (lf 774698310208405636)) (node (lf 11745468587) (lf 7600977379558972555294) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 1022421578413490188) (lf 14698520779) (lf 14698520779)) (node (lf 16175177901) (lf 9395896332) (lf 16175177901) (lf 16175177901))) (node (node (lf 1237015) (lf 123154228576308) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 7896134300734210031662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 1044959918186889238) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 6789122476433113088020) (lf 8523800679) (lf 8523800679))) (node (node (lf 51129237069837) (lf 1080977167783411719) (lf 51129237069837) (lf 51129237069837)) (node (lf 828762948696850582) (lf 119859250413626) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555817037) (lf 1022418282294476848) (lf 53332555817037) (lf 53332555817037)) (node (lf 3244303) (lf 7305766419586253045782) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1630343) (lf 3244369) (lf 103365099356196) (lf 1630343)) (node (lf 1026915284316102788) (lf 17046683676) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1613893) (lf 8412724216084984234060) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 666609716033650700) (lf 16175145191) (lf 16175145191))) (node (node (lf 113811198713999) (lf 3539327) (lf 120960775323736) (lf 113811198713999)) (node (lf 90671650296583557193433100) (lf 9371729710346070769708) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132458639373) (lf 1022408384407977998) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735087) (lf 82472901722126) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253401) (lf 1080966172666970119) (lf 1253401) (lf 1253401)) (node (lf 132503030849681) (lf 9372026949020989390894) (lf 132503030849681) (lf 132503030849681)) (node (lf 120960776175764) (lf 15234973722) (lf 120960776175764) (lf 120960776175764)) (node (lf 1007707) (lf 8560081965106489327636) (lf 1007707) (lf 1007707))) (node (node (lf 18144022454295) (lf 1026943869403299936) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178115550791936065562) (lf 9371909862027747311674) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101305037) (lf 138001057972280) (lf 15101305037) (lf 15101305037)) (node (lf 3522847) (lf 6936696432321592819738) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1187973) (lf 3473755) (lf 1044926379995037734) (lf 1187973)) (node (lf 8486285992611741450374) (lf 1026943867054456860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393151171) (lf 8265123247394833252438) (lf 118211393151171) (lf 118211393151171)) (node (lf 811083) (lf 7010483400919983849484) (lf 811083) (lf 811083))) (node (node (lf 3288604689) (lf 131948911755271) (lf 3288604689) (lf 3288604689)) (node (lf 130304812884109) (lf 139649520484396) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 1044959917650018318) (lf 1695823) (lf 1695823)) (node (lf 7584161841) (lf 7305649321597894688782) (lf 7584161841) (lf 7584161841))) (node (node (lf 12416393365) (lf 15033475168) (lf 12416393365) (lf 12416393365)) (node (lf 12282388627) (lf 1035941170838618164) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 15235022880) (lf 1777753) (lf 1777753)) (node (lf 1139548160517701820) (lf 990873288056635412) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 105014166282391) (lf 1135039056419192944) (lf 105014166282391) (lf 105014166282391)) (node (lf 33539064438813) (lf 126457528238156) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890961569) (lf 15235252284) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457325) (lf 882790194729222170) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3227961) (lf 7969822190140798730272) (lf 1335429)) (node (lf 123705863954585) (lf 1008901980485435420) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638307647519) (lf 125358956118106) (lf 34638307647519) (lf 34638307647519)) (node (lf 130307766132933) (lf 124809065988176) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624270987) (lf 3457387) (lf 12348686392) (lf 13624270987)) (node (lf 12416524453) (lf 8855274911780210950174) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 9372026978707803340900) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 7305757406889440149516) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013723795) (lf 963865986695086126) (lf 12013723795) (lf 12013723795)) (node (lf 91277957943849737030778894) (lf 112161863598126) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901283135817486237712) (lf 1022407285433204758) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 127552879132686) (lf 679987) (lf 679987))) (node (node (lf 981886983952621714) (lf 17046741118) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93696104730989123407855638) (lf 9371873831031705026614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191309338) (lf 1130506871703568422) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3514795) (lf 6494001593950499291158) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155205) (lf 3391821) (lf 120957017227296) (lf 1155205)) (node (lf 1351717) (lf 1008908577555300380) (lf 1351717) (lf 1351717)) (node (lf 1144019321196298398) (lf 139653412798566) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1071984270166999238) (lf 5460875833932270125068) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 918828891648401540) (lf 3391869) (lf 972885277557784644) (lf 918828891648401540)) (node (lf 11745452195) (lf 8265069173412979130398) (lf 11745452195) (lf 11745452195)) (node (lf 13893197963) (lf 1022438071088152588) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 5903624714399380570126) (lf 16980484301) (lf 16980484301))) (node (node (lf 47832447049751) (lf 12214255623) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959233624260750) (lf 9298086850338686091310) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352197) (lf 1022408385213284378) (lf 14564352197) (lf 14564352197)) (node (lf 7986798647) (lf 7969714097152671875092) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129505521685) (lf 1144027564110495822) (lf 51129505521685) (lf 51129505521685)) (node (lf 31339772813353) (lf 131953878499386) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398229021) (lf 1022425978875985968) (lf 51133398229021) (lf 51133398229021)) (node (lf 3227925) (lf 882787995705966614) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335879) (lf 3424599) (lf 8117360117232259432486) (lf 335879)) (node (lf 56628003266595) (lf 1026932871938015260) (lf 56628003266595) (lf 56628003266595)) (node (lf 125907840311491) (lf 9372081008709192351820) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257833) (lf 675616915288408076) (lf 15638257833) (lf 15638257833))) (node (node (lf 7600770206283894702214) (lf 131950321729543) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 90673421238059478307602444) (lf 102266124582956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 1130504671069667342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194319) (lf 693632413309550606) (lf 16175194319) (lf 16175194319))) (node (node (lf 5972893719) (lf 13690830855) (lf 5972893719) (lf 5972893719)) (node (lf 1080961229026328744) (lf 13825065012) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48934106488855) (lf 1022408385615937568) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056411) (lf 7010609506107596963860) (lf 2056411) (lf 2056411))) (node (node (lf 34636831121431) (lf 1080987064797626464) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399648939) (lf 9371927876426256826426) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520908) (lf 1130507972691607612) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3277089) (lf 87971265249306) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253521) (lf 3514795) (lf 846773492338098224) (lf 1253521)) (node (lf 1384489) (lf 1080989262411497500) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 9298167937122211463254) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 7969714092754625363980) (lf 1958125) (lf 1958125))) (node (node (lf 10805715087) (lf 10604290078) (lf 10805715087) (lf 10805715087)) (node (lf 8707709976289488486540) (lf 8265069181109560524844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920480632667160590) (lf 1022405086275698708) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507192074417) (lf 8117360104038119899150) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14564139161) (lf 15301910628) (lf 14564139161) (lf 14564139161)) (node (lf 29140480991253) (lf 1080987063388209204) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549291054346862616) (lf 1022413883442593828) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 14093884496544902529086) (lf 120956211920916) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014031999119) (lf 10603446300) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570810925) (lf 117661569302606) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101296800) (lf 1022435875420307518) (lf 15101296800) (lf 15101296800)) (node (lf 3457327) (lf 1044919782925271066) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 8117414157129253093408) (lf 1204363)) (node (lf 123156108132504) (lf 112155286732828) (lf 123156108132504) (lf 123156108132504)) (node (lf 105015911309487) (lf 139652607492186) (lf 105015911309487) (lf 105015911309487)) (node (lf 1062977070778040484) (lf 1859664) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1155085) (lf 3408241) (lf 108864268189756) (lf 1155085)) (node (lf 15637881001) (lf 113260301500446) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 1130481581190922252) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 8117423153333391573004) (lf 7315693645) (lf 7315693645))) (node (node (lf 7748434236364146507923) (lf 1080959577141149742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524477583) (lf 123156980039726) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 1022425977131155478) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 82473304375316) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236565) (lf 1008918475643289676) (lf 18143888236565) (lf 18143888236565)) (node (lf 101717107957911) (lf 8855446061760190873654) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 1022425978204897318) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 792716003158392854) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3539277) (lf 7010555471708161441828) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 13825064988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 8043708269816829296716) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 639588118269378572) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750411) (lf 3506557) (lf 13288210502) (lf 25840603750411)) (node (lf 12550758539) (lf 8855419026968287068190) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 1130484879860072462) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 81373390077966) (lf 7584211047) (lf 7584211047))) (node (node (lf 100615985504407) (lf 981884783385329718) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494582086001678942224) (lf 8855446057362144362542) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832836805) (lf 1022420479841370138) (lf 14832836805) (lf 14832836805)) (node (lf 1900728) (lf 7010501419716539875348) (lf 1900728) (lf 1900728))) (node (node (lf 33537050976269) (lf 1080981567373705302) (lf 33537050976269) (lf 33537050976269)) (node (lf 1405154423310975000) (lf 8265060181606887161914) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 68725987057693) (lf 15235153968) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211543) (lf 990874387568263190) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335897) (lf 3211609) (lf 846767994779959334) (lf 335897)) (node (lf 100617059377319) (lf 981897974504865820) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 8265123242996786741326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145161) (lf 6936669403027247153164) (lf 16175145161) (lf 16175145161))) (node (node (lf 1187857) (lf 229381) (lf 1187857) (lf 1187857)) (node (lf 103915728511141) (lf 113261241024556) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793800333) (lf 1022425976594284558) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 6493974567954688507918) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825475609) (lf 13825531982) (lf 3825475609) (lf 3825475609)) (node (lf 1080961228892078224) (lf 15301640244) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12618104419007622332438) (lf 1130506871300915232) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566525) (lf 7231979442191768993812) (lf 8389566525) (lf 8389566525))) (node (node (lf 34636696870927) (lf 1080989262411497479) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227824150620029082) (lf 9371972912422530613306) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555800609) (lf 124807186874428) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195173) (lf 792718202181648410) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646745) (lf 3506533) (lf 104465416306736) (lf 1646745)) (node (lf 7046766631) (lf 1144052852273938460) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 9372026971011221946454) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941675) (lf 6936714439023520940044) (lf 1941675) (lf 1941675))) (node (node (lf 11879587985) (lf 94566925893676) (lf 11879587985) (lf 11879587985)) (node (lf 34637904994347) (lf 8855446056262632734764) (lf 34637904994347) (lf 34637904994347)) (node (lf 113813011087502) (lf 1022418280415428628) (lf 113813011087502) (lf 113813011087502)) (node (lf 1085498367919587504) (lf 7010609502809062080526) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 50031738724379) (lf 15436128358) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661720085) (lf 8264979114614571089974) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384921) (lf 1022421580024102948) (lf 14564384921) (lf 14564384921)) (node (lf 140204511707326) (lf 693636811356061718) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 855771900802154638) (lf 1144001175226662940) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12685099180) (lf 126457662455886) (lf 12685099180) (lf 12685099180)) (node (lf 827491) (lf 1022425980218163268) (lf 827491) (lf 827491)) (node (lf 3211569) (lf 6493992592248802672672) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548871) (lf 3424565) (lf 90170691190816) (lf 548871)) (node (lf 53328528777233) (lf 1135001672419213340) (lf 53328528777233) (lf 53328528777233)) (node (lf 1564735) (lf 123159664394326) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 124807857963078) (lf 1859747) (lf 1859747))) (node (node (lf 1812062219) (lf 3457383) (lf 120958090969136) (lf 1812062219)) (node (lf 7046832169) (lf 95668115193886) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 9372081016405773746266) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 91268860657676) (lf 1859787) (lf 1859787))) (node (node (lf 1812127763) (lf 918828887084204039) (lf 1812127763) (lf 1812127763)) (node (lf 25841409253391) (lf 100067235512366) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412365) (lf 124804502519828) (lf 53331750412365) (lf 53331750412365)) (node (lf 958547) (lf 882783597659455502) (lf 958547) (lf 958547))) (node (node (lf 102815008776331) (lf 16107044871) (lf 102815008776331) (lf 102815008776331)) (node (lf 93091568025196665124454420) (lf 119858981978166) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777817) (lf 1022435873675477028) (lf 1777817) (lf 1777817)) (node (lf 8389533793) (lf 7010483406417541988374) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1597603) (lf 3522875) (lf 8560145022098342395936) (lf 1597603)) (node (lf 87650737709102135901454371) (lf 963870381587218460) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 140200551866527) (lf 139653010145376) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273252903) (lf 16846094424) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112709673787531) (lf 3424627) (lf 120958896275516) (lf 112709673787531)) (node (lf 3959808043) (lf 131951999451166) (lf 3959808043) (lf 3959808043)) (node (lf 6107553867) (lf 1022408384273760268) (lf 6107553867) (lf 6107553867)) (node (lf 16175177957) (lf 107761535320076) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182836931263069331460) (lf 113258757996596) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 105015105872015) (lf 139649654702126) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 1022438071759241238) (lf 1728659) (lf 1728659)) (node (lf 8389566565) (lf 8117261028144852451348) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537051025429) (lf 963883579015348302) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015642742935) (lf 112162668904506) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224362949183415074970) (lf 15235072038) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 7010609507207108591638) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3490127) (lf 7010609514903689986084) (lf 1171591)) (node (lf 8412490009117514285188) (lf 15435874332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 8265123241897275113548) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960214593576) (lf 6493920523659648335884) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 96216999387275) (lf 3441023) (lf 14764703824) (lf 96216999387275)) (node (lf 33538393350157) (lf 9372026940224896368670) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132727140421) (lf 1130491476929937422) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927759) (lf 7305586271203111387150) (lf 7449927759) (lf 7449927759))) (node (node (lf 7896026202252887867526) (lf 1144014369970962486) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 97318524526737) (lf 9298194936729743179822) (lf 97318524526737) (lf 97318524526737)) (node (lf 120960776290452) (lf 1022435873004388378) (lf 120960776290452) (lf 120960776290452)) (node (lf 2056315) (lf 792714903646765076) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663780156267462668) (lf 1026940570734198874) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550665770) (lf 9371873833230728282170) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853197) (lf 1022425979412856888) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 6051252716781923729434) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1253511) (lf 3359067) (lf 108862791794726) (lf 1253511)) (node (lf 127005875298467) (lf 1008926169741606940) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687948871) (lf 9298194954321929224270) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 6493974566855176880140) (lf 892971) (lf 892971))) (node (node (lf 2214731789) (lf 117656804573212) (lf 2214731789) (lf 2214731789)) (node (lf 103915460010125) (lf 126455380754476) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097464460) (lf 1130524462279262222) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722695761) (lf 8560009904213916385294) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416393367) (lf 14630821978) (lf 12416393367) (lf 12416393367)) (node (lf 3959873587) (lf 927853678659469364) (lf 3959873587) (lf 3959873587)) (node (lf 972895731106496662) (lf 1022435873407041568) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139105000063196) (lf 8117450179329202356244) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 88521357615247) (lf 1135033558995271782) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064504365) (lf 119860458373196) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287299617) (lf 1022438074309378108) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 8117414153830718210074) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 792721500716531744) (lf 77978150488493595035746308)) (node (lf 10625756950164884652048) (lf 927837185984806940) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 34638576082975) (lf 138552827412566) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280612) (lf 15235334214) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624254603) (lf 3359083) (lf 846777890384609336) (lf 13624254603)) (node (lf 12416524455) (lf 9371765731446508404766) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 9298194964217533874272) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 96766418878476) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013707411) (lf 95666437521454) (lf 12013707411) (lf 12013707411)) (node (lf 91277957943850287122169894) (lf 8264979110216524578862) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434513) (lf 1044959918052671508) (lf 62127843434513) (lf 62127843434513)) (node (lf 974899) (lf 9530114062) (lf 974899) (lf 974899))) (node (node (lf 120409073868939) (lf 16912449543) (lf 120409073868939) (lf 120409073868939)) (node (lf 31339772698647) (lf 138550679928886) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398278219) (lf 1022413883576811558) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260675) (lf 87970996813846) (lf 3260675) (lf 3260675)))) (node (node (node (lf 172037) (lf 3260741) (lf 10738073632) (lf 172037)) (node (lf 11476983971) (lf 1080963973643681820) (lf 11476983971) (lf 11476983971)) (node (lf 140200551768223) (lf 139653278580836) (lf 140200551768223) (lf 140200551768223)) (node (lf 131407277777063) (lf 16846127196) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918813498284261508) (lf 3187075) (lf 8560280146579838173246) (lf 918813498284261508)) (node (lf 11611234467) (lf 8043699237328807100446) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 1022425976460066828) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 1044912086343876620) (lf 16980484325) (lf 16980484325))) (node (node (lf 47830836387863) (lf 125353251864628) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781442908838841073806) (lf 8043708253324154880046) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569923) (lf 1022405086678351898) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 6936696429023057936404) (lf 8523800663) (lf 8523800663))) (node (node (lf 51131384569883) (lf 1080977169327194190) (lf 51131384569883) (lf 51131384569883)) (node (lf 855785096552431766) (lf 123157785346106) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 68725987057755) (lf 846773493613166640) (lf 68725987057755) (lf 68725987057755)) (node (lf 3260687) (lf 7969849206241004863510) (lf 3260687) (lf 3260687)))) (node (node (node (lf 57349) (lf 3260753) (lf 8117423166527531106340) (lf 57349)) (node (lf 1368103) (lf 927853678659469340) (lf 1368103) (lf 1368103)) (node (lf 11953832472922519257092) (lf 8855446073854818779212) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789404873) (lf 8117234002149041668108) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113810124955787) (lf 3244417) (lf 127558113624156) (lf 113810124955787)) (node (lf 90673421238059478307651620) (lf 11543150636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947140) (lf 1130494775464869902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449731119) (lf 5903651735997144842254) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677910037) (lf 1135009369739460666) (lf 1677910037) (lf 1677910037)) (node (lf 132503030833321) (lf 12214255668) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 16845586458) (lf 1761367) (lf 1761367)) (node (lf 1007675) (lf 7010591491709087449108) (lf 1007675) (lf 1007675))) (node (node (lf 18144022454287) (lf 1035951068523839584) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124557991190806554) (lf 8265123232001670463546) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980386013) (lf 1022438074040942648) (lf 16980386013) (lf 16980386013)) (node (lf 3178785) (lf 7010483408616565243930) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253509) (lf 3490139) (lf 120957419880486) (lf 1253509)) (node (lf 8486322021408760414342) (lf 1080987063388209180) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127007486173379) (lf 9298140915524447191126) (lf 127007486173379) (lf 127007486173379)) (node (lf 811051) (lf 7231844329804901122060) (lf 811051) (lf 811051))) (node (node (lf 5436088337) (lf 131950455947292) (lf 5436088337) (lf 5436088337)) (node (lf 6936768500368374268044) (lf 7600977387255553949740) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523106831) (lf 1022399588717477908) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 8560027918612425900046) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563877013) (lf 15033171975) (lf 14563877013) (lf 14563877013)) (node (lf 12550824099) (lf 1144027563506122804) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210438467608) (lf 16845635616) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089087) (lf 9932767252) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282383) (lf 1144046255204073477) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860077) (lf 131955086458956) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101296856) (lf 16845865020) (lf 15101296856) (lf 15101296856)) (node (lf 3506477) (lf 891797393983979546) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 8117396142730743578656) (lf 1597573)) (node (lf 123705863954577) (lf 1035923578652311580) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823216672815) (lf 126458467762266) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307766132901) (lf 138003205521488) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11476885643) (lf 3506539) (lf 120958627840056) (lf 11476885643)) (node (lf 15637749925) (lf 9297996769550045495326) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 9372081028500401651824) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 8117414146134136815628) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161207443) (lf 981880385204600878) (lf 14161207443) (lf 14161207443)) (node (lf 97318524510375) (lf 113261375242286) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553901350691461298487312) (lf 1022420479572934678) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 111830139851395718072385586) (lf 5903633724897170210836) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983952621706) (lf 17046683655) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 93696104730988573316399126) (lf 8265105215404137693238) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584816600607743361050) (lf 1022421580158320678) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3547567) (lf 747680006884605974) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3440973) (lf 127554087092256) (lf 1220741)) (node (lf 55528894275619) (lf 1135009369000722460) (lf 55528894275619) (lf 55528894275619)) (node (lf 1144019321196232862) (lf 138554572243056) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1071984270166999206) (lf 5903597691702104670220) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1171471) (lf 3416479) (lf 13153992772) (lf 1171471)) (node (lf 12550791339) (lf 8855364983772758523934) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 15234859020) (lf 14698504387) (lf 14698504387)) (node (lf 16980484269) (lf 6493920524759159963662) (lf 16980484269) (lf 16980484269))) (node (node (lf 84022336846697872777953286) (lf 12214919222) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 9298122879135705120814) (lf 1450033) (lf 1450033)) (node (lf 14564352149) (lf 792718203456716826) (lf 14564352149) (lf 14564352149)) (node (lf 7986667575) (lf 8117288049742616723476) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537319477261) (lf 1008923973335646294) (lf 33537319477261) (lf 33537319477261)) (node (lf 31339772813337) (lf 138550948364346) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605853) (lf 124806381568048) (lf 68725718605853) (lf 68725718605853)) (node (lf 3277077) (lf 107762206408726) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598023) (lf 3473751) (lf 7010591501604692099110) (lf 598023)) (node (lf 56628540203047) (lf 1035940071326973980) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758963909) (lf 8043744299713359953998) (lf 13758963909) (lf 13758963909)) (node (lf 16175145189) (lf 82472767504396) (lf 16175145189) (lf 16175145189))) (node (node (lf 7600842263877932630150) (lf 139647037456389) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915728511147) (lf 8043618180232095678508) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939107644646129676) (lf 1022420479036063758) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194287) (lf 8117261024846317568014) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214797333) (lf 13691314252) (lf 2214797333) (lf 2214797333)) (node (lf 8855234388183685070992) (lf 14362001460) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 47834326425623) (lf 1022413883174158368) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056379) (lf 846758099175309332) (lf 2056379) (lf 2056379))) (node (node (lf 34636831121423) (lf 1080987063388209159) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399648923) (lf 8855446063959214129210) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 1022424880169648188) (lf 1843297) (lf 1843297)) (node (lf 3293473) (lf 8560009910810986151962) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1384593) (lf 3375461) (lf 8117414165925346115632) (lf 1384593)) (node (lf 2751782949) (lf 1080990361923141660) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 9298194958719975735382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 8117288045344570212364) (lf 1941731) (lf 1941731))) (node (node (lf 11879456911) (lf 10604306462) (lf 11879456911) (lf 11879456911)) (node (lf 8707709974640019669132) (lf 8855364991469339918380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 113813078204559) (lf 1022407285298987028) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057856689) (lf 96766553096206) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269787) (lf 15301640199) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 1135030259721961524) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101272279) (lf 1022418281489170468) (lf 15101272279) (lf 15101272279)) (node (lf 17114808558) (lf 5903651740395191353366) (lf 17114808558) (lf 17114808558))) (node (node (lf 720663361889681550) (lf 927828389891653660) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 68723570810909) (lf 119860592590926) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101264032) (lf 15235268670) (lf 15101264032) (lf 15101264032)) (node (lf 3506479) (lf 118757591285786) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 103364830920736) (lf 1335435)) (node (lf 123156108132496) (lf 123151745187868) (lf 123156108132496) (lf 123156108132496)) (node (lf 105015911309471) (lf 125359358771296) (lf 105015911309471) (lf 105015911309471)) (node (lf 8707908163813707907236) (lf 2056272) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 42334217805837) (lf 3457393) (lf 990895278289190972) (lf 42334217805837)) (node (lf 1400875) (lf 117658348077086) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 1022398488668962828) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 104463000387596) (lf 7315693613) (lf 7315693613))) (node (node (lf 1220629) (lf 1144009971924451374) (lf 1220629) (lf 1220629)) (node (lf 105015240155279) (lf 125356003328046) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 1130512368188047382) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 5903651739295679725588) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 1008918475777507404) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015777091751) (lf 9371954895824997842998) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 1130512369261789222) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 96767089967126) (lf 3227913) (lf 3227913)))) (node (node (node (lf 122887) (lf 3359055) (lf 792723699739787300) (lf 122887)) (node (lf 88255274378863047984037892) (lf 14362001436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5570617411) (lf 8265069198701746569292) (lf 5570617411) (lf 5570617411)) (node (lf 62129454243941) (lf 8117206980551277395980) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 43433863667727) (lf 3539325) (lf 118760544075846) (lf 43433863667727)) (node (lf 1417261) (lf 9298140884738121613342) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1022399588314824718) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523751535) (lf 5682272792713718054926) (lf 8523751535) (lf 8523751535))) (node (node (lf 118208171548823) (lf 1008906381149601846) (lf 118208171548823) (lf 118208171548823)) (node (lf 11216124826914795126800) (lf 9298167915131978907694) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14832836757) (lf 1130506870898262042) (lf 14832836757) (lf 14832836757)) (node (lf 1769656) (lf 738671708118220820) (lf 1769656) (lf 1769656))) (node (node (lf 51129237020685) (lf 1135024762902249558) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416639145) (lf 8855355991966666555450) (lf 12416639145) (lf 12416639145)) (node (lf 68725718491165) (lf 1044959919931719728) (lf 68725718491165) (lf 68725718491165)) (node (lf 3227927) (lf 10066984982) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598041) (lf 3227993) (lf 103365233573926) (lf 598041)) (node (lf 127005338443943) (lf 1008919572671741980) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 9298140911126400680014) (lf 1630279) (lf 1630279)) (node (lf 16175145129) (lf 693631313797922828) (lf 16175145129) (lf 16175145129))) (node (node (lf 1140973581) (lf 1089564) (lf 1140973581) (lf 1140973581)) (node (lf 97318390243469) (lf 117659287601196) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 124804099866638) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718415) (lf 7010483402019495477262) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972959257) (lf 14362001413) (lf 5972959257) (lf 5972959257)) (node (lf 1466419) (lf 15435874356) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 1022421579755667488) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389500989) (lf 8117423157731438084116) (lf 8389500989) (lf 8389500989))) (node (node (lf 34636696838159) (lf 1144039658738401380) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224227824150619963546) (lf 9298239979323086733370) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321745) (lf 138001326407740) (lf 6510321745) (lf 6510321745)) (node (lf 3227941) (lf 8117360110635189665818) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646761) (lf 3539301) (lf 891809488611885104) (lf 1646761)) (node (lf 3288670245) (lf 6862963501421172195358) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 8855446081551400173658) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 7010501415318493364236) (lf 1958115) (lf 1958115))) (node (node (lf 792721505079378060) (lf 11543085061) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 34637904994343) (lf 9298167914032467279916) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071970524325265550) (lf 1022420479438716948) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507124990128) (lf 846754800640425998) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 32437673615379) (lf 15435874311) (lf 32437673615379) (lf 32437673615379)) (node (lf 64324987297813) (lf 9297996782744185028662) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272265) (lf 1130507971080994852) (lf 15101272265) (lf 15101272265)) (node (lf 140204511707326) (lf 8117261029244364079126) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 855771350710796430) (lf 837764092583575580) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 138551150198956) (lf 131955220676686) (lf 138551150198956) (lf 138551150198956)) (node (lf 843875) (lf 124807723745348) (lf 843875) (lf 843875)) (node (lf 3244337) (lf 6789140497428692369440) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p31364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ce34586810a02300423d8c3308ce38424a2cc25241e19343ab86810d161c743a392210bfa18f439c8945244a483c32f922f2463387c2f58d6ea45f05cc916c0fd010126fe38e8407081a0ea45c749458092011c025804d129e279c1d684ff0d8a1cb44a289b1081a1dd446488a1110e47a42bc89bea457264404052298f0616044b64d998ea6266439686c50eae252c3a3891308220a9c49283eb06c60f1c413882b119a1dd249bc75313321d5c4a58913082210cc49b82571b3148863409221244f195c37c52258d02488e32e86f8a443488490f8deea44348843ab8bb0a44330b41f88a44939330bc3c18c1e938f27244e38080939b272c4e68080a43f1d5c200521d8ea61d5c219921c847f018411f87dd8fba1e7290ec2711b31486e877880aa43315d43d0c0610f422182908d2110f3d485e247815f0bce15d490ac51b2427217c908c8ab1099483e34086f8a41b011c19a47df91561f7a905c8c923f247a2437c1750101065e397851f0b2621bc43a882511960f2c3358774832b065c00e8194a4130d24903c6d7066148161e591fd0b31480e294844708e948061d883a90226059c0a251ff86e20dbc25751fd904e20ac43847798ea61b643bc51eb8e6e47aa8bcc75522f145de3a8917690ab22b442a50d58a464352448c6c10a1219cc44884f0908f21d4423511f8e9e05f42da911ea3f720ac41351f99142221a8c1c6732306208a8bfc74f081a45fa8fbc74f06ce102c1e351f588e618d28f9d10b116547c628f8590907f230c41f51898bfe46228f7c0f701a947b6343871f0b4d47ae09a8396a3d3119c31451e78d521da2883c5bb0d4a027c88351e5895213828d0c49d0101437625685230b8e169a86cc75721b20f8486e836f06e246828f1c7a100c143663ab868d05760af486c51e18fa6205645588149123224445b884090c7218c40cc8731031156e28f855aa38f15dc8e351df8d561be28eec6d70dfd476e44a8672a3b3107c10c51d78da61dda8eac6ad096646ca8e9c6d7065947462e2876aa33f119c78548b58eae1c8c1b78371233e16a23c9c7931169473e15b868ea39b1d5c21286e10efd472e0688500a393116c27051c78a4215928e2c8c310cd470e36a86f88efb1b4c3be51c1817e3b928dfc1351f6546f6089814aa3031d5c1b49180a3771d5c1b4841f07b946e6292852700510d663ab91b886ab0d6403b8354a373109c3be51b78eae109c3bd51b582820ec28d9c6d50d1d46c625a84b1005118b62ff862ca35f12a48c951ad88561de28d5c29105161872447c6030c0e09b23ccc799111e19ca8d4c763234f19cc45988c3111d469641d88750fdd1e563ca886ea34722dc43451a18972467e25b8028895f12bc2558028a2134424434519d804a064a224c0990892046c014519b8c7e18aa8ccd18d118d465e3028607005120e64508838a32b1a6428484a3013e13528c9c6b92281464630086af0c39463e06882b708460cc23fcc14107551e5e3cb87f8a31b22b4442518b85420ce418750e5a1ca19ca8c4c4670c59461e44388a110ad45b63ba916d061d4616339886d2307228444a5181883e0f6a882d1050ee945fe1b383c6a2fb143418a867109e545ee1538367079d45e62e48766a2ef173c3b351758b22135443388c31065422e37886eb211545ce43388c3116545c645087f4a2df1d2c1538411062a1dd48b6c7f5114223228b5c0db01b2007403a8144a2d309ac36e826ea2cf0eec03088170f43226c3d05165888211da8b1c039051608a4124516187420f0a8afc0fd04454576025828d063609aa8adc7b322b322c43e851578a52168a088c0e70411043e088810f0e49455601b836d0255454e3918562a2a300dc0b68080a26b18c424c9134a29f180c319868ea29b08a4123514b809a11142548474a2931804302845ca28f0a3414582f0a28b358c2418d64a287125427051418eae0ac43475135809644d289fc04b051e020289ec10d025544ee21886e1086944e6086816d025544de256868ea26b09bc0138478a26705c410c5131809a1264040512f8236148c0c9512d8c061d4c392512b85ce02b2894c0ad015e1ae4178512781f20862056c03501591f7645887dca24b0a2c8924e8581f23a12892c04b045209ba40fc31b00960a3413847c9903e22dc3e451238e921c1c2ca83c910ce1c243cc88b30ec51c1e3a4881d104a1e643ca88b310de164c2ca87070cca1d8a890c40f017e078a88fc3cd223b1c542cb511b8ea21abc3b451198e961cc420c8774a22f445c3b188b30f32207445183c70cde1c5a88bc6630cce1c5c1e39115914e22b441051138b8217ce2c085f2a223148c2e090f58eaa43d2887c6e30a0944360c281890051442e461881ca2131e4c46251078a0e128c26a50d7a1ae16a2876c6a521d9441687883caa1d317f4395869f21d1440e0a08564a203180430d50ff8f7e22ac3d650fd89361cea87dc181079d43e609a81e0a1ef1d5429490f589661682879c60108b6188a878c8c521df22dc40f50ed813e0b4a875c363078d43a611d8612a1cf14a42d450e5916e2242871c36906de09ba870c74d03020f2a86fc8c3118143762d3872307c1436e04f81c4a1b3169c86bc52f0a6200a210fc6030dba09a431d421d843a01d410f447d888a11f286ac5c90b41434e251846709e1434603a807b06b9) (ReplayFast.packedGroup 6 0x1a6c2fe87290e9203146af894912220fac1538363078e1b2440e88231042230c45088ad11661fd444a88a70ec60c3c33985ab0c4a128438b851d0b1e16844b34d5f88422654914873a995b00dc01a8d01195a06c46af44bf8d3a1cac2fe874f054e0d8c1e3881d1046230c4508877112a183433984c3097e32c26e6c3730e4937263a782a708120f1a6e1c5ed22bd36a61b482b107620f8c1d481e52265368e037806d23b1367e79e9003036239fa6ccc38310f622844044d95880a0f6a691c03500720d2415682f29a3f0b3c68cc879115a1faa679c6850dfd33ae8b8882299cf445438b4ce3847635e266dc2771b5533667748eef0c4e3bb266ac3490809327664e8035007238e40738eda993b00d401c8c9c999f13e437c4ccb806a00e437d868505e5327607080df1cc924fe3688636926f180449b4885910a22b442149378cae186a443c78312d9217e2bc8562909f228443d40c5818a263401b803b0ea61c6c4ca878312da066e2c08548818b0314907865f2442221c49b819a8f5705a41d6451788322dea0cdd2250d02217c37f40c59c3e489491085fd241e221c34086ff126e066c062856d0c9a197c31e87550ea61a2c2f5851701ee02042be858b180e2fe46138c131842147c362894f08be13ea28cc6c50c51145e2f58681033603143458581127d03160cd9225241e197c34086ff2442221c49b89390c121a2c39f8517018a03dc2fb893e8a2f17ac2f48e16818b387c0408167029a45443aa87570dca03bc0628517109e226c3ea82130422072c20081950f5606cc0d08cf28a2f146428b848f0906122425e8e0b1c02110422e47ab81de378c68c8dd5091e075428c8211109e226c3ea40c58782059c0a687530eae3274219831f03960bec1a4821107fe48e43e78d1919b222bc02087ab01891e7e455879f00c1331e429820b10521f6265ec519242201824c0ca8708222a4249fc50117f11f7603087dd04791d1e0b380808337066c70f431b863609b20cdd22509da483c3269221110e24dc3a38477004211ec34086ff0cbe1c6c0cd80f723de02042be813f0ac9066e912920f0cbe221c34086ff244224dc3a384ed0c9a11ec23b8021004a217c2f589390336260449f4c9d886e10d41a683c1010126069129221241e221c34086ff126e1d1c32f84ed0c9a11ec23b885f0bd6009c32f89390c9a1c6c2bc873f0aca17dc0b38141010209bc1a68da9163a308412b8b88927f24fc2b085f7154524fe38d893b8af215920cdc7550eae072c0cd8ceb039e353a49cd22f12761cfa42fc85f0e7e48bc6b7485f927635ba3a3d221241e221c49b86810dfe193432f863d244a38444c0873f12761d1c6b747bb90b61ece45787ba8e8f1cfc70f84ef090624ec3ab86e50bd603bc3d9835101f603dc3a384671272100c66c47b38e7e02040b383c10f66389c39f808102ce05343ab893f0ae6119c2aa8939080234623d9c7530eae072c21a8d2b03aa37e23a3c7270d3618242fe8747090613bc6718cc7193a17940af802d0ae6217c42e88ab116221343d9851b097a132c2648ce70c1a336c43c845d115a150c01388b9197a091c3b181b1024e0df466549818c9a197c2bc8e1f245e26046b74cc18b1602024c0c5eb1302301c2338c20930313bc2c5808101ee33aa4aec46717d925068fc886c927f217c455893d8fa6084249dc171245924e65d983eb16bd24de34086ff0e4e1a6c326863d0bfa1d1c38d868b0092011c02684ff126e0f9449c87390ace25744c086c712c61ccc8f48881118621dc459860d0ec611342d5854487231b1c39a91e911060e44452c8b7114a1c5a49cc68b008e1a0402684ff009601243aa87530e3a1cfc1d689391276348c6608d1f09de257249dc68b008e1a0402684ff12ba24ec0258047127a0e3c6d184ef199d24f66e684ef19a924ee026804b1b920e3c6cf49398ada251c49e894112721b1449f857b1276147c233894e926f1a2c0238681009a13fc02580490c9a1c746cc83ad126e377c6e18cd91b2a376c68c838f09de24e249bc0490e3a012c1d6923b07de26044828349126d48ee3ab894a9b3319343ab87392476252c1f789811b320d24482523b8e36012402685670d16011c34084ff1bbe378c66c8ddb1a3213bc4d3c555134d48e691c8ad507d62b3a91cc3ef07ea2d424a2c20b128a1efa91bc8b10f6548ce2458574a4571f4c109493f927e1e0c4a348878d02221c37f521d8b0e02028acc169028520561a083bb102a1ffa3d3d1590f4d482e61d841116492036456880ca30f1cac6bfc8ad114e1c5a6bdc8ab10bd26fe3e789b1915e1eaa4a2c8ab0fa5221e907864d0cbe18f491092250eae251439f89b1137e019c03a816d02ce0f046818887069248746198b2504ae2e3a443c7571a0618241a9824d110e30ca681cbb7081a2e3a443c75707fe340c18f85fd0e8e1c6c34586810aca14044438c0e9a0735fc6818dd506fa2d8a443c72d0d8a1dd446488a1110e47a460049bf8cbe26fc91549e7a3f2208a4dfc6090eae0d441268bb70eae0ffc5758b6307ce08ec6bd49b18ea630ea4a7c7330ab2461c31449458ea630ec90787390c9a197c31e92210bfa48944a2858b0af6303c919872f0e8e1a2c3408757008e012c026894f13ce26fc27f86c50eea482c4d85233981e020407b92329097212c91ac8b10f4d)) (q (ReplayFast.packedGroup 6 0xb3a643c74d0e96321a867c6d50c0619348fa5021a04242ae0268568a0af181c344824905e541462c3873ea07b0d443fc4c778e5a1cbc63b4edb87823b6a81cd0cf20a2182c85d47ab87821eac3a2461ba1fa186a813c5790e7d40862b48565088e11da7afc5210a913a7674e8f5f0362408a801c173044533062c48cc09ed706740d88e609ec705a40b3873e9ebb1cec39e817507853d062c585f69e7714e43924eef8daa3bb625485009dd7148c3924ee99c02008c089826d07613b6e1df80809d4330cc2338c0e9d373a6c0da81b91ca13a6e7ba81b11d6539fe32f83bf0e7938e67368f31037e408a70bc5890bed38467b78ebd09de3daa705cf05215a13bc8554e018092012c1d84df99db23af40d28e409bbf3f4c7c681d91dc5376e00c801b032536a65548c250406292a6d1c5850e7504f61e0813d0755357e36a9222995b17fc364873504ae18aa3a1c03700761d0a2afc55f0e7d20162fe8877100a183c1c1863d12670ecc39e487b8c06234a015c02b1245219e19b86fa805700ac691898d12020fd401d893712ea08ec20280392099207640487ed91421fb23a1c5810a99018e01a803b09d500ae49180630056263401d8937018a1ca43a489751222252434d83eb10ce1d8c45988c3103a24fc20384110e85219e38f8037007616ac2a547f5897e2672031c9230056180c4be891100c601c4447806f006e00e43fa89330786095c6c88cf906f635ca3fac03b126e25d403180710056223c301898d00da03142c7899510f6219c6d487f490cf1a2439083e302ee163c4ca8da30e4e1a6c488806300e2223c3a488df1abe32b43b1841b116623d446191b50316219c4b08de312cd21ee4c6803b126e25d4393802b0c0625f40628ddf10f537560d28d2e9b3f119c707402b8056248a66cc6d50df532767e48f2b034a399a015c98d007624dc031801500e200ac13588d3193a33644ba8da31266244420b87311b3d368e01a803907ca0fd448082b105ed367e34d89110e521b343a48dda9b2b1b542814cd98ede01bc03883c300c600541358037007210cc4888949126625f4208825720ae3d041bd9038927f0a9c87548d38c9a24fa015c03b126e32740158975131a1a6c39487491222252420883eb054e0d8c1e3881d118622cc3b18d5f11bd00ae64e802b131a00ec49b806d00e2031446983530dea25d43fac07100c60054136806d06a60da43948901047624443fa840708360ec447a81e5080a46ea64ec0c523ae265216bc2d70d1d234e0368063002a01c46d18da904da230632688a78da21be2015c03b126e00ac4ba48958dea093c19b830e805726340368071018a00ac1a986f510f60ffc01b8035007224041fa823b200239f479d81b111bd21ee036807106a61a6c2fe872906d2163c4ca890107ea08ec488897d0d9a0a8439687f5080e365434286fb0c7a183c43b8879118622b444087eb0c560bfc16747f5922201c4031801504da1a6c3a4806d002200e43fa903d20720c0477580d70ff31b5437f47f592fa1cb448886cd00e2018c00a826d0bfa01b4008841f01a623d43fa863d0c1e375443b47f592fa018c00b803900e61bec36a895b08ee02fc66c46f58c9a167e36886fa8b1f10843be402b931a03142c7859f00561bd4488841112911bd634d85fd0e521d2401a803b1222252436683eb054e0d8c1e3881d1046230c4508877116622543fa8612805703143a180c5131a163c2cf869b0bfa0e24394874900da00ac0088063080e234c4888995129210b41f582a706c6034c1e38c9d103a230c43b88050c26183c1c18387091a056414491668b3f1a6c2fe87290e9200d40318015007201c41b482b105ee0f942cf83e302ee1d0c48888df0dea106c47a818b12ce16dc3b188bb117222cc45088ad118621ec40388670c1e378c31e8961236a1fe413683b30da218d48a78383094244723a1c77d13291bd601b80350072367a2cfc3e50d3617f43948749080e10844ca87831222237c4b686cd1abe1d8c45d88b91166228445688c310f6201c460860f0eea1c3c397838312c20ecc2bd863d0e85163e4c6869b0bfa1ca43a48035007603142c7877d132a2444366859f12920fac153836308220f1c40e88231186228445988950ec619cc2d584a109d2254c26284c11d35167e34d8749006a00e41b482b107c60f6c179817707ca237c45386f52282357c250876311661c94461851d0b3e219c2cb8966914f0da41ed83e507c605dc488869b0e92018c00a8071114e106c47a818b12ce16dc3b188b31186219c6f18961236a09b43688635229e12842ca4de38a3e164a422c8a11089229e01b8035114e182c7b18ea10362409a453c037006a00ec7ae902103623a6a2c7c58f0c9a25f42c7863d080e263434d85fd0e521d2401a803b12221b246ef894907d60a9c1b188a7078d377e48886c9080e1a6c3a4803500720ac421082f7132a0f943968ddb91be357c3b188b31bab230c46087749abf00d401d85ab0b7e13ac4a94ccb8c4a39ac0d28fcc8c4b06740d88e5c8b1f163c4be893f073e1cf22c7c407131a1a6c2fe87290e9200d401d80c50b1e18944a4891107d60a9c1b183c70d92229e40e88231186228443b88b3112a18343fac7630ce616ac26084a109d2254a312c36911be1cec39285810a6625b42de90ce8b1f332c19b8407131a) (ReplayFast.packedGroup 6 0xdca86dc5ad02f6436a31cc64b0c7146ae3ca85928c7318d431c86750dba46ac942826aa513148c2a252878dba18d2942c2290c394a0e2208474a503174492740c78572031c198527f82da0f0a414c3f70ec5113e227882900c149f63578766a4f7125c24c873a8c37196430d5279856e0cd293bc7950e2d49d604880d2a4e71cf4938c49f0e7d46a625191a8a4df17342f7526d82ce050a296c52d004a11da935c29d0cc149a614c83c290b3129c28f88831112468c42388590b3213d40ec855ca4cf173c2a352658ab2498e42a886aa4c3200c3ce525f82da04aa92ec2b707b5496e3d98594a4b3104c4138868a4af0d8c1e448058476201292ac09101b5494e087812aa2e717342fc47b3a2e61d8a3c7c7b30f1d472625486b10b9a4722928c6b12391493e35a8766a49b19ec3b3524b895213ea924c5ad094a227a923c5c7248b148c2d052438dc21dda8f4c5ad23d14906370877ea1b7080c86d45cb8d6a172c3b3523f8a0e22ba90bc2a7242d48f63579176a42f0fc43b191f307954846422886ca40b1ad43b452018d6a174c3b351f18a3e16cc8f4c4a50b21476e2e185a0a3531d2415383f12351474614d8660a35b129c2c8518b8226050a8bdc79d10060d0a296c5690ac614b40a151758a5216828b7c69b0ec545b615383cea2d71b7c3bb4843908621542ac516181ee03623c6c2a1112513f634184fc8267110423c412f825e04cc3c6878e900b1cac40243918bfe0e4265ec045197944a63a792049123128c448511f8e9645b288bc74d22e943ee3a49116a1af011c90850578c02415a774c36d1dd1253e2ff894ea1a7129488f4f6b9c0248020cbc74f032d3bae3aa90d69bc700d4894461b8c02186a49fc0ef242d234639991e891871d548e848b78d9a45ba458c74f21f522be36390d28c5717fc31548ad8eaa3baa2c7c7530b1d22ae3a991ac915306d47b5462583661892451c74f127d14662ff85188637012c18d48a18e96378a44fc74d23e1226e0b3916091331b0c8c54897809245aa440c40922f521d6045912e87971d3c1e5460d8bfa1832091c02f024518a62ff8628847b00c411e444f8066113a228c03308a1029601680a4814300b405040a3805a028a09dc041027504e60208138826f010409b40c1807e0302061c03f0185096e021825a84b3010c12c4127805e049a092c02f02491fa645b87e8906b22dc41a47db91861f6a417c8c31101003e44d800e9057226c41747e391361f8a3d4c89b0f51200644d88008f5f226c3d747e191561f823dfc8ab0f7d1ed645587b4844f20ac11348139056204a3f8c82b0fe11f3641587cc8f8f20ac3e3485990ea216241dc87510751f2e43a87ca8f8b21d43e248939142476a43cc8a1113d201e4568806906322b443c4829905220c2432c82910c9214e4148852911b20a4468487390e62232401c87310051f9643987e4905b22c4416478d915e1e3238bc8a90e2d1f6e45187168ce7226433947a5912e19ca3d1c8930ce5089e3ed822680c31e94030479d8f4601823cdc79d00c11e3e3cd8060801f1e3c00747918f22003a882c4110d9a1d2c0be82a72209209e413882b119a1dd28cdc6bd0bfe466a434c41303020f2438a874b079619c4387866b0eea231445b88690b310f1e3a783c6879f1d3c1e743c98e9e0f221e6c74f07991d8e3a487628eeb1d2c3ba45958e9a16522ccc74d0b3116463a685908b271d342c945978e9a165a307c5fd0c1d18462fe86108c2717f430951b5809a46d28a0c047228140f6356903ca2b301248ac523b8d561fe2031c6ab00c503163a880c4a40701349015209855a48223bec7530ef9479e3a891e6a3af1d4c8eb5169809645a28d5c601235545960269164a31f1b8c8c751bd809246f2873c75521cd455e3aa9156a29b0a2c8a65139806e44e289ac291226944f601b913ca45b022c895426b809609aa136c04b04d909be025826e84e7012c1394479809a11e223bc04d08ed11d6026847488f7013423d447d809a11f23bdc7530ef51dde3a987768eff1d4c3bf4271809609c2123c039048d438e02590e28b4b1d542d245a38eaa168a1f1c75707c516a63aa85a88b431d542d045a78eaa169a86ac75521a91dae3a8876a816700d405940af806a02ba119c6070465112e302844a825700dc09540d7808e035a06dc04701b518ee301863a828b01240a241478092051a0a5c04902950526024814881b3011c06c40d3808e034a06ac04701a902c601a80b0816b00d405a41438092050a30ec6010c39188630086208c73180c31c46378c0618da31ac6030c69091601c8244849b00e4126424980720922125c0390495117601d845c87b71d5c1ed43dd8eae0f721efc75707bd0f863ab83e08c3f180430f46238c02188a3b6c7510ed91da63a887688ecf1d443b34c878e92321a86ec75521b924de35389369a471ab469151ed8eaa47b2447c04b111d452601d9148a453060438390e08f1b1e340074cbd81e232f2912c0f122cd4886426851a997b120c65e521181a6024c907c0950d1d41b637686f120d947d661b8b2506722baa8f7c4790c0a111c39251d98e4a04748ec452b8a5614b401451d98d121a1c04d91968c571b1431551b5888a11da8a0c09501a94476023804b065d234e301826911a54456300861d0e7a0a547ae50fd8cae1cea875c69f0476))) (q (q (ReplayFast.packedGroup 6 0x45c418880b703ee45e40cc47f58532226c203876f0cfe1a1c38f87210c02180c31e873924d615941a4835123de10cc27d83c11db626a44e6892d2662246436587f4897f101ca0586b70ede0fec1f286870c02180c39e863d281e1984a048035139e272c4968d230d8a246425f93311339503e39f873d28161adc3b385ab07ca01dc14d82970cbe400c5218b5b184614fca06940f19f61bc4683540f86c606741e49179204e20946098c070f2a2282a06cd591aa60dec67a540b87f62ebaa04c67f0c02180c33086ff0c06181c18d834906a210cc0408f6326910d967078e250aaa34a2152d3fb26e908de1a486fa844f0a9412a823706ca089aa03c4ef1979501614e83c2a807354471881b50372343c65c9401821a4ffe0459196a7fb1804301807d00f619829fdc07701fa03e482b53f9984e19fc3bb53f790e247ec1e453f5894e16522b8c6df0efd04ee1e183890ae204ea3d0c7a10add4fce33a867d06614fc63599100a7df05a42b08146a7db0a3c1374229845209129f5c0fb01594fa61b483aa960b1ca43938b04a7cf0dbc15d83daa7cb188c14b9100965314442868b28a7c705bc89e53e19d3241341629078a7bf03ec27253dd8d564f6e07c84e6a7b33b947c781df20494f5e024804703fd4f4e0c588b527a54f469e883e0a7ab12b42e185a4a7a7062c9e883e2916b1c8c45a53d18d1a0aec15e8eeaa79f03f480153cd8a3e16629e5c4ad0b414f2614a824ca78f152426e8546a78b497c2a452d38a421c92381d1f10b664b4a380c7030cea1c029e1c5ff11a14f060b28144a77f1bac27843598dbe0d62417c82f116522d62d484b911694ef62948562a4571e7c91553bb8d660bd29dcc4a309e14ede04583dea76b03a419d80a1246a1ff29d9c36907b5229e32488a6a7631e643f353af842e17da9d6c83b10f94eae14b824ca75315142a68527274f497c39f53a58a4a1cec24e845ca747192c3a053a1908a13c29cfc2350c454e7615183c6a737116c49b5399845209aa94bc723270a4a5c1f05397895a12dc22e50f9883243e29cac7cb03c14e4e0c590dc902732b412b888b10260e5a1d2c3a50e494e460a2842d028d4e3e32f802b01014c8e1bd823ca29711e423a914b26454e360a3938b822e04543925389811203cc05680af2696034c9c3c4a90dc6190a275c6750d061392271c4eb0cf6138a663c0ef198e144a9c2c36f05760f829c1c6b30c394e0607787d3109a082c28981cb09da4d2a9bfc0e7005a0104081879b246e4dea9bec17101ea46829bdc1b10249140e082819d024913f627e8502a6f301140208fbaa6ef14cc392531780f64c5a006c137001a09629bac17104454dce1ad829905361d129b8c49908f54dbe0f4877aa48f12b4923536d8dbe3bb2217c6e1085e1dfa9b5c6750d06139a321c6b925d908fe01886430c7e08fa9b4c0fd06b601ec111536781f2400a9b2c4870f3d4d8e36e82690c6d1db635b876ca6c3056c081855502754d7e29a8724a6bb0464392535b820604929acc22d04914d5e2bc847aa6ab0e743925353811602ba9a8c09703254d3e6138bf30b7230ea9a6c1230f7a04e29a5c08901e603529a4c72107594d1e25985a8a68b0a4c12453438b6616dc52951a1807646829a0c5290ac94cfe04380c2a67b123c710487390e621423cec79d10e6191a295c52b0ac90c46153831082671254099533b85be091a99cc3ed14354cde99b83e707d2280299bcad507e628ca99ac31f01ee0d4a999c3f714014cc601d803509c94cbe20782a722421f241e5532d8f0630da97fc75725fd4cae15883dea62b0da498a4a7b8f0629ea994c0f9016905260b28148a64f03d406c532582461ef691b87bca6471b6c34753218116064a98fc09103254c7607980b4a637106c98cc6cd0ee93b7e0ec8ede915f141c88388af107e20ca982c36908424c1498347a98f521eda98bc07506b54c5620e82b707c54c4e25284d68ae31eec2b85311a38a1f0a987c6b7261b0fec3b4530b90960292984c11302893ba6774826d003e064a5dfcbc30a0e2efa983c4210efd4c1634283e2a607104c5da53018d6e1da297fc3690e4921a61f48868a23f1b3488f52fd84761cac30752fb8ce20f3a97cc70f0ee94bde1f588a291571b8445552f586d609b2979c40f054e22c2978c2ad05e94bbe1568330a5db0ab434752eb84760e0a974c5810e754b9e25386cf09e94b9636c863aa5c70f5c39252e1817e2ffa96fc20314914b768d8868ea5b70fc40be92b8a5b319b42c852cf8e521a8c9674b458d9a2d120cbc17d032d20a63948828a5af113426b52d586c21ca496652d38d421eca968c16302854b3e1fa8762a59b17fc39a8d7e97c3102c5f0478d8d9e1e32965c2bd07bd310e25384a518854b2615183ef23ed4b1e05f86cf06214b163ed88b2a5870d9c8f552c186be0f6a95fc68d05e94af625380bf0d9e13ca95dc36707914ae638383c8a56f078c3e68870a56b03e427252b3851e09c2958c07700f6086a957c07908b94ab62378028a55705e41e452a9a03e40947ea92a787a60652952c16502854a8e1b183cca5430a8c1e5529f8dc61a3a94ec2b107b54a6e04980daa5330aec94bc2bd23714a560b88080a3b712b48ed52938b6a1652948c8bd0f8a0712947d0d50cf645e2946c6d90eed4a2e39d86350ada117c2ac5285803e) (ReplayFast.packedGroup 6 0x76499f47b7805e1edaa2dc1f324e9504e3569412a8b3173c3b5545782d24c22985c0f30159218e01a80f90101145624480e50992020c9858514864713dc27c868e86330c64191868e85ab016402d83bb10c648ca166c2cd0cce0b52a2ac4990c6246d2a29c11322b1514629085790a911ef63de8124927b03b449e544f836a456e105915b02495136019848b23c5512e04380c08c4b189472181a11c91081635b82050ed1512617882f701f602baa23c5551a5951160489196a887509c9ff544189de2fe2a1fc04900964d22a1ecbaf081a2e22a1dd42d1aee37041be8cfca873038466f5147a28e09ba5b6c62716d9048e1bc8159024550de0a78cdb820604da3eec7dd19b63632a1ac15f02ae34223dbd1e30f6e0492a19c0f32863022406953458c02181c9a2542f8ba61172a16d42d19fe0ddc67b542d86f20dec6bc47dd850609f46b94225844a1f72a15d42b03660684678542b99fe067469e542981ce03bc65854278032019405754259c42179c71454238112035aa10d4211b7e09e46d55421850e09f46c7541f9126208c1e6541d9c321bbc6dd541b9c5a068c6a6541982ca07b410c53fb80da4fea3ddc1390f7615baa08c163282150564d880c08f4f1e9c1055411821604aa102c205281f1adc8bb52df8de235d290ec6010c0e1eaa6ffcd3b1a660dec6784d618c163582415c82b0f812736076917a92f301140208d1c8bbb032c28042a5a5be2a9a11fc23f0bce1784711423f9c32177470a42058d6e0a94a0889cd040a08fc24f8206847f1adc9fc9411139a0fec11f8035006e506446f423fa7f24524102906d0d6e50444e682a5047e1cfc29f8dff1436503490e865f149225e4a04920114761444a078d06a80319c42cb521d91c248726ffd3f90d6e0a94a0889cd040a08fc39f853f20da3434a0094151bfe5032a0ac92520a20202a00c6b7054a4fe4a0889cd040a08fc39f853f1a1a41b4344865f05360bcca00819d1bfe2d849008b53015e14440458d44a80350346ab8d650de22d82836c6010c0e0a5c1244dff8c02180c0d88dff0cc20a5ca04837b0bd6372a6ffc67f0c02181c32f86ff04920b84a04837b195136ce14b82f292f337fc6b0423f8e72081ea018db2840b1adca0889cd054a19fc3008603057e1cf44bc807f04ea0a3c14c829528024524a0a94091bfe502c3058977185630a45228205040e08fc112906d1b1d25e635b9411139a25e415254198b92252400980110332259c0be8d2f19e206c465054178a3e164a4bccf5d0c02181c124873b0cfe1be42c2873d0c024524a0a94091bfe502c305897912ea3b6aa0ac6011aa63594a0a8d60a82319fc30086030c0e1adc03c807700da4fec12491492822354c6b28d6128261984a0acd710c161bac615541386a21bfa8a4d2012291504615285eb1c39503e3008a1b148a0dec3058dcb0e7238826ffc5eb1bfd502e2f58e20a81317ac6c24db39aca17946b349cd9b662732a01c5e90bd6385246cc8d911b60202a00c34f053a1bea9fcc6b70ecd49ce01b94009b731c84301860707560eb4214826c9b6701b403782229b3f231487783c8993f1804301806b00d21982152c2a527f127464d48cb50362342a4d4c1b50372327a4b7c96f1ad232d40d8819f1a164f8c6a4496f92de328c0d181b519424f8c64f496f837206b40df8d2f27c633d2188ce310346500a152c9a905c20c44a0586b70cfe1a243008603054a1cf4939896f0cc20a44196940892df19fc37f42a596b60b84173896d0cfe0afc15286ff0c0630843008c1f12de25ac611863f0c02180c4e7873924d611fc4e88db31aae35d46db8db9082603bc11c815f127b1e7c49e49d18de235946c28df31c2a03b4208823902be498419d49cf9c421bc46df49a992da1adc3b3867f0c02180c4d4807924e649ec4e692231486307c6108c230c7e273c39d8d71197214fc0d88d0e939f1ce43018c210cfe1a1c38f856309f6301c6cf8bf893530c44a0586b7135227444b889ce93a325b4300860300ee415c1a891d1183e30846118b1d0c7e10446fd49cf9352502c188896d0d121c8430186070d6e27441c2940904da273aa04c73d0622502c3908291139f0ea44e7438582ea020414c838493a325b430186070e761cfc14e8edb04da273e3018c21163a2e2420882571b2d273615290030e7d26a618887210c02180c35b89cd068a0d248e88f5d1c0225b44d449cd8cfe1a2430082f322c60cb24d4c6010c060d1c1a48edb133b474439e4385852a0bca188c40728160f9421b831100f201f4939822307660e1225fc189030a465a21bc67f0d0e1c7c3018049008e01344e8856b0a0a26dc6cf89aa8623101c35b876f07f619fc3008603062210dc21a84bf0e7a503c33087f586921bfa25fc6010c0e0e7c1df8249097e0d1c4b68eda897f19fc34482f3065e00d40798eda8623180430384bf06221eae14a824886230c4425f84070d6e0f94a0583b30d120bcc01a82a5070b18043018d6d1486307c5ad8c210e560d8c39686c50eea231c462880721de0e140ce83c8862312fc203940b0d6e1d9c1fd83e50cfe1a1c39086030c0e18143a8833705c20a6418d889b0fea1cec7ae87ab085214fc8af831101ee140423b8d6d1c66383c6948cb7090e369c686815704fa4dfa188c6031db6004400989cf125a246436288a31046)) (q (ReplayFast.packedGroup 6 0x3132992c42d0efd1e3e081814f264904e63c78138ab0b52c4aa25583837a3962ac0c17304414bb635b820525d9003e0078138aaff1abc311557d807600e4311557b8bfe1b1c25388928c9319249b155798dae10e2abbc369083e53d40c38e010306465aabad461016555ce3438724aae3107c9e9556f83164f52ab6c2b1080955ae36d863494d706040bc8a6aa68315ec9a055698aba18b4096824f0761559e20283de814707340515563aac6408aab2c1a51ced558e1e9901caac3062ca7a555f856e108c1ef555d8946224aaadc1d91e2546a635086cf2351556636788928fc7012c026863a84b309643f187c0aaaf01fc136553f86d20f8a051c08501ce067c0515325a64a04da30fc6b10c3d1f962ff953e8f231f943c842b586d60ad2aaac4b30b49373601280271b99529628494a4aaa747e49cc400f801e1f02aa8c5ff0d8e224aaa7c6c70f315536013845527c9552e1b68028aa9319c41e5554783d20862aa2c11b0331550e8e28596aa8320842cb866d1afd2b060be8ac0aa7f1ccc6bf553d8db218daa9dc74f10d621c46bf91fb0cde0f3aa9cc79f270121662338859273154de01c803505dd54d60bc818114d154ce25484e6a26f1aac89b5531813e1a94168552f80f601d41a9552d8946135aa95cf591d2e06c480e55298d4a224aa93c29906a554960de81bf2039548e7d5952183a63c02a8fc4a70b31547634c878caa370adc1ef551987c61a143bf5517a62e53faa8ac4a50b2d544ea3080aeaa23512404582f6aa1f12a48e5550981f602d28f2c6750d0613827a4c6b523c93a767a49509036a3a72a86c64b0c6d526620e9498a33b00848ce550b80f201f410c4e9daa1206a47e44e399d3a38e40da81b91c95542679081a31e553d268088f49033a3f7a238c04d08e200a2a83c28f04d9541634185a8aa0705a40a25501a1a253fe07e8218a9fb046c0c954fb8092011c0fe54f9a2a645642b553e58c464f9412254f7a3f218b2a7ac369083e0f8aa79c349231d472e37191caa9e30adc21183e2a1a71294339889323f621b486954ef8f2a1652a76c08b016553ae35686fea9d345c440754e782ce0512a72c0cb09f94f460c593d0a9c7042c0a242b5856a098c119460f8d361c9c30745318b46169429894e1897200a2297c52f096e1682a6fc6ad05620bc2a6ed3b72709507e15386c90e9e507aa6dc69d0bfa08ec15083f30f321f9c87654d98dae0ab41a486ad065a458c17854d785624eca44ac89510f5535615686ad0d1d534e10f936329a3126423a47cb8d9a02fc3e58774a99f14a48ed53b7803e008c0c9525b894a16cc92d53b186720a849d882d09cfb027c1f98e7c811b02cc04693b6a99718fc656539d86c60f9c9ce4ee99dd209c2097c041025d000e0ab8002a71f19749c754b58c061c928adc15722b5513e0a8944e889f120422753a58a6a4e928f7c04d23dd224634b8890a22f129488b433383b20cca4a2c107128920ae242882aa9130544a44537f82a24dfa409c73510254b6e2db92daa0af19dc82b544386ce532aa0ac1592969030e07280c2a7f700d4a2142278bfa089a9bdc15726f54df614e937ca6470a04991532d8f0a4cb299cc3e726714d0e2d79342a6670fd499948d18d8e234216fc0fb05bd4f0e33b93faa7331b1c9e148a78d4e229a99dc293267518ae396862a8a331cb428c431b851a0c6a440c74f11011fee0718341282a1fea985c08926150a2e1459398a84703cca114571885a15c2941c4952505031633c80c4a2cb12548b2514d80724532a66c6e301a20cd2a65c2a3081a0f1aa64c42127654bc61a492f0a98f05f42ca54c5a3fa0f32a61d1090ee921be14c886e85bf0a4c16f835ca9830a4c122520f808205543cf42b985720ca490754bf8daa1bf4a5ec67b0a0152ee35686fca97303eca4954b781ee49d2a5ac37b024d52ce33a868505e1200640087d4a963026404b868e814f029c01454af8de22dd2a56c6d509521aac347521b86ce0e5c90d83c6a95719c4335884523f213c43758628a9531aac2548eef294f0c6407b90d6a94b128c26752c590520d8496254a382d608629b0c6a922ed0ccea2e810726c10cae1998685065552863259362a93f02fca4ececd1e22155478550f9a1f21f344669118a9235244270549b87de28d2a4cc36924b91f2e0f187cb1195525e1f483c8a92b03e4a49c08b015942fe78890c509de42faa48c6b9015a138a3dec1030f794d6e0a7935aa91f059c1d08142a1e71ac4879548d80f601dc111548b839608623d3c07b00ee0862051c7a70145030e04380c2a91306740e6820aa6bb072c9c442f9893e522208dc11b26b90bbe177867d05f14d8687f8136905710f49b0882b08a152260b98862a90f126423c5485848a4fc4124548389ba02baa40c0f9015d51fe07584c90145336e04280a2928b05440e6894502711ef60a787bd19b54c260f29308a8fb195c35386faa8f74e2c0a25479892e11d2a3bd2370fa2084aa27c103289d51d604480f3015d51ce1cc8724a8e3148c2d1546f8116378a9b2c04526c951b6009801b010151ae1168372a8d3004400c8080a8cf01d403b839907855196221845c889f011421e844ea8c71b6c31b450382ae140aa30c08d011e1a3a001c02f04261f443e992370f3e000c0924229851608a2061c4ef0185517e1d3915ca8bb) (ReplayFast.packedGroup 6 0x22ecb4ec84f25f95a6e1f786a30546209445e85b702fa1d8c38483ccab9317f43a782a32b915a6631d8637088a5342187c4091b92095c675830ead2f05dcad755cf86c64bdc1f587292b9d0aee1b782bb07c54a4694892ce9f4f3bf480d81d31f4d110e35393e7239e110c9f25695a38a437c2ca85930cd21c343ba5693a76e092a8c4c6c723115a462df86a110515a3e0458028ad1b08ec87648278e2a1c34208882722d956cead9888509e95a2e2098774a1cb1b1c23385ff0f4643948c68841277f4efc9cc5689a51a2a92b43c20314815a1613f833b0ffe1f7c3cf800504794bce3a792f2aa0b54143bf56838a3e06042cc52f38302129cb37882310da4bcc38a8598ad03126423b46298d9218a23c6c5fd0f194bc635692f0aa531d3ca94567f82f20f32b3ec0f7063a564ab3dc411082e2deab3cc6d509f559de16980e9059d1e3634f878c961b1b2c3668b0ca3c3057410991e1077159d620783caace71b5c1a49620ace31a3427b8334aad31b1c23387332ad159be1539558aa7754ec2cc566d8b6e0fc4891566ba3b64d4c2d454b38d5a52cc37f52f98e961b2c25188931046232497c83c690af215c2ae48598e662162b34c1770b3146a62df91a8aaa7554c43652ad8db6099c28084fb019e4ab2b33c6ab239d530ea6188a0accb36f43788e1cacc7160439f56618cae1c02b2fc6d3244d597627d965b892e11e2913c6a7244d596607e835cacaf16d4352809f222d595625990d4aca716dcb1656518a4617042d0564f866e1bfab26c53d09d524ee290893aac97007c0118198862f0a34117831704d51f8628084b1290d1efe42284f4844b09dc112400d8f7e1f84006408381060302b24c7250236166c0cc5647a716050ab22c49b0076011c07b886eac8715e42a2548985c252e24dfc1d301c252244df944a8edb0fec3b65641831651c2b1fc16b227958f61b883e2ac7702cc05a94ed2a124ca400e807502563a72b1cc01d2c6f01d4095563584ae30d2b19c74d2492147c93b4b4787e62d1ab18c09f15d958be35594f10e4247fc8e7529f856e4a7ab16c51f235958ae03e8222ac5330749238bf2ac4f1704a38562582fa588e2d893f4a62716d498956218d561bfab0fc54d0a4a1172b0ec1030f6d586e2528892ac3346441148636ac2f0fac5b251cf8eae473aa92c1b12a495536358954ca26f1d5489b56158e5e578aad9c72d2b6556263559588a5db1d4497655778d1255da97ec69f25f94df6023937c8f5708b43d552c5808e13f209dc1550275366639492c489ab12942d684d4968f1a7c97e823b1b312cde35586fa966b2cdc5a3846716693a6e74d90351e7206fc73c55cd86ce57346e456138b8a58463b3960f8cea1ddab06c3e916c9460e15391831b91448693e8a448f93080c0bc88810f924482b05c86b10e235fc8fd866f07994b2635192c8ac131abcabe52ab86ce102c9555607a3f60f32b02c7970629500620594009b930d9c6e4534d82064d32b01c2a7078d57b634695ecac03110422e52fba1de468c97d55ff8c7a08de35686d7046d032e06580feabfb148c9a34af38d2e2bca9dcc50727714b7636a92dc8f7705543dd450f8a1e13c2afdc04300820e5aa4bc17d292d15fe2a3854b0afe117297dd2fb0b315576350955cab9f573c4104abd82f22af2620c50d0a2231025b3c51116cd57e62e4876aaba71d44ae955f78d5a1fd636b87f4abeb126c2a55109a212578aaf6c6e32bd957ce37192eeabe30ab436b8349065923368fd88cd104a1e5428f87750cd21662af7cc1b02fa292aaf6c0d1065d57ae2e49470abd349f43b386a91855579e0be95158b6a5452af2c6d523bd493692685a4abc71b2c3ba55df8d9a577aaf0c67b0d061beaaefc6cb16694eee15893baabbb058c0a355db817e3c12aecc3f305420ce4a9850e7a1ce1ddaaebd1d71845575615391f2aba71b8c97655d182fa2aeaaa0c6d5295150061b3874d03020b2caa09400a3e747cc1e352c987de4b248f9d1f30ec5573e4038382a8870fb4a2155cd84ae20844068392a5b3231c3ba420f80460642106c8b9116635fc8e292d880b3083402c820ea9ef4e2c0a54857a9ee215aae5c827079d570644089e7195954a615395c0a80350041e74ce78e9e0a8c2519528916319c43368ce711610b2e2058367030254ea160c2c10596224aae4c69f0f49571ea588198ab8b1a4c19c92fd1a33346487555c381165202468c5ff11a22fe2ae0c6cf09461e62adfc3f1148555662539558ab7b1a1417a55bb8d5a0bcaadcc7232a9612dc2d455b788aa112aa70c52f29c21682adac6ad05e9553e2ff954eab671b1431655b1a9324f9c13655af854e0f32ad6c4ad22e956ae3498892a83f17fca0f4b75851a0d5a5b4cb7516d1552e1b5954aab531dec3bb83d321cf1a0c8734b7596ea14245b555a7aa121bfaad2c77b22761ddaad1c6a90ecd469e2ff86c7234d538e0b194e2ab430344195559f88525362acec2570c59565e3669596a21344248d6559ba3fa1662accc1fd03f2024406b55978d962cc28e7c6d7239d535636b94d4ab2b12642b45593851a0d4aa54d4a924751b863a986e1239d56460c7818d232d563e216877aa25305f4894532f82f24cbaac6c42d0ef955b6ab683e2aa33109c0c59518ab171aaca9950239e063ec40e99022ab1312a427255878d42)))) (q (q (q (ReplayFast.packedGroup 6 0xe4446787270f11066eb35865d26921ce430182390c0e0a74137819b06ba24e42fc927f2cc90d766d086870cee00ec01a9331134a366c2648ca68337585cb6b8607164e0d743018239053a09bc33f8689066a19749a48739033659942fc419ba6921c7c9be819a86bb180c14e8b27287e59ac32e93490e7219fc343871f0cee0c7c2fb850102e224e44319681136646844f49331134a0d742b1846713815b5eb35865d053a45441a68b26ac2f08e4b0b56658e3e18043028e17033558d6b1a8b90ac2f517c12b8b90a8bf180c61a543f8cfe19dc1a686fea6934d2461353ff81fa4dd29a4c7391c3a17947125239977210245c84dfd853a1804301926b127259aa68fc23917210bc63f882d2847308e46b082390cfe19dc37f82390cba18f43008c2f05e20814576869f132a266433b876907ca2d9468f96b31db659926eac0fb28d202b26c0cdd50362067c6784ce39b0a32942648d8085e3338c1f28c3b0c0230bc34d8995133248e41788dfd047219fc33b83c12d662d9437f8d1f866e0d441a68aed164e08ec97e82a11a3d338e4ca8c3b13321804617923905e208e490e83c12d662d94b6b835119c548e66b082389baf30ecb0b8bb899574f1c22e4c699956375c2648ddc9353344466181d31a5d1076148826c85e32654b6d923913520bc4a1f8dfd0d1219dc5b28401080a55dc1798aab083a5044a068c691bfe044c9ff4c69949a080c613819d034605ec0e78d0b183a32ec2e19474883b1c84301860707564d241e9841d04da0a446b88d2d039a3542178c601185e0bc461d49a9adb60c6c4d4941128762d924d4c31b24725b6c6fe82390e4210141708c690752100420f941113522d926eacdd519e926a6a068a4d155626a438f8601040630bc61d8c270d361c9c41488bb109e1834226819aa47308e430186072dae0c6c07e81652dba0a3413683492472100c98a81e5043148e611c96d72dba180c303828d04da0d2418d945f02ca03f4a1f8dfd0d124ecc4ca8c3b24725acc6f856ddadae0c6c0b28721075207b4a7f4dc585020a146ba4d019afa37141bd8d00adb708e433f8677268a41b437d56d7847259ae33f86770dfd59967b1831a86870a14076834285e31a2433b82f116ca338e6718aeca78738342f08e06a5bf180c302856108f1459e6b9860b1b35440e0b2821899c70fd46714e178b9a11726fec2390c7a35826f0c2031499358633f86770df10c6e39086030c0e0eac18d9348995f35846a94c698d1219dc1798349069e223a307c031050248aa2fdc6bd0d8231a216ac16109160b548b3435d9c0e37f42648cae84735b5c9748c392cca0d743008c2f16ca1a4cb6b860324d61ce4b69847f0932183c11c8e17040a30ec5b28bb907d60d8c3a48601185e1cac90e8993132e180c61a86870e3e1a2433b8a4d08020bdc6f08dd922064f0c2fd966b116630742db8828a20737746f087490bae17e46ad85ab01de057c3b187a1117215443f24e17acca5b4c1e089952dae55dc10c86010c06385c935460facca1804301926b09325b4c61c835d040a1ce41e08c3b0e9230bc5b2921d2d9e5b5c3078d871b0621dc2fd82191c2d0e0e1b183eb070517ee3008c2f0e56180c61a89950e3e17ec881957718222ee4399855106c61f6a1aecb65243a5b3c3008c2f15da08ec6c6829d2da60d7496f8d84adaf599461c8601185e309cb6796d70f0e487461d8b651b1a0814b6cc23b15d95b5e61387392da64dd4103566598725b0cb3256d58f0e30eab69c6010c065b4603c80770cc15a0630186052d015b0e30186012d861cf2b67c6010c0630bc31f8c34ad9b2c9c19c8aec848f180430382dd0526091aa0ed41d1c614f0e9e19132ad9717b410e481d86c61cac151823b21d620741c14e039b12182c70156c98e3e5b1e24d8546ad8b081420056c38e7e127c8e85225850a4892a22c113288949c63008603052249c2ae2c49f0cc149c69388660a1870a84ae25031a06217ac2f490c2a06340c42f2902cad831294a6d56bf857a061ca7a56b581fa549a3f9d6b52aee5ada3f4c7e90fe55af658d833915c15aee6118781184955b6202918087bb55b41ee4267804e099c23b54bd8cea52f2b5cc781130923661fa83f911b15ade29092fead6b00dc01d9450a85f15e439d446d8af214840b6816728a2159ca17846d22c94bb69769008910b48fc4429398ad67197432f8080a9c306540c88523003e5382b58cad5013e28cab57c6d5009a011c25484feaa3b547443656ad8db21f8a976d0370c4e40aa886c6dd04d25a6497645318a5e443429846358c9a18d2aa4d197115954663419650aa0b062ca8c87232a091f2e20d87caa9d302bc05a86ad28c14b4608592d0a92f47aca748314902b0a1440a52a186c6525a949c3ed254125064a09188a24755248914313894a4a4a186c3130cd60c326d3c60704e6369a187c6c9061d233639788cca587102c96156ab894e58b490884f49d2706c474952cb81a649d496556a9839e3c1297dc51f119a4bec1e788c52d4f19ac3ba551f8a3e547ab52c6a922f15a8e1b1872923e55a863978774aceb18f49cc51898e664622ab9c7552ae616a2ae6c72d0ee956ae39a95cca58f4e748789614a54705f495150e18bfa56aa675c2a7258e33ac87050fb8e221c14385871321f51366153967489a3136433284d0ad3f) (ReplayFast.packedGroup 6 0x38b429e84dd1956389405a8e3302b6081417382e10baa362c6de85d704fe1bbca034b359a9a383c70e848301ca1c8438f95730d0e19fc05b84ff166a15042a185631c4a38b42ec8c5b0f62214c28984bd187d316e072933f28ba072ca718d28987f38b470e8e250bb217bc61f4c57834e06bc68685431c592cd63018b2f89da459469e45a1816e381433f86870c0631746b6850122ca34f469d8ac10e3e180c702867f0d0e02dc28091650ad634042d09495040a315c1b281731c5a2b0438f856b292a081407c8d0d1c1e07046f694892a8e36f405b867f0d12180c6fb833106062cd42db8b2e98af19fc34380b70a021c7c2d08c5718b616dc7164d3b9c0a1a1c30086770c0a34ecb648d4189ce117269dc0b71c0a19fc34386030a02459469d8d3d9c3a13bc7074d3b9c0a14f430191650e3e158c68f836517e9347e0b293089a031804302808b09ba4abca414ac18092044c5604cd7805e1804303879f04ea09fc1248d5299571c7c3008605093a32aa62ed63f1ad930fe61f85b518b933562d585ee928b15544a24caf8e3e01240268566993716c45254a59a686326c52c4ca78bc206e45294c9b8b6216d46284a59a68629c42d68a5899331e145244a69a65a5aea528ca690b722942625c5bb0b7a312a560c6070c0a00d4b474a6b851a0c7444749eb810a03a405049e98fa248dca0a49cd85e60ff2316c31f28b50e5e0b8954684a705c4a7f423985c20d52113cc1504762b820cdd2710e79050e0e98cc2820f18b4043c1cd039e32fa007c239044e003c203810702862c9c0438d1f0cfe1a24390832d1556102c5dc89cd07b5050e083800f080e08e4593819b028507d6023804b0669066e33f86890c0644949a2832c8287021c1298d1f001e08e434486010cee180c303819b071607d46bc8d93228e050a0fac1f5010e10020cdc08704a607d40cd84011b8107d60838b27132a154a083cd1f001e101c3448721081210545558bb9133226541ae83e2810f181c1028601001e092c68f819b0472050c39e863d1aee36341c581f51ae5003e11c8b91001e2c9c0838397010e273666a819b2d85207e3018607051a09ba2a9c553009619fc3448423241a154a083c10716c9154e39085528c8303d4a51462d9a260764662422783ea089a083c397010e18b4083881f0c8205dc38f8721155629340bd95731839207e0838177072e021c344872107c61002083c6890cfe18b488e8397010e066c11c8603020e190419683311a8244944f48d008c83108c20041078d1219fc316911d072e021c0cd82390c02180c303881f2822041c197826f03ea01dc03d8275227a34ec6618d391aa20edc01f840504325b3c61a8c2f057e34bc32089931399041e4f48d41064e041a4f4c0370c0e1814048810d0051207e3168397010e08e433f86890c0627a4892906d065a10041e9881f1aa127a61cb8087033634046ff89df87a610024e1c6950d3632524e0ca6b158227f24dac1810b5e4ae240fc63d044d1fee1b382a323e518b60078b26887f05cc6e143978c0e0814300824b072e050c6be43978c0e0814300824b010e003c33b839707a62c9c0a18a4d084634cc555817b22f230721cbc087040a0ff20fac6030c0e058e148826e810f003ca2f8397010e374a0a1cb652db230ba043cb650336370411c86030c0e0ed41db81631b2609bc1398327103e449403d829119ae36c4a1d8df10286345c043913d1a79021e04381d92d9e1fea0a1c10b0285058e0cd8dc1076e08e43008607071e345c0fa814300f6058c124942c83eb066c6e086010c0e042ca16906d049237c403f86271bb24b7c3a041438286072c0f881ed03ea34f46ad8cd701c2512c4d887cf041204aca15439784a608145b28aed07e62932129cb6518760fdc526422783361cf2083cd351a220e3c69d400f8472180c30382fb04e6003c21982531b2d003e11c82fb0d121c8411383e30872041c1f086030c0e09cc0cd8601185e26644ca96351a6a29341cb8d5501fa07bc6668087001e54bc1aa96b30e790e5e123819d0346067c67c8da5194e150c07d82e122ce54bc1aa96b31b55089e301860704720bec1398999132a58d41ae84391b2d041e17d82390c06094c4da400f8c0630d439a86c91326265c3008c2f0c0e08e417d82731a6a365c21c81cb1932066c6c88205138630ec5b288bb117222fc3938361044e0edc8fc880d072e4b3431681070aae10fc00749b58c0608e430382fb04e6365c21c89c107a608e43018c350c0e0bec1398d8f033619fc33b873d0c7a32b4441879313861bfc4da49c38c0230bc343871f040a30ec5268b650d3620a42d585b70b4e30724e0c6890e42181c30283e1030e060c4cc8995005126d6b668c38927324e46b149b389da45924d2c2990d0e1c7c33b84e70a8e03ec8a84947928e124c2488e14928f4cf471449399aaa189c6b848d78c06181c9f648cf8aaa1e822a9c35d29e1066e0cd8d610aa51e2661c96d5184d154e2a98299033608e47ae4553833618043018c2f186a30e431f89ce872332bc6b8435d8306061c8cb4253ac6a2c9a0cdc239053a066c9fe83c283374d242eb87390c0608e4303829d04de18f4372819b047219fc343871f0c02180c0248047009a235c4a389df13d613fc2b389b51386119c64d8e071b3a33747048d1d091e094c0728553241e)) (q (ReplayFast.packedGroup 6 0x1a1c33b84e71c3a01ac7118cb3099617e4653406b824a38740778e050c02181433b80a70d0e139c22e849508fe01f4424823f02be04a42b788611af61f4c035814d127206e40d1913d194124e665a8e0d005a067c0228d4923c644e41448dce829b03bc109406b824a03bc70286010c0a19dc34384e708ba1274035803b0622084a094c12502be387470286010c0a19dc053868709ce117424a849d08fe01fc0358849047e00ec301854f02520c447188e13029a29dca718a570396119c663412982520a0c3a086030c0e48743ee8d8304de15541d18d1488af329490e8ca88253115c30086070252092449c4457a82225e2094c15f01de08fc90c40a7824a381401d80a701ba03bc07688db1b6e011c04491970252011ca3a8457134a1d02094ccab053604a48d04627839e189a42dc85b1a920674685485b834606d467847d59c3206d468340a78e76381465580a702da4142053c6010c0a381424e845d097a049411f86031c4a057c0539165026613b42a78e1d0acf123c28992130add029e0928e2502be18043028e05093a117425e8cab047e029c7038e0d091e15d4034827505220a5c9398d9d1b06350c0218031034648aa053ce250c021814702849d08ba12f46558125047e080438f80a70faa15d46a28ac124e6159c69085550bf226da3eac485008a057c0348275052e0a6c9398d391a6600c449e87a10396153c2aa94e31a21029e7128485008a04940af86010c0a381424e845d097a32ac11f80a7034638648368d89006215d413a91e30f421f542a78c3d0422072ca7145758c02180c42d8660814f05dc2428045024a057c30086051c0a127422e84bd0076180c3038575127e198437289450092042c05391a0927f09d414b8c3f1b0915d609286010c0a381424e845d097a15d442dc6e5127d15d6242804502be1804301866104ea0a5c2ba885b10c235ec4d891e32702030c0188cc8987f00c491540c3839e030a4a2c93f1a8a381c4a28d20966b01140218d9c94ef38842658cb8927300c40168ca4911f09d444787dc91b703bca1c47b599763414683862789de331a2d0c02f006233da196c67f0d0e13eca11414d9c52511c70941258b4238141968cc5008e00ec34386010cee180c30386051aca236c092849d0c4e11748a485790b0e1ce42a0853d0266356467a84e71ac645140ac80f3011201149c780810052474413a81011aae03c43db412591b63594023803b0cfe1a1c33b86070c0a35c439d86f90dd6150424d853d19ea21246b484e70bbe03cc0448029020204946ab96450e79049625e8d651ae2124430180f10a3621343da812526b605340ac8d130102356496f828f127229da46dcd65008e00ec343867711b635c439d84910dd6150429e8cf5109235a427381a9038212f42ef8d2f1ab65114a448d131aae053c078804119ae488246dcd65008e1a1c30086770c06181424e845d2292189c2a0853d0af2161c39c8cf51ad2139c0998d59005e06a40e080f32616358c8a281591a5e356c9c782bf008a48b4a4492711aa650346ab8d5501e20892313c6010c0a127422e84bd22923594023867f0cee180c6b382070e7e123c93586e50dfe03dc4d2938f09ba0534651857501d64852196ce0500760cb43138b35093a236a59ac32d0e75189e7028627065a381439d8b2f8c02181424e8e168c4f0cb42f78c3f0c02181439d849d08ba189c1114a638dd6273a313c6870cee4f6a196ca630d0e19fc30185790c4e0cb2531c67f0d0e180c53185790c4f04cc27d432d8cee19fc37c853d0a82212434384e701f205cc24d860322ca00ec2c0873d227e0cb466f8cdd19da339466686eb0bbe189c646432d82e603e424d803b227e19fc34496450659298e33b853d0a82212434384e7093619fc34486010c06160439c8a6323a219849388297165e0cb69a5942303de0cb2597ccdf197633946698cd11992177c1bd94ae94c719dc29e854110921a1c27380f902e600ecb59804719d1236e39f81711bfa019411145a18b42180c5978e048bb350ec46d45a18b42381459a85d918be358a530c67f0d0e14022ecc0b71c0a19fc3438603188a1a1c33f80b709fe38142ec849d007623945308dfd20a2381424e86010c061984472867f0cee468407e86fe94c302dc33f868905360a446da8d9d065e0c0450745d9816e19fc3438c5b09fe384c33f86010cee180c53185d914c131760a7961c98af0e8c46b4b358b42117c05b8b34987b388c2aa8d26966b1a1c33f84ff1479212638f86010c0a5b1c22e45d98c7e1be453245a781f2528a2d0c0b71c0a19fc343871f0b422cd46978c571aca039462e8d690b4e06a467a85411ace17642478c3d097a317c27f8d6309de144c42489b1018605ec5fb4c5f816e316a61ecd65016e19fc34386010c0a117403c8495016a13fc6b182051879317629e854319561cea62bcd2f194636040d685431ad12cd62d08e05166a315c2a18d4d1a1a069465b4c5b8cfe1a1c3018c4498af315c24e8da28f7715543dd4c3d89de30f262bc6870c0219dc3028d40987f1804302807d00f601d40b98c3f08b92cd605b8e050cfe1a1c3018b35188b14048b24b358b422cd261fc71f08ae151c0b5946d025530f661f8c450b6e30f261fc5b50b7e317a59ace050e421c7cab980f91a9a383c70e8c571bda2cd4686802f0352) (ReplayFast.packedGroup 6 0x14f401d81b5062236ec706828708ce32f2035c0610e72017433b8e0500c214f42a088490d0e139c092805902ae00bc24d86010c06050cb6986610af2066c13a829702662cd4061812900d606d4a498dcf1b12369470682bf06f6120c1124129824a01640ab821300061f4424192370251030e02c8e0500c214f42a081250faa372c6c289e90185050e02d966a8253016470280610a7a04947068d831b8e06d4a0a40c380ba049402c81571c0a018429e85410faa084a02ec05b024a03bc0768db680b33814030860300b215e40994059824a381403085410cee14f442486871a0a139c02c806b158233bc0a8808b097a016c67d80ed1a0e120c68585e10186146c42987d910a2200c10881cb03a632ec07980d326160bec15f833e80b33814030853d0a82212425e812500b633ec0768d051a0e120c68585e10186146c42987d910a2200c33b868709ce0164109805d02a20d0467782fb158233c40e7832d1975030e02d8e0500c215043788cfa80b73814030853d0a822124343867700b6139a043c5e30249020e07385030f5215ba02dc05b1c0a018429e823f0249016e092805b00bf03bc70e405b80b65224702808300c214f42a08849097a04940438d0719e204a465d81cf01861ec44d888530f9e082c02f851318be13bc68240c3824a073c70280610a82180c061933f13663412094c6070c024cec70280610a82021c67b8d0700b652242d080830a7a212425e849b024a00ec38f8721008e02245359645232e33e467e811d008609dc0ae92df1a0a120ca9c408780b6522407d8e050106018424d8541024a00ec33f86870e3e1c8404380470112465c080811d22b64b7c0e584fb01a9021e02d948901f6181c300933b1c0a020c030849b024a00ec094886f010e050c18d8d110c0e180499d8e0500c2150407d803b093621bc02d94891bfe351433f86870c0605a496f808109fe0a6c1468d351a8635442778b6c863704140e7915a828704940ab8e0500c2126c6698cc319be332465f828125be3374022848308fd021e092812d010d04a60928157009201341c58129010f040c8ad8087028504a670280610a7a150442484bd024a347465f8d110906189a02dc0fb0c0e180499d8e050106018424d8125007619fc343812900b6591443788db0092013427f831b07160e8c68e8cbf1a2a345c277837d124d0e8e092815728ee4d6a1c5c12511b63814030853d1c32337c69081d3289d0c6e343867f009a13fc025803d0092049446d81571c0a018429e860327860c6c6c28ddd19be34841be81d3269a24c4233892686373814030853d024a17842418d891a4e369413b8c5c80b7049470280610a7a016c11fce1d0bc238b2093c48723c5016e70280610252020c09281570c0e180499d85412876049c91b87d10f72206407d823f00b603bc46d8dcb011229ac02c83b91b42072c1c580d3063e37ca11fce0500c204a4041812502ae181c300933b0a8250eca3b81268253381403085410c0e180499d85a101f6020c29e849b024a00ec6858d070bc203bc094804902d24b7c43780811a0a33f413a8045090605749154129824a381403085411a0e03bc29e8d0b0bc2181c300933b19ee020c6778129063650ec67e881f050233e41c791e0825304940a88e0500c21504683853d1a16178407d8083109212f424d803b2c8a21bc65d804d03a6341424187b481073814030853d0a8204944e8806b2912020c68581bb19fd020e70280610a7a04940da81b31bcd01ae70280610a7a150442d812480c3049470286010c0a01ac030849d08ba150c25e84dd047e0a6c04181290aea34240d88cb2847f3814030849d0c02180c39f966b24d504a665881b11a0d020e702806b00c22cbc0928201040e290a030c74100c2020c90e8128810708fc03087411c0a01ac4a381250c0218141d182830106137422e84950c5a235c1cf8c57243a33dc6c28d7d1a2a360c2f3810303aa1eea316c6010c0e508499d87dc810701843a0862d047e01841d182830e8209d4143879b00b6315c041479ba43a35d2041c6030c0e09b417d88d707120e7c0928a6b243a33dc6528d7d1a2a33240ea808321fe50da316d21d0fb90e8e11f80610e8201ac09294251a1e48741d1445781ee18b21d1c05b024a38143ee888f1b1a235c1cf82fb04fe0e241d18dfb1b7e34b40ea8a6b286e33b43e089bf0f5e35440418d01197108fe702854300d504a671482831b0d0186702806b0a8601846848125286a1d0411f85671c0a01ac70a80ef128e11fc6a381291a0232ca094c061024a38144a394351a1238540778741047e159c23f8d47005e1e6c91b8e291c124d943e98129007606c49bf937b0416349408081cb00925114a478ce103ae37d211fc129024a381403580611c2a03bc3a083b3128e1804301860522ca1254276845d0a86173425e84dd286a34242898cb308ae06c442688e90f3d01860928201040e38140358125047e01ac70280610a863432030c9470e8201842b3812502be00bc90c456f833e336a22bc031005a115a2b3cb3518ae25e223fc19d029908fe06e88db28520224a4140619c0a01ac09286010c0618148b28495026613b422e854f0a8612f426e85cd025250a40af856f0ace21946588d07005a06c44748060829b04143db4129a8060492053c29d234101ae05381250402))) (q (q (ReplayFast.packedGroup 6 0xdca28806f00da0b1449189851a462404111823b12da00d401c896112a6259c46f851f013e595c2f58e6485d3193439d42c5ac1225d215cc03900761a9c311423f8a4600dc01d823e850f17f48c34277847639f2133c2c7208109769218994847f17242a5423d8b9e1d0a112c6a124b5084e0ec8f8e84131c8c2a440cd9f9e3b7c7c340b1a7ee164a052cf372aca3f4a050ce491e5e067c791409382ba3d4a03fc6e30852087c13496712395015e2fe87990fce43aa02ac03700761704291854a80a71ac4abe4051a5fa0f9c68c404f8096012439183b0807b012c023868d0d060cd2002c04d25890006021803f26f23e64766803d0002001472b805100a61aac358914d009e3e4c7e2805501263e7a02ac0f716e9014e01e937900a61a9c0668fbf00863e64028803d00a61a9c8a68f93000a395c264890713420b143058f9f0dee3f12029cfbf00a63f14109805480a7014c02880051cae000401e803f1d9a010c7cc82910c2a185c7db8f930992241c1628f9f01ee0d5a02ac051000a395c48589a3013e23b2029c051000a395c0218f9926f245340278f931f8a084c4ee89a30c16014cb008fb680a3001472b803d00863e649bc86b90d5a1acc0278fc500a2014c10989a280a300f435986b926f258047db8fbf26f2010c7cc803d0d5a1acc0278fc50d72001472b82130992268a002c03d00863e649bc80050d720bac35686b31f26013c7e28213044a2772027c291093218c43304005807e4c2c7664001807e3b340008e5701e60012000c001057e00fc76680431f320c747cf82c504523e4a002c001057e00fc766808901590006027803d007e3b340008e5701e60224176805701610006027803f1d9a010c7cc831d1f3e0bec01e80050002014402a833b276a1ffc3fe87df246a029403f8f1d036206947c78f8101ea079c8998fa526463e4c174822880ff3efc26584c91f86150c7db4053892a3efc2648fb6809f010c7cc804f04ba09a401f8ecd064e0c747cf82fb000201547d595b100fe014c7c780a11cae4ed40de81ab1e3a3e04086809103ce0642050c0431f3200fc766831d1f3e01fca3a805780863e6401f8ecd063a3e7c01e86b90d563efc378890a80a7010c7cc803f1d9a0c747cf807f00ae014a03fc03d007e3b340218f99057e0b0c1638f931cae4534358931c80a700fc76680431f320c747cf82fb0002014402980551a5634a419d88030fae4ed4104935d1cad015e01e803f1d9a06dc0dd8e571f86137ca3a404f807e3b340218f99063a00f433e807f224a08f402782ef01e602246f1404f847a00f41768e570d6e1acc35c82bf0142010c7cc807f224a3e4c01f8ecd063a3e7c17d804f00020144029805700aa24d44c39685276a25dc4bf898f12aa1cd4b48882f233508f60218f9900fe44947c9803f1d9a0c747cf8903058a4c2c72b40a180863e6403f91251f2600fc766831d1f3e0bec01e867b000a000402880551a5634a437294d50d561aa498e8e57058a0cf448687ff0ffa1f7c91a823d01420fdc2028faa80ff010c7cc803f1d9a0c747cf803d0cf64de46958d290c623f1403f94d50d561a9c8a6931d1f26395c1628909044b182c066cfb701931254b00407fa6f2010c7cc86311f8a00fc766831d1f3e1bb44c3403d807e3b340218f9926f234ac694803d00f203dc03f8325064e0ca406480cd1f661a3ca2a91b51f8a1bf49b1877904262e344f8841911f101fe01f8ecd007a03cc72b80f71f3e01dc0218f9926f201fc1358271051608bc31986311f260bcc7e286fd01270b14109890a80ff00fc766803d1f7e03dc03b807900863e649bc8d2b1a52024c191826704da18cc03f4093807e3b3401e80f71f7e01dc0218f9926f21a14117826d00ff18c413b403d807e3b340218f9926f200f46958d29044a024c27c84f70646435c117807f050e18c42398fc5047e09ac10982b90622246c46a89bb255a020439788b7129a107c9f4818302e207e2188c0431f324de4695803f1d9a089404982870c62333a15cd379007e3b3469580431f3208940498d2909f2435c191822f047e09ac2b88996847f4de40218f99050e18c47e28d2b007e3b34112809309f23efc1468f9f0dfa08fa143d37900863e641128d2b007e3b340498d29064608bc27c8fbf04da0a3414882779f3e1bf47e2823f8dde261a03fc07f08d209b2049c0d70042007c0498095229e555c23b4225807e3b340218f9926f234ac6948325063a0c9c19482b906463e7c7d9868f01aa51547e286ed0df64de422284a1007a23544d68225047e11f4a6982650ef2250c01489f1081a253412cc18306e253c211fc03f00860114235842f13c627c436395b2844b23542229455007a46d423a825f04ca4d8c3bc80810a5611c44a189f102e610340fc81831299084e3758fbe84170c0419d4143964e04de2098b0a82530e8489d8777086904968b5928d08f504763a8921e818714dc392408786da0472035d0b709de42ca02ec003089a0172030c003089a1c7c2a4405d8e3e152a02dc73106ce4bea02cc259026d000e0018e0500c214f47164003810e01ac02e805900b63814030853d0a82049430185790266030c3ea8db71c42381c14384870005030e3018e0500c215e409986770b0219fc02d806b0dfa298c6398c8d13b229bc092805902ae00bc02d8e0500c2) (ReplayFast.packedGroup 6 0x1d1e39794c28e871d34b3746fb8e562d1a167c509059d1bde3ab929e826f106c09b4051854601421f3c3e710391bbe2d88c4a8ce71a0cb4c46518c06369a327c6cd104d18e6365968a8c6b12a42ee46338d8e2162091c4092b5504160828122802b125c00a462d81f24dd2313c4272a09187e2e88f488c3b1704b2040018082000230bc16d02de1d1230ac699276118363a48d98841b1d34106450f8d82143a2f3c7492ab9168620d95da8b3f1d34aac444f8066113a2bac697294915be008849f053648ba1abc35707f20fdc56744e987e24aaa054c01108b6149c8dc84af015213a21d4c3b10752045ca73456b8e5a30c43018731171a158639796b71819144e04f96570bd60712281c0112b2247b226cc17909b1030e8aa80c289f31c9c30644f7839e3b2a273c5210af2151a26ec99912e21e0c3c289912b462622105c27924c2082a262c04d009214a42b544c3809a01240e984c19f7613bc7df4495808e0124241c1d703aa3b3223fc04d008e40bc77284ef205511ce05f919e88e3178c2ef902e88d7476c9ea84ad299e4a0c90184972286138c2f886b9292911169249211247d10f6af2923b0d5612a436a86050c06000ca43844d09fe56249ef943106924c2a1dcc0112bca48ec14d86d509523bbc27d94a901ee44c438f857d1ec615921d5d5e524760a6c35586d50952562c27080fb089a000c8d791cf06a50e8e36b91250c9a08dc913914c8247069c091438b8d5623021c1c6510b3d0b1e16381ab13d5096e52c85a514cd035607b927501aa12a418c404380861e4412d411182b206c44f4811086af4ccc50d433f887a1204228433d85420ce444c87e92a610c8e290885e863b004439d873f053a4a52187c5232c4e58fc2a342ff875e4bd41d542f181a21b8c211927885d7528431c42cf89461b0427842b986060c04830425d9dea3bc417f8f02847f1a641508339059d05361f382a306c608ec395869f117622e4459884f0fda201c88590e9059e59dc1698383070e0f342468285034a05640a6423d84d253348864073804200940cc40718d720acc05482f280df059cb23406d8742591a031c5110a122f02029c6b705de0bd4115824880770044040886f05361cf201cc6a70cae187201ac445290d00ae00880490e8d00562b093ef004a11e2009c6ab0da2193c37c40118026263400889530056240412e891112460fd401580350c7a0ae412e806d00e208f41ad833d0026005401c823f067225d431f823b12fa40ec36c953d0efe0ffc210826a806b0044491823d002626344a9802b12020fd4029806e805709740368071047a0d6c0098063080254da00bc72907d65752008c02b12b60c7401a890100da08f412e8071006a0d5c039802b067a004406b801700760a84946847700d60bc4175908485e31a942518923047a004c28484c713da27843a4872907ea469c3b142eb847a0ce44c24035867a1ddc33a8034847f08f44c2402b805645ac4ca423da3ae0cf2009c923064601b400991e70ed21ad412e80710d6e0d5cb048039122225d44c2890112a608ec19c82f080ab06c40ce8e5a806b09740368035007201c434286d300a908863b386b707f900de153830e80270f9419e960900e2004c98780370db24c1c7ae82eb0c7a01be12e891112ea248c48090c3130900de009833d2c1201c4039803708423d748eb8660806f1dec19e4013867a09740368035007201c419f8013085a56341c54013867e0f941d183fd040a1adc3b385ab11ea08fc00880130322248c4a4806f00da08f4110875112ce25b446f820306c6101c01b803903023f1c1e48f1f06f620947e5879528e614742c943a380e20974036833d006a00e43be838b8efe0d6c33a868513990d0639592ea867f01c403783c30e7e3d7400a801306e658243a88073067e198435487670a660ff41028724867f4a3419ec02b13290cee12b918880d701ac784432d8e9a434a02bc69f00ad0c9e0778210805700ac4c683272402254a193d609064e25d419689010d3e097448882a10bfa261435486cd0e9600dc01d87670b5608fca28896712c212948c2889e865b582419389752402254c34e85fd130a097448886cd0e96479c98783e51292237c15390d3047e259a194c411054e44a2193c02b131a1e14191c23d12d90bc6288903e857300e401d861e80c709740368035007201c435c82b100ab0d6c179402bad721e0c031825d006e00ec19182b900560bc448788fb12320fd4a288055064d00ae3ac86ad00550bc63c1806f00da00dc01d807100e60bc447e892d28a2015449488d90e0624aa178c9010d9a1e0c3a5806f00da00dc01d807100e60a841fa82f11396514402a89b90e06271a178c3f50d4217f411d832d21d20bc496788bb0fda0ca444942f1898213341788672865b0fd4350887710fe20c43cc87f111720b4c26292ce8653130c16943238e4e1ca41914327922a1c0c48b43258da218d2031d6b912a6221c2e6806286470ae4497431d84ba244218dc361050d0bae3268f5c858b10341f787fa84bb097401d82c5131a1e043c182eb063616044e5893713a90c6e175825d058a263439d89750cae5ae2175c2c5131a00ec01b94510e4e0bac3a180550b9a259c46f896112a6248c188c3f70e050bae12e82c5110e2632162c25d047a0b143c2896c858b08f411f92010076)) (q (ReplayFast.packedGroup 6 0x1dc443d824f0c9a158426a8811171e0d9c49983928f4b16b481c43cf8ac21354465883b104a2e8439887750cd60f3c53c456189aa232c41d8561106e30ca2b0c8cb0f86578c38586cb094e1fdc3a582a70ac2225434887a48f871f0c26a88cb1076319c32688d32bbe1dd439788ec8f87135446587c310fa1b343ba872f181d21f626a88371013135446c47c389aa232c41d90cf1865158626a88cb1076209436687750e1e45b40be8a78879f0d9c0be83ce89ab0b4cad143df82fa2022169c8db07be1d9416988c105a6236c1ef83e50b56232c41d85d317da291c2b0930f15ce2d7c465883b0fde209426a87750cd61aec913968d18511586465883b176621f440444d58e1e1cbc6058579285e409c87e863d07662d7c61486fb25422b9c9878bb285a7236c3c2882514920b4c574930f176a4a845b042d391b6232c3c28a490ba62fbc41d8c3107be0f943f786a50ac2027c3ba8b610cd60b4c11a823b1856192c8c843df91b6232c8f387850b5620943b4867d0d221adc35a8bef15d2292404f85610eea1b345918911176a0f7cb4a87c3106613542f581c507e62d821efc17702f60f7c2118aa6922305f49494561919620ec3c28c310c0620943988b8d0ac22ed49ce8b6091d3194c6d14809919620941e487151011236e46d88e90f064cb447fc64d11db50bc60748e991b616ac465872f0a3e1dd4334889f10d6215499688dd864a193422f873b0ada156246dc78311b3232c41d8c3290ff0f940be9603143121f65d9817d148d21de1fd95e524760a6c1a980f71ddd20ee36295cc906f234c592480981620f2c38796a68f8b583c8bb46138ea21b44354868e8c2349240be94c48b9712a49ef80f7026613fa269c74d2c3513463f4844a870305dcafe4031804625ec4b584d112be134c2e5861113160e044c185d323ce1d444a88579006243f440489731242213c34e8612870318444c587510b9613444af896b0f8a174c4a888e9106e201c018c3e50066000c018802f0a42409c39283b306be0e0449047c5a2361da44b986b512462542308c96b122e18444b545cb92d6172c48d4611a3ae23b22e5d5a31306493c4a889230b95134e4bd88770b56134c2e5d27d12e5134e2d595a3130600b401880330d26184443e887f10761fc43b3876b0d6e1ad41f288ff12a20b4c288867109a513464b585cb12e613443e289510b56493c43bc98b0b7a23723e2c5ab0b7216b44c589652b46148c4c1863f110a43d44ac44d192e624644a8869d1246260c46c898b2b46479c2688613124113461f2895110ee21f48e287c510764924268896491b31a7446c887d0f0620ec4c988db1221248e30893ad11d124664918919249e262a491c5d31237262c48cc7830f0e264c8eb898291fb19942c845cb92d623f44c586af0b96264c3b3965f0b56260c48c920112a124664748833107e48fc488d16b12b1172e2e595a30f0a260a474c02d006623a22e5c6af0b92174c4b28951088a25643c289830cae470a268c5ab005a00cc01785cb12a223740e485eb09a123f64b5891111f9245e3c3898292231e1cb2f898291fb25ac476c7831325008e47e8023122120c62bd90fc804723742db802312a21a8447688391176245a011c8dd106225cc48c85b7004523b635088ec923323741fb8920906316dc34d88d9106222e448bc8291241245610085f891b300c4019869b11b1008e2e68022815309040548544922325944bd85810b824a248889165277a23f44af895908ce237429191db12a2243e2df90c0921b022c0c8430f8b820c3a358c29507850c3e2c0830f2225008e01986b108b6008c84d490b884e1df247ec97b131623f4a0788fe91fb4a04016803326c2260c4a886990b9e49f44b9861110fa20ec47e895922222374989896492130d4438049078d5a40f445b91c28c231a4c30849038c7a477a480c7452a4e1c0247ec02d0066128c34b850909a523ee10a8217010123e63628467129d23d639487028f73105c3dc48ed805a00cc25285b309ad184601880330c7e1842474c51109a1184e01880330e56184a173c7150799008e0168033005e116c8798ea51ece0b9c9f2801f004658dc89548df8fda0b3246dc02d006654b246cc7270c25235e0b692528f1f0e3c3c7406d82ce07b403648438e66119c36384a70a3e210c278455394b21bbc64040118022154a1aec01106b923560088dfc916f0044b5948b58022552244cc01129c114c60088530911f0044b17488780224b72437c0112a95217e00895b890b70044ab84859802255da429c01127a5214600893d0897f004425f438580220e12426c011253121260089296905f004445a452b802214aa413c01120ad207e00891d888930044224481d80223b6a40cc0111981200e008922e8fff00448ff47fd802243623fdc011236112be00884ae8fd300448dc47df80223baa3eec011226100a600880288103004404047d78eae1d540ca47d58d9a1d1a3e9d133043a08642c5873e8fa3019c10c47b984ae1ee23e7c279050a41623e0c6d32af11eee393916e8e3b004438e837106de0ac496e47b9a3124664b0a429184e24acc14887448e371c7c38d94f68f6b08547a047b187ee4a4230ac17d2cd90e8e361861485170e8c14542c58d460b1200bc363002d1ebe1f596a28f3f1cbc97d479b881e33aa3c8c72329f1) (q (ReplayFast.packedGroup 6 0x1c39f853f200603e44f88031045b3d2c74781a51fc1082e4f681018c320bca018c6f117de2ffc2838c22800f1d44003856d02e6049419986010d5e49f429f85ed043a088c4fc915f085e45ac3bb807700ca03e407a96610d0a1a0c36c809b0b9215e429e85330c4627b4392844b045a563c499826f00520afc0808115210a03d407c80dd0f9e0cfc0208451212a054c018820b1c7a3ae40d28ed4841703e406e87b7105a06947428ea304163aa2416cf691eca082c7a147b79fda3f641058fee88a327444ea84511df20c0482c4451871e41aa19fcfb91f423c6c7da8e551efa01142408159034a1eda199c00702e658442f691d7251a0874111958f00ee5b447ae41298a662832092c49722d61ddc36c9356800f001c39d81290c961cec02684990e7e23543a8916b0ef60494036902082531cec24c873f23ae4a34935400793d627fc4f1873f0e76284c14e81710786001c3d591630252226c3bd4129876210b42e7821c800f283c1fd873f02e21cec14e83c311560e2490e875111ae284c3b28a110c12192c30c824104da27b42eb96132b1e06543bd91330252037407a83331ede43140ad848b24662174430882d08a20cfc003906520fe09e4a264333a16a01ac7f68fb51e0e0ccc7b24a0f8e7e05c439d829d141e1dea509c76724fa1adc9d549eb81f21cfc0b8873b13d644ca4ffc9ff14231cfc07e9133085e475c9b949ff8f8a0bce39f81710e7627e43bb86750d0a1da417989ff2809283e1e1842107f92836392844b10de3d72199c15b066527fe98283fc93f34dbc10e49f192a6255451d49eda20208740b889ebab1e50124f4ca3f249229024f1d60f0ed1278651d85ad1481114e22980288f7f095c23387be93bb29244ecca430f0e292a4eaca25145628bc5138a29145a143442149d1942628545068a0f1422111450b49cd8a3e4994b1649cb8af617da4e3c0110ded26fe5db8881171d26ee2579192901f106c50547bf817e1b3c8f59497101e19c43df457382aa15542b9422b845609124dcc15b02be058479649b3a7164f024d8c6dd2a19084e0e78212935b3b447e481d31ef126960be879e934705f41e691fd1141201628f82d310da20e43f68804934352ac8724805813e1a6488b93130de211349cf82cc8fb71f6c4024373803e0dca137c23104dd26560968ddf039a074c76b498f9faa17ac7f9498d82fa2a524c5c9c11531261e0d1819d1ee9202603e812b10110cf612b833c930b0a9c308497f8e621cb43978b9892fb1444b2b497b8b9e16049d4494f8a22253a4b2c11b12c925e64bc89f92ba22a4a4bcc979146a05ec5e7497982f20604533497792ee3acc72881a91cc525de4bb8ff9037e3ca24bbc1a5035a3dd24bac2a30c2107fe9eb81ff03f203d40404373803a0dca4b9c53f274d25b636694da87bf05f41f494ef07bd25ae28f965692cf08b41254965a50a06624b0d0df0ee9257e36186c10d7a2cca48bc1bd036e3ce2164d451058703241914267a7c2099c16182c91d1d099e1338e8290ff21fc736901b037a3cc243fc917036621fa4adc5eb0bd243124accb3d0a122cc24aac5110a0e29924a9ca6f14a6142452f4951882e282a4a7c50915e9253674c8f5b0362407a4a4c063177e2f5a031c063177a14345dd494794fe2b5c0bd89fe928b251437886ed1fe925167ee86eb1fc5250e376908492470fb4491493fab2a1cea0fac67d0cea07d249ec93d17b62e7c2048b40927b24f4587841716f924f6208840d161124e685085eb203d24d62088409081e2a3a499d27d0d5e1d4439f85330a7a1c949f28931845a188a497c17d27e924b63259618801705f4005420b8902082a495d46928da0662494cf8103a63b62493c6cb0eea585441d87311731248e15186a506592486463883a891b182c246879c85cf43bc8d1817d0f86164c33882e6887b16042f743b9877210f4aa0491ba08e42341bd8f54923316740c949179d263d52488c4b7097200a247fc4210ef523b61538411079515163928545089a000a46dc467274221b246cc07507852256364959c91233d6c1bd904c90ff3cc40db8e4a90fb472c214868d0ff6098ca66483786c60a1a408c63d049e18aa404d5f50a8d1fce36286bf1689096e2d58a59188e12f412d85bf0aa51fbe1f093850e420dc444347c38b62531a3d2c5ff08ce22423b8d20116291c3e97e8b028ad759ec583840d1615136e33d868309b65184a4044d597de0ce458a40598c021c92006c72d001a1fcc552400d8e5e1cb4605400ba3560a2a004c279001a1eb40608009001601621e7c41126310b4e25285b50b210a2e3c1828b265a232c1e787750cd61e143c1828b05a61fbc3b3876b0d6e1ad4af48ae917de0f945b0823b21da29221e7c7850f060a2c16988250e1e0f3c996876b09aa15ac5da45618c961cf226ac3e510fe0f221e7c7310f0a1e0c1458b8d0f0a1e0c145872f181a4cb446587850f060a2c41d8c312942087c16987670d6a0324290964285172024368887b0c9a0c942b083cf09aa0b4c59288d304ca0a2c3d28bb722ba1dc23d2cb3728fa2fc461680c90f491dc6404887b0c9a0c9426a82d311962e3c39895e318020eac145846f08d22fc401c845d0b5a30b4854904f0c1642ba2b0c4d5119620ec36687750e5e23fc61943cf8ac2135446583cf0eea1cc45c743cf879e) (ReplayFast.packedGroup 6 0x2b0c59b89eb07ce283a5d0c6eb21112ace84186ed21912abe0e781cd0de23b224d6c6f113a116b64d68ba1039e07347614213842616b455985af155d2e8676e81d91f05265607b803a85733a744ca86f1057126563788a5e8573298c15c8f3286670ccc4ca49d19f123b840ec8fd08667154c4e88b7c814b0ccc0524b7d9fe23db40ce902c94c706d40d18f248f1f0e3c03181790f1d26565068a6709ef2df44ca84f71bbd27463788e9c8f1f1bc44d6447788ee2b5a377c6e5085e0d540e589d10dde1e3a15cc8a91455097615c825d174241ea4e7c9cf14c61bb46db4c578a1214445fc4c4d94be2f3a12dc55304b52c3e7fc81cd1f85296652c85330a7a18943924a5980ba2c3a528c1b50376068c791425b94b2294412d4c4b8c620eb2623c5fd0c1931167c681df1dc530f66228c3d1c8e06dc7a24c45a01a399c0de8f2a90bb217478a4c418a5e467261fcfbd212641a4786800982a6002261ec1b103663a225a3c1f128ad218643081f693bb1b9450c89dc968b2d145a38e97033e3f9a5bac1af038639625a2c1a103762d1202acb7500aa067c723414782d2051a52fca5f17b639340cf8f2497b706740d88e5e94bf3f4473981a514bd17ee2fd8eba89c319dc34384e0979f291c5208a3d108628fa229c4af08a613425e0ca430a1a28f2533ca5914a2299a5dfc5531fe2427c0d58eaa977b280419c8a0a97771b941aa908521420d5c8fa4ba186164152377c3391401154e37785530b7e16dc6234b9f855e14c25ccc2af0fbd2ac60d38fd2945706a47e8410b821657721c7ca2b1562142455a4009871e0022499c04112652df64ca8f7e965f05a43db42e39f3e07347f042d785c60b5a199c8a91e4e067c72742f382d22cba050c33301420bccac18f1e96eb01547904b6d9cde39c47348e67050a113a5b4ca9104062eba5b3c1b3036e39325a3c1b9034639725a2c1b71cc12d0673b81ab1fa50ae615c825c967b0fa41fb8bb688bb1d4c216842708b90bde146826e85cb19dc34482f685b30b64172868e966f31046308c410a123132599c01903212cbe3a9947a965352440574a4f8cf64afa516c6752b7928665278a19145a39140e18f36949f293c0db81b30376393a527d52b036a06e47244a2d8382549473b4a199cd654947974955943228b24a9c6e512a625542868a4e892f125c23d4b0fa6be138a584c1a51ce52a3e0b792528bf706c40da8e3e8a2f104c28b45358d7e17ea1bdd03b20e20dec7a2445d8a6a2a3c22e4af5962e0ce456e44d189a200a2579cea118010df63e2908486f30de41be8f5706f6412a1bcc37d06f20ddc79f4aef8d2a1a645794ad797e21444612437da08a3d441be908e8c0f52149ac860681d30e6c13740e781ce03a2499c045126528b65168f1702a63cb2558ca2b15612b0e3728b690a1a2d9a073c0ed01cd03a607380f101d239ca55dca8706722a02556cffb039a3f1254cd5211f512a4e286851117c5084e5588a931575033610980cc952716cc56145ad8b5a16e455f4a8f8c0a3732079c8ab011215c4a19408981e60224430934a94ff08a49f8916294f31b7c2808a5789fa12c423c420b806603bc52b40cd819a082c76781df1eed29de0e681d51fd528660ab8a1894cb09fc1428ffe94bf3ccc29f902c92cf259c12586078c0e1c9252bc489245528d6025828d010128be28f9400812726e40494a2d82b2055c0a78f848f1f1e3c7a340df81ba037c02380808427082c10981d703aa3afa3c7d0731f3a1e3c8294a299d221bac74540e79452039c0778e8a9453399c075900e944b1fec88740df944a28a406f4a2b8a2214345564a2981d6039471b40df9ce6037c7704a2581ce03bc0708e3c943305740a88f18942f3d343758f46942b2a442068aaa9427264424ec781133111de3c38be90b66304a220c49d08820324325847693e31b944f84a119e663c6c0e98eb8941f253c578850d15dd28365518787155127fe37289f994d21e224f8d1f50f0e1f124f6c50917f125663728b2912b22caa4f5c9eb15b6142456e49eb8dca0ce426a8509162d051e00e814693c73b544eac1d31ef924ce01f8ec690c310bc06b485d83a63f12416c1d31e391f3e0e98e56824f011409347c595c60ce458e47b78226051a3c8c6f11d5d1b4e3788f708cf315ac593462da462387c33c85e51c4e175c31690028cf3177c717462d8eaa1a2c33c87510baa14f495a46258cee1a1c272406d83da01b43ab87530869183e80c827b201111461bc837d2085112e0ae860e867f0dc43c84333814206dc31242f3834e06ac72240a199960282109cf7b1f9e074c769420b841607740e881db1d81082e06681cf039a3b12004c301001104a60808213039a3b32092ca3313ea060452041019faa084c772403195162d6c1018a1a800f480401885cf0062001c2f74031800e1cfc39d817113d62844111820b0eee01e436986d9020249aa003c125000e05cc09489f92c2245ac3bb86d30a7e457c80180f901ea27c40188e3b1d6e0694768420b8e7e1cec14e817104461ddc03c86750da61b644f68660824b1f1409241298bda5842092c21d13f202dc21787770cea1a1434186d30db24da4179862d26ea026c092873b04165b42092c7770cea1d9c9ba806500ee19fc3418751024a14f439c812885e71ddc369842f0cea1d9c9b4916b13f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42ea140ca651ffa0a0480545b38c0a180c343867f2cb9084640082108b53149c1f3845d2711132e2658ea7098e3ab2265c4cb099a42da1f3c3e70b52068c0dc8e628b533f540d68e7888ef03fc23b4345868e0d1404040efa6ce25da070c0ef01c23c3a0d0c5a903423f540dd8ff8834306840d790348b53407c7f481a3214d162e2c585a90b663cdc0d08f268b6729440d78f1e8b53162c35c81b31561162e2c58f2f14a23d622c5c6b9203a06747f3454b8a96162c7ea81a91e71162e4c381b51e51152e7fc8f75033a40d2293d41b1ad911766b78e2f0346353a1f3ceb31ff2067c81a438f871e06840dd8d4a871f37a40d18d3e86f72a4c4ed42b992221692052c0a505720dec72c81bf1e3d0dee0d681a91c890de697f884d29e90dce52687851485090e121938286671a4c34c8ae485e72c3c81a42df82f205ec5e9426f821a4c8211ccb3311310226023899480c71ddc031867f02de1d4c929406380c605a43a9877b0eee4e4433f938a80c7022437280630666490c11c8373286603ec1bd82df06b60a6c14c82f30dd640bc5088a9906f206cc50d408980c61b94199826f00c602241c784df0dca0ccc92182390ed20dcc506438f86661b94031826f0eee1a0c33a806301120ccc07d935317421da42ea82e38a4616a2137c0fb04dd02263bb867f0d0645ac03180890ef60ccc1bd8373251a1d4c1f391e509360e3c171924718b64d7a171c6e513a20b8c39c845c871f0dec1b9838e88bb49444ce43e78eee19d43b3868322d6018c044833301f60dec1b9838f26a617d427b89d10b4a04042f085870b0a16cc531438f8eee19d43b385f514190cce3a9806306e61dec3bb867f06660e3c299811b187e1c921c7c5810eee1a0c19985330b5245ac031808906f626b433a928d06e615b44fa8a0d24021da43c7838e86671604199438f953a2a845528843153d0cce19987770cea1d9c33f916b00c602241bd83730ea628a4045924729f90cce3bb86750ece19fc341916b00c602241bd83730ea64914199808b29f90dee03180f902e60dcc10c426fa48609ba1b9c373085e018c8b5942303ee1ddc33f877b084e0dec3a9808b248e55121bdd58f00c64a343a986e50ef645ac3bb85850112109c24b86750d0619fc1b981f70116046c1bd93530a7a509cb24807709a23d74498866086f71ddc33f875322d6018c044837303ee046c045877b0d06109c922819886e7018c2c0936685e7217481b422184421002171c8a90dd62ab2073c5091479015607386f100a909be2c58589166d039e0738f2517b63f42073c0e717b6067c72640e796123cca031c77716821dec0738b4704de490c8b592550eee19fc3a985810ef6101c17185ab0a661c941ec8195251e277c4ec821d141a018c8178b671531018e10e80631586256437483e9002e36a480f42e38eee1a0c33a877b248a1d9c0ca821d07a62772137c0e70ef6109cac787770cfe1d4c08d8b470b0245ac37286850cea4a34921826f0a6614f4392946b12ca188c94789df2a220d5417183b307ce2eea171c4270e7a18f45e7837b12a509beac785810eee1a0c3428675248645ac3bd928d248a1172073c0e70ea61ddc33f826f0a661c9434185a90a7a16142c086750ef64a3437285d50ed20f441fe95a507321cf417182dd0c464742171c7770cfe09bc29985810d0616a42ea800705e616ac8b5928d0ada31341c786f105c6404a073c77b084e1d4c3bb867f04de14cc392958f06e6161c9c686830b5216ac2c0916b251a125c2b685d5000e07dc430946701ee25544ea8a5f18ae039a137c26f0eee19d43b394710b02087450b89d884df161c3bd826f0a96149c9c887770cea51c42c08685248645ac946958f08b911de6d9808088bb109c3b3840113ba1d9c21384010aa6072c37281ef26d2400c17a89e300ee037423b873904e2299a137c7770cfe09bc3a9935f0cea1d9ca38858122d61dec2a9845d0c321bbc50c895313f63fc2377c58104391866200845d87a208744ee426f8eee19fc3a9935f0cea1d9ca3885850b02161c342924322d61dec946958f084e11749c68373222a196c30c873904de109c200944908ee2efc1bc86ee88ef2bbc213840718ae11da62dc3d903292b5e1f683f115d511de23b8ad713da2c5400b8b528417000c915820b0902381a61fc3d912192f3e1bc8b5f16ae2d4c5aa888516b52f060c38b7d86de00a23dfc4150f7d2db6102811a938b01dc1e149a9888a2e9a454c6eb13891ae60e08a5103523f3216dc6b905b61a3a02ac0551939041e08389a8857322a405281a30372390a073c0e7057216ac29e8a5f0de201547958b6d034a3f2251bc53d09c927ee4bc878713f654d451b4b41ac9a4daa4f6cbb70f0e2eba4eacbc1179d27464e889ed039e27524f6ced5039a3b224edc9ed17d127167738fd703b23e422d9c99f13b616cc4e24b37807601a41ad437b80c62b0c37883e906f52ace18f9160945728ac5be4aaf968a2d0480e4a67987e420a531c0fb007528a64d68a0c8f2328a437687908aa7154c5334a178aa60292369ca170dda1b4a176c0af05da5182507c1511a4d278e59b8ab2935b16b450789ad155e278a515ca6314563cca5d0c2e12a112cde3788ba093d71b9430186012b8a273a3c7c38f0b5a1e3c1fd91cd13d5298e5318b7c941f1bc42d643e780c6) (ReplayFast.packedGroup 6 0x4f3c1bc8d1f018e1d5c1ae837d07ae27e4900872526be14cc0ccc4cb17d1031e03b856d0da6592c039947906fa27e43a892010e7a5b4c08d8199129e308c06383af04421d94ae3862f180e2fe4609837b10863082063c0c71279253e70589fd18c5031e03b832b22d2031a1bec9f922361da49009301049a4fcc1338afd129e0df2369d28f13f10de6801806500ee01e49b393cf02e607fc61f875728221b4cb69837927191b4e30c86d314dd30fe801807726ce4f3c61f89f92402088429f8a43145231161bd8c22987f27e43b5911b24020416980853f049a0414133894e97c357ac4fc49fb8cf627ea4fed0ad0de241f247cc51f11f1250e0318c228f234fcc8ee42ed99260bb463f46d38da6308a176cc73032e2f5a16dc2db05da02d216dc4df05b51b4e36989430f2107364fe81cd20492f6e1bd8bff0a0e2fba5ecd2ff06d22f3a312c003089a18925e7c84d07c52f06b0f85468a8b1c8438f8544973f2fc460d9249181d2b6614a824485ff0bfc138495baa364b2a3d4c95b0f510b1e1638bbf03b63b32082d0851fe642847568f6f020a42524adc95b173d1ea64ad9032858f07745df4105820a1ea41634a5794ae2b64a5f4a578daa1404a5f864d14ad27f60e689fc977f3c147f581d91f652eee0aa815b02c23c6253bd0791e020c0482f41d194ee0744b544a779fd6075c76c41cd839a29dc7c04b9f8bca40ba0e6c1d1039a3eca5ccc75509662e6453e482d905a3af23e7ce790f9e3902578cf051f66074c8124ad9893213f2538d0a7203e06e474c4239821a08e21fcca7115e20fe41f88ad895e32bfc1f68bd883ab07546229022929f2bc44a78afc972f194c234928696db1a6cac3405b82fa016a563ce6b035a3f32538ca712936281254ac15502c23e120a8c15d02a23e8a4fecfd503b63e3a115c229045653324f9ca0b13fa106c20b89f2944f1cbc3988a2694632a5456349fd946210544fe4b678a46151a563cb8d17c22b1a54acb8d081a106454a4b4782a63e2a5a0c72f0e622e5a577c785181927864f085bb0b622f9a41bc74f106d22d699b9339159d1ff63c28b60841b0fa45aa418f981a1e14608418d8ed6083457787fd031a063c29788b500512cde6128a4316670fdc5ad48b586de22d2120c24100712c3e3aa84b3173e29f2577c5db15de2a648534aef8bb630941068a430b7e2b569238be88bb7176c81848fd86ae292c57583f316c50fbe1f78ad715aa0fe45db43ef946628041f78a4a891b22dc39d4283850612323afd3550e8117a63aa91d4841b27e447e90a70bd208341d5cc2515c60fd45ad420d8bd20eac47e820d190e1d7c7158c071826309c6128be917f247c428f872f0eba21ac8848d7f080e0d7c94e475f8d5a0ac43ab871d0fde4a740bb84070d5a301c6098c270faa1d1c58e86c506921bd461045e991fa40c21d5c8fd041a321c1d590cd206a38ac85385e917f2301c6098c27184a58b425386cb0e5e147c3af875d10da21ac88488931afe101c14f92c091fb2ab42edc5db0bc640ca106c8fd041a2eda561c7950515083610688fd15de2b0c5258b0987d22d8a577c20d11fa326c60d4ab19a06016c5c748fd841a23f43c18bb891fb23f45588ac3a14617a480e4ab187e21e0c52648fd8b5e1e0c60e420d95322ab46f28c87180e304c5d78c27184a2d6c397851f06c61ca438b820d0f2a23f43b14aad8686290a54ccc252b7e2eba549cee503be3e3a53ec6ad236529ce7f58f61034a3a7a27fc6d509fe48ea533d30b0166023c2804a658baa29949858eee94cb175429e958894bf3d2c0d88e8e94a3133429f83e68bf72ed40be8c188687304c2db8c24842317ec77140ed868603b410844eb815613aa266c4cd1e7239e40d28fd494533ab47b781a51fe513362668f29033e3942266c1b1033a398a263c003099a131c6584a179f86556c7fc41d5942e07540e98f02942f3ec40eb8eca8a0b1b542824083800632dc6b68d0d1a9a3874264808289d71aac2754a119c3217ac6b449fb8d061be24f1c97113b513fea5384fe93bf276c202488786e20f5444349559e26073c7fc48f192aa23c2066c0cd11ed0d361a5834d0101277620189db869e0d4404049d58946536a4e8c44d126e307a4d6c67b0d061bfa4cec657222926560fe83d303ed1fe62ee867b0ff113ae27586fe930f1abc9cf4965976a10445914959a1e20f3a4aac78311d5083e00f820e92a7199c414414d91760534b4e4319a2820c624a2d43d184d24a6345958490bf40d47e181d31e2519e62b592390cf104a625c885e820304a44948100926324c45514943834a2512498c78515552446089932090bb21743c2878718a91c76390871c87531c8c1d448a9aa46407a44cc1831781024e0ab8092825305dc094465b8e9a55ea19fc369067d01b61d0806c8ae712142b945dd8daa17722e1c6a9118111ae2e1846a89b71a2c26d46138c06184a255c4ab2b6d090e32d824288871804221446d80fa11b228bc5171721050e97f9646826f050c09b840f17710b6ea3082da90c307f4a7d811300512176628878118a520063a883fb16da06623c7c75725c51bbe72981bf1e2d1ba61eb835d0e491ae671b81bf1d691a4e52085af14950b6e16d80ac8c4712a4a484619a116250c86545e18bc21e1c3c28a7c8bc329cc3c08a708997132c8638eb30992)) (q (ReplayFast.packedGroup 6 0x2401d91e72b4648045d0853f099a051c01d95a30a7e14cc90091e70b0a161c043809700120d0c8f38ba1020a04a66b68d0d036232da082d1e70f1e0ff201dc147012e0024082803b025248042c385b327f20d54a8481570a6e0292094c03b0b0e051c04b80090a7e04a426641578ea20344157412981f6066201dc147012e00240ab803b27c63a6a01dc097028e055c0828751010e002429f85330b6602ac3b28129000a16142c38087012e0fec0d094e50075068603987512cb61b6cac2412986aa034437181292b0904162c38147012e00240828a5101f606640d09201174106663a885d30a6602d4a3a8205055d04160ab81051d3615042718198820b174c29f8c450209055ea4480fb240a4d4a0a3c5850b0e055c4fc80970012278c5288dd51cfe051a1a1c34f06a20d0c4ed41578b0a161c4fc80970012278c1d594b9080a055a141c8912121055e538853f015503be0fd889b03ed035e0ab8282810f025c004928f010e03bc52140878b0e0b8c25c86872bfa148c3aa8087055e03dc18f80d681df062c04b80ef0b0a161c369800906f6062c0bb8097248e16142c386d30b5614f449b8971184a2ebc60f834d16da1c9c58e8379242d0dee4b88c25175e27741f88a70820b3ab47b781b1205d02ae082894c813743c44764097948602ac3a8809700120dec0559201012e57ac004856d0a7e1334a3a81f7025a301c6138c1317d21cbc28f809b05a50dee1be854a855f07ec0fb83a5271902ae52189f90012025c055837b24761aac37a87010ada18f4157437d8a4e2a3a1bdc5d50aa6152c716845d151d02ae4d682e2812f290c2c28587001215b404b80ab23ce4a3c35486f50e0218f432f82af0ff222dc1a1c92b07a653ea157cc07184e304c61088f917f104a697f8b2f132902ae04b800901560eac09482af06f60d0c853437b875614fc2ea8a650d561bd44a6849726164274780944121410abe09480ab0756025c004924729da0abc29f894c825302ac20240ed97d225ac57140ab812e1b9400481cb057e02ac09480ed05db1ce438040ed955a03b481a815d212d04a62c38129070902ae04b80ab055f26b492240ab85da02ac04b86ad0a7a24dc1bd8a2d05de0bd4a5d82af0cbe09221bdc53d126e148c062808f296601dc9ac872481574f8c04b837d06f6161c00484371d3602ac1c2c3850e0110de380865707ca10ce6038c13184a2fa460f8b5b0e561c0a1bec37b0b0e14cc094837d070b25c445b437da97619fc3c7840086f7062c20042ffa6163a6a04bc00913f24a3c90080970ed64c043b485ab0a7e53b43488c3d129a245c6038c1318462fa428f80ff8de2445a04bc9f924021d44004809729da0ff49f180ff0a663a6a07fc3d329f61ba204bc9f9251e002417f88010032024404b86b70b0a161c07f8477070a1cf217fd28f01162002176c437097d051e98593eb028e07da076d087212e03b481a41298a7a13ac2ea4105922e39e40d98e5081df03ec04740c7a48a1a1c456409ba4c6156a043d4fb0a46026c3aa808703f1023e9239353015e023c171402d8e462f3a004c0090e724f3c380802c81371c8425f9572810f04a49c6402d8c32308a004c1cb018e07bc0f481ed279e021c20f842320064d9c03b806501361b9452b89ad05c60dec17680090d5203ba004c5d50aa6431c78990971f863acc84382850012054c016940720de4304135802728f1026e0638087200601949b3842703da07a40f7809b0b6652f44fc80ef8eae1da43b38a8f07a214cc40f409b818e07bc0f493cf010e109c9b3900300ee01e4211841f0eae07b40e5809b05da1cf408283d1151e290c392853301dd0bb66e88ce91b7a34a400486508137031c043842705fd021e9e780c703da07a40f781730396400c9b3806505da475c52b89ad05c60dec1be86810d0a19fc36b86d1013610cc24b83890186114cad185330a7a1c94043836b09a1114e12d85d51eea25dc3de8fc286fb26b4a7586ff0d52096c2ea84030756429a1bdd3dd0d5628da176c9432006019403b9367018e07b40f481ef080e05cc1be8db90e7a04a41bd94bd13f21d443b4876701860f942d58a43145208b437882ec86f7400c032812902e601dc03c936713f21d4490080c3020a0f941bd412985c604a4456437da006031c0f4840708661cf45f082ff06fa53948e591352bd90df680196d300ee01e49b389f90ea204141f28a8f06f7290c0778a290b5625241bd8c731926065c63f410593f20df42b081050ed50df6330911b13f10bfe90089f884c30d9c96d400981c6002212ec26128c5031e0b99003279e4d9c03c807700ca03d40638a570c5e1d5c42987010f22193424b837d1a3e060c0c3835d05fe09748f395a30a661e3a12ec75708a60f5c3c78a8f26be14cc52c84cb0aa609745954453a7ce114c2ea8553166e429a1bec37d0d121d5c1be872107c518be9e7900301ea031c52b91d70e021e44326849706f2382c5fc40c7a00603d403c80c70c5e1de453c462fa00603d406394bd0b66019403b807902e618bc3ab892913f21da43b383d726ed24a63ab837c8c5f400c07a80c7297a53942d99367279e18bc49e80732cb61b6c4948500927b59544fc462fa97a27e452187670a7e28a461186f104590df60ff8bd927190de65d78c2708222c72063c77b200603d4032807726ce) (ReplayFast.packedGroup 6 0x13d4278850f273215642ae86e70a16191490787430cb61eb415580c0804b031c61d803b004a031c61c86950a6a1d241878c03186a17fc3998467183a16dcb2984cb295621b2063c189186e00ec0128189176e14d406382af18662bcc6008c1b10da129c42291f9277d031e6008b0918660ad40638b8e856b119c397840d2c2a232446294ab21de45fa0c4c025007606243c08bff0b023064b29886d186247e4b3a873a83131e042e09651248e11f45ff8c3117de119c48740c78eaa589c2e085230b0206242a2852f018e151c437806724a500960128c11181e04c63c08c0c804b00ec0128c3b1bae300c0988c1d0b6e594c3ca88bd0b021eec39d864b185d009601d8025176e04c42c0873b0c961cbc60d82af185a147c435883716c50abe60080971835009601282418f022ed20c2cba92ca62eb2012c03b026200941b3840d25b61e0460c402582621e045c68b610bf63064012836312ca1e7a012c58129a6087cb318025088e4a0c9e241318b02589c2e09651248e06145b3813122724e8a118c7370a3e16dc0be8198838f0fa40ab4131896e148c2e088090afe4e5c9f192888077290c004c03b038e109c3be803b0012071c3138427239a45ac98787790efe19d43b385ab18261d346118bf918422c745718131094e1a64150955110d9071e0e3916b0075071e603803b0462090421781c684834a3c0044231ab1e00ea0e3cbaf18262fe45c48b1d02fa147c253959b11010716b5685230b9243548968531046219ca004c00923ae00ea098cc072c5a2fe2004c1c700760d6431384270012275c4e98c73192231fc631851f0b6e129cb16886d10d621148fc8855038a2e7439b8779191a1b1c233918927322734b5584f10aba09f424980e5026248620e2c62718fe0d64631851f084e0da43bc9569191900266128241038e00ec1ac862700120abc34a873b155a304c603863d03890abe1a8803a838b0714436879523f222f4414837a838b147c2c8962d0cda2dac0e28b928483071c01d83590c4e109c21b817711561de412082af191e31d46408b3f18ca1244233874d094e21b442291f925ce13c49cc9189060e1b9caa842af8076071c21388ab0ef20d643138695155a2c745ad8c13180e30845fc88290bfe1ccc23388bb2956167a0e3c1c7007610bc6128a99175e304c5568b5b163a0d8c0be87072b5d071e01d8009038d090636186bd1675071e923842f08021cfcac787770e765014341807502da05c498b82e326a630f4aeb8a2d13e100ee01d8a42838b1cdc30641998e520fdc3b1860d116619b4aa1403b8076309a076c0110846599c01e888e8077090490080ed055e117401d82410d520d143a595a3118216ac0cc8437180e304c5718b5b17d22e2428f84a50d4a027c1b082d310da21ac41c828713a2135a076c2af08ba09041a281770eb21b940e595a323ce16ac1f280ec82431aa48e792ff1cfe112487e824d056903b66038c1315c62d6c5f480ed0f16228404f888d10e21f643e381c7038a048419342af88ba00ec12086a9261909061a2845d0076090415783ab080a46ec22a42af84820d1422e800902ee10cc1d58c0718262ab44508795273622f41574433875643f42194241868a117401d82b104822cdca7a845588aa0e2c612874b180e25c46098b5b17123084447851f0e520d8458e87e5082e248222acc25180e304c5ad88f517d109060c3818302ee2cdc2688c0712e2304c55688a10f2a22f41578241126e115401444d1966e30946098b5b044a2fa2265c4a7230a58b2112c72904490d1601d818b2bd600ec0c590dd0076062cafe845d0e96002427184052abe46ec9c295971682132c268834489c70ac41f695612b2e2d0461284d1963a2d6c5f48b892d22105c4b088b28997195c01c8ad90e89124663a8c812a3e319223bc01104b2108cb3393e7007a12ba1f6c18b0eae004412c842329aa0aec1f6445d984627e401d930f16b611749008c071826147c57183f317d203b42da82d30dd621b442792fd183e1abc402445d93f200ec229c18b2bd510de20f836910b238045ec43ed897212dc01e8028870b062c9eb885286f72dcc9cc8b6a858b16440d18598807700ec5d7426193ce462211ec51f1142051e3a7960a812f05f4a8f405b8a3e579a01dc097028e309c04b803b128a4a3c02d408784421daa02dcc071712016c609403b812e0024900873b0e7e18f41e08261184e1d3c4b88c0716b62fa4609872f06c612942da817d0a3e00ec2cc89a3085221b4435829f054647e41438ae3183e1adc11e861b1842021c4684261abd6172489c8b66812f025c5d78c25001227e41748385184e100400489f916b6301c1bd836307da25141308b8916b6148cafb8ae3058a4b1c2d590f517f10fb65ad90fd0e761cfcacf89c90c7a0ecc37d8ae2870b309c0cc8b1d02ae2d6a1bec24f23110dee3948b5a86f35b443ee84fc86a3109c3bc434595fe31446328b77167e27546454261982630945d7826117110d0e248864710e6146a076cc1301da301a157cc250f76307a0d0c4010b150666397872d18e1055e20889591145051e1f29301175e0fb4571408781a2021a082c7c5184500ee6038b1d0e5e00ea04dc4a512d9012e8c782f100960d3204bcc2507e22eba043c6e3068a4bba01dc09b079d002600480632bad00265218147012e))) (q (q (ReplayFast.packedGroup 6 0xc1a22ec8bd0e5220a433187168717009401d838b0c3a306a1c5c02500760e2c30e8c1c8717009401d87810c3a2fdc5ac8c05183211742038423083e585458d8b87118a1ee43c98c172d220e2c5f3445d86f61b2c5ac845d0e922f9c3509691117622cc86f961508d22e1c20b8b1b2bee10140468ae1013e3a62234cbe7094625a442c96bf08d210149f3843288d3211435695f711822c6c60b84672aa20c2427a43438e9a1b1c1a140a98b021734879845b015111761f283f7124a2d6422ac18b105e2142219c7e925fd100e19c8b18879f1a6419c82a105a1098615196068343367cb0a4025804a00d401d40cf8b9e0884a2c405babb246948ca40358b9e10f2012c1a1176e00d421781a1004a00d42b8803b2222033caf78c0f164a306c5f8805b23fa26fa12fc6e30fc61b8c5cb81f311f500d601d8025034200d200ac4fd002a07da12ecc3b241657bc6078b250faa306a118c6db0fc6028447d81fd88d2194cab541ef83fa1edc0fd40a18caa097201ac1ef014203448e584fd006a4ba2050c1ef0dc644443018b9700fe1f8c0f988fb0dc603448e594bd0d16561405041f384be195431b40a18d161b8ca8780d103ee042c9c680750802544c05041ef86f64444af78c3b181e2c9460d8bf1082216d43ea41a1804a45ac11840cf8dbe4db42e686352496033c31181330ef207bc0f985f10a820682118c025007608c4120c24101a252f400287b514ae357c1a64241800a1ed42c08907275e22dc4804231848230e41208bb904820984012803b0d2a44445c88c11183a08c45b2437982ce4e32120c261004a00ec3c0824122222e341b3840d18322694606432d90321cea130c26104822ee2130c02500760df4130832d01a226641bc432d86fa09841f88c39164e30d434a82a70d8617fc8888c1d065a0f061bd8bf284c31e0413080d113120de2130c781181a444413043798b02598c9d7873b077e0f0440e865906f10df636d87e30b02598c47493af103909861f88781164617ec60c8965119a23b204bc72f0e6630d2012c02523ae025a063cb1b170e305c05dc25704c2372204bc02500760c3c05d80c71876025c5db434388ce17fc28f91ad2d56132c43680b7053e47e41be8334812f306c04b8c0f02fa2ac204bcc1b181e05f436b8c010d96129c04b886d10e21e548fc91fb2bee2bac56b82a32b920f3461687130c92248c7508c3317e2240c28c40c78dae0c3c063834317aa2f345e385b72ca61e5445e8dd70f76489c5ee4343975a2eac2db872f0a3e2ea4b29886b0f2a215445e894b0dae0314afb840307de1eec5d888dd079e1804353893717662e9caba928308ce5ac474a42af95da0d0c61740c7818e0abc6088c032ca61e54b4d95f715d910a69138c2e818f0abc06343cf8b021b5c355962122e6488c1a588fa855f0abc2db83cf17ea24bc3ca969b2bee2b7a1e7c17d0b6e0fc436b88a10f2a22f4b4d87bb2bee489c572435195ba2fec1a1c657046d0abe1878bf7055e30141a19615118a43bc46491f9170e510c2c08ae105d208dcb3a8c16868710345c342af861e3014187842917ee10041f886d711a6305c2ff8467055e2f9c355962123be488c1a48657275611ec824822716b10abe36586d716b2489cb4894d91176339c57040bb81762edc05d803b061e30ec1578c0f0e5e300404b879511960f3c59242af98de0abc59c430b8b0645ca157c72f079e23148d182ae860f462413ec30b25cd031e1878c1c817700ec012830f0dca031c1a88b1317aa2f345e386cf0b6e129cb29886d0f2a21148fc88bd1bae1eec5ee893725060c945d985ff08ce4e648c492e709e209f418380bb0bce0d0a1a8c0c71756031c586830f190e1cbc5d48bad0a3e16dc2539653221221b43ca91f9117a2c2c1a28bb10bfa1a6c3dd889307de0c14356918911822eca1a2c65725d1031e18780c71822300c1f88c1d0b6e05f404b87070f2a22f4b4d87bb068a247c5668b430486195c87e890910310d160be95af06c62d92063c30f018d0c9e0e3910516b1031e2c082e921fa0dec1938bf5180a2c645f28c0b02fa129c0634327864e1cbc1f8835106890dee2c0926e86a30fc41a8841116362c143814351894616fc35083f121f64be430a82a716350d165f3910516290c9e1f882b58e5e2fdc8828b16830b2e3c3dc8c32818f1a841f885ff283e1c248d44025807600940638185056a2f2c5e28bdf17a6018c193842f16210c9e946958f17662dfc12b91891106468c66a962c856b061415a8c6b18f6321404b887123f60c9c2178b4a864f05f4440958f17450ad60e5928d0046303c60d8c33018230020c2cbb7181e30dc217928d2b1e257c923874f186630045928b8f17e217fc15382570d2e128c3d1918d2311031e01d8025018e0c3c5d5842f251a563c60683f10d2a30146058bf516322e140be84a706ce507a063c03b004a031c187842f2b1e4a345d98b7b17522c2c0c282571281031e01d80c70049062692391a917dd031e0e5842f0ef6563c203830f018e2e341b392db1831031e03186950ef6101c946802307e24ba4b31863d0766031c0c493990182220c87787930bde16ac3b187092c062c6a0c4cb8b06ce4b6c60b40c787e22ff45c18123162d00960128c11004a303c01281308183119c36387330bfe147c253809710da21ac42291f910aa) (ReplayFast.packedGroup 6 0x2f945f5835986c20fcc28f85fd0e561f6a1a7c3390617027c74743078e621d345678adf15b62b941b0851f0bfa1cac93b82d2860b1d345b28bf315da5b04617430386aa2d6460e8c1915c22e1c5f38c1506c2089caec874b0e625af404f85fd0e5639ec3f58d7f0a3a259a17bcbf3082e2e02160c5c503164932146c18300260d640124287a30a0b4a11fc35504b20bc4131823e84bf095c150911e8487027c25283a2848317fc36484d2847f1fec8e541fb8f022c8a0f7c42301a2463c17890d1051a59640f7418383f600ec0098183048230da0c1c03b004a004c0fd8c3b0eae097c20f8369027a0df41c283dd1c02060c0bb8c0f18362c9428f82870faa164c436830323f230cc2ff8b2518ee1afc372874b0d2e1294269823f060a090c8cd8c2c850f0b0460d425f8076009400981fb18761afc3a58c0f16c62e3c39782871866097c211918f05e2543c1c282f7049e44945f88c1b24ba12942da851f080a1644436886b23f20c6c315830b1859097e6198b8f0e962c9418891111836147c12f883b0e56231461691a305a60c1a143cb63171e1cbc3a586db01520c448888c1b0a3e1dd44638855063630b4325928a84871acc121861b23de0a1a0c1c41f06d20f740c1887c861718f49c14307a3922fc2167c02708f1097e39784d083f700ec009802504be09040fd878102622d841fb87290e06124a0fdc1fb04821e04098898916c23064618872f031612ccab7934710b616942ff8bef0a3a2e342d586a10c1907ee3c081fb22223062054c6db0fc602a212fc013007609045b2825f18710a1ea72808084bf1ca401d80250026097c14385b70e921a544148c351822025c45c88b30bfe147c3f291c50c1a0d7c5c8841f07ba05dca8a83c0850f0a1c1208c38850f1a5424e8b65186a304460e80970bfe062c259934710b6169428e8b910b56183212fc03b002607ec36d8b6504be16dc1be82cf18fa2e9428f8737050e270c6238c94859f16dc3a48695182220a428f88b9030e0a1e32585612a1a09961478f5c84bf444460e41fb918221ec32686ad297a59f4380418797221cdc0c340a984b2108c06882f104be099405481fa84fb1cdc18d421f87ee2d920c3cb65063630ba054c18710c211bc5124013804a46dc0548c3b01520e2c0128013043e303c13e85b52bee101423b8bf084fb1cbc28f8423056e00443a6858d180258b443595f7080a559c92e8477030e0d7c13e8c2d050e2d8a13ec6a7088612ec8e7421f8152303c054838b00760b04397838b0a3e02a4012801308460adc3a6827d180258b443584052ace2d8c92e835f050e087c5f88c3714262264aa68c2c843f2d8cb16886d108a21ac397851f0e9a087a162c467134109f6397851f04b200443a687571802129c365962d10da21ac5b1884523f230dc4c8821f17e209f436e864313760994339427d98663a849df421f986e0b3c22f8ea1043e0bac5c7831b1859004e0548c3b0152303c054838b004a00ec13e83cf164a147c60084a7061610140098307062221b4b3491ba802710142da851f18022fc42539615118a468c2cc82c502ee06b40d791bb171e1ee461989910da2004cb1091df2a5e0a6c47d8dd51cd50c2e2da8c0117e21aac2d582b108ba16d46008bf1171e1ee461989910da2004cb10834f13b623ec185445d894e1cbc28f94f502ee17bc2cc856d10d621542ac88c11d410f3e13e872f0716147c05483cf180258b4884886d164a0c1e8fc8845094e1d3457583070f1a229c61643cf98022c94b16886d23f22114397851f22121ab4460830798663a84183427d871602a401d827d058316d4181427d871602a4aef874d04fa1174253962d10da08fe8fa8355186e10143f68b2511fa2bac1e7823f1b5e0b0222ec0a9180109f61c580a92bbe00ec13e8c0086232c9420b8b8e84fb58b443684a70e5e147c884874d164a30dc13e830386f62fc213ec879108a20e428485750d2e13cc226830306121bcc870863d27e230b20ccc2010bed02a6012827d08460adc1c580a90622559c2028177182249741af94990b6e1d3428f81992ca61e545b288bd08ba4b3c39b8ad28333147c2db8b6f15f22e54351873703310c461c5827d0152304460195f72ca61e5445e85b716ca20a434a8c388153009413e8423056e0e2c2db80a92ace10141ab817724ba0c449fa87810f2a22f43dd8491259e2414572846915d11246211925d124a2d745b0846988862262188c49108ee2d541128be2815300ec18880a92bee04c21a8c8410f265a42054c5b72ca61e543c088bd2bee26245b083f72d2220a43dd8bef0d2202a4615431197ea0afc248967306a22d545f18727062109f61c5827d182200ec5b2872907ee1c0c1e042dda73630ba13ec38b004a00ec265827d17ea2d5c58c82dd06f62f9216ec3f72d220894459817721be160421b82e9170a105c493427d8b6e147c39784d72ca64424436884523f209f45818417169e0b74460846916bd0b7633e86ad2ad909f6b298795117a21b48fc8845080e147c2db874d07ee1174b4892cf10521eec1b0869105ba23049cd8c2908ce462413e8b1e85bb2b6c5f58b8129ae00e432b82dd0e01135e5aa83f70e521c0c1bd8be289a31b3420b8361259a4b62265c38b007604c424896530f2a1e0445e8b612d22124e1bd8bee89231e045ff446988ce)) (q (ReplayFast.packedGroup 6 0x2d5c5f28adf12c623041f283fd094a027c60586c501522c64008842304b2463c17886f70ff60cdc11482bb007205dc60485950476237c43640a9894a536c9138c08811b07f411e91e7261e57dc6028be507ca2eac58c84a502fa193c194404b801a01fc0d681fd0daa1d2c397808d0d52479c4f08d5f0b860f940cb83fd0152147c11982430022108c8c782f10dee012c1a582290942438c01c889f29e204f4435887102ee032c3e3825f17d62e0418d8b5284bf147c289424395922c54924886d0df2213c31e86570e1e2c7a119d1e707fa170c35487510e961b341198adb12ae2fb415085ff04860bdc42c92ff086e489c426817717d61a3c450869f09424612121c6cd0e5e1d1c3ba8177119210dc8fc8b81195a095c31e8867223d08ce8f383fd07ca1aa4924886d0f2a1fb48fc828b082e08cc352809f0542593c16842338b86568c4828ae715a221641b496bf25fe39fc9138433109a14cc126873b102208ca054d1e703fa065c1fe86a90daa569c1f285c316b22f9c5708c17013e090c0548b1b05e208a474140a98d8a17fc35289690ea21d2c15090ed0fce437c3cc883b0942105c5c3885901524bfa121c2350072089a0cbd1e707ca1aa46af89e10e5e4c3c81e95f70462097c19381971226090a12fcba7129649243ca828b048715ac11fc81d1cfe41440404231975a0c9c58d408d801a01fc0d681fd047e08c404688fd0f062e7c5db8aeb10e257bc1b18260811b23f420287830bae154c2ea8c1b17e22e7c575809f0f2a3a5c1458407011908fe006807f035a07f411f824304bb2cf45a883f116c5090e200800d0bae154c2ea8de71bd21b543c1903d176e53a4978825c847f53cc15887570d5a07f436a823f083e21641b4868f027a380481e8d5f116e276caf0423f8f06306c5cf8311158507f6b2a81fd047b1e0c60741fdacaa12cc0f785dd2bfa062c25f9353080207f41f78e99047a1e0c5f8423d813e1e0c57541fd89661d54a6a81fd04631e0c5b141fd8e5e1e0c5db81c7164906b603f800d15de03fc0d6807f001a1ff411881fd266e1e145da8c1915d208fc5f741fd8e5e27843c28bb5131230642fd8bef07d20d8c0e38197047a18445918407081a1cac14f80d10dc6574ca668331171a30ac25884b5068e21bc0fe813d146908c603f800d01fe06b43fe930f046230645748bef07e64924352809f094a21b441c87ed262611341218b23231e0bc419b8229059a08ecabf8c2a84870fcc3a586cd0542536c8768987185508fe1b1897484631e1400641adacaa03fe00685d713f101fe07f807f001e00345b28c1115da30740d686d504621aa48f383fd047e2fcc254966710ed08fe924886d0df2213c31e865725fa30ba118c51f0b621d345768b6507e6101461d8729259e1c0c45c88b317e6471416e94170c1205dc0be818723762ee20d6c00d01fe307403f81ad15da304428f8c3912fa079e9008bf281ff003403f965515da2d941f98999080a30ec22a85bd17724b3c1b182a31166442c1c083cc80ff003415f80ff03ce2ee45b28c1107d20d8c03f85c3186a025c2ff9655240230745f986112c660a9c39582af164d01fe07f81e717722d941b183e90e9e30443a8800f001a30e41188c1d0b62147c0be80b105ce505c203889d10da21ac438883923f60f34ad786670cd619c459380d1270e57cc5f983370a22133c379844d0c7a4fc461781870c7e01fc61a4231acaa079e07f81e6828f051ca0b421f8cb24fc424d874083fb196422c93f083df011c026850483cf00346eb8c3b17722d9460885bd06c6079c60e817d282e1c1c3ca83cd117a254a0f3cbb916ca0d8c4cc8c3b1bae003c3aa84b303ce17a458794d505662c9c5cc81772b5e47ec45f96910b8e2fca0f3c00d035b175c3c440ffa61e03fc0d1c21f187503fe00680ff05621d5c00785d718762d946088c1d0e521c0c5f994ad0f1103fe0c595fc8143028421e803a81970c1c56840a1851a173c01d409b816658e405a404f809e026c0dc81a31cb5026e7ef819f1d19013e7e49011035a399a006c03b051a00340124015814a0f4c71c400da6c2026c0fe80cb002a5afc059836910b2107c050875725fe04f428e804f24a608fc8c781ef001a2b245918b150d32027c07f400d8e9a090c3f981e7094a0034618828715d1079e56d84d51e963a3c0df85cf210d00360e5800d0e9a12941a7869715ce17fc169886d0f2a224c465829f0eea53d417e830914be3bdc0f3901283df30645708be72d7a0c2a00ac09b03fa032c05081ef06aa0054118825f15922c8c58c8b150d32027c28f80ff8b6a03fc747425f8e9a0d5412187f304be12941818c0d18622ba428f82878bfe0a84352828684bf25fc5c08adb17da0bdc26a825e86070d3c568923d060d08c61188b1a802b4ca498594ed002a17da121c74d186a2d945f98aed187217fc1f9824284632d6460e8c1915c22e1c60b8be707e6105c19e41fd87f65162065c6b50ba2187ca998133261613f2054c84d0d1d02862e2818b2aa9026e36d875725024c3c2e1892d03fa02a453383550fc60b0404d841f06d204f405082310196020204dc09b164e2b245818b2316322c6c5838b1f0e961cc434c835881370d54181874d060a30e45b08ae917de026c61543058d860c141998ad1069e2e02199c3330e9a1cc4183834f16a6) (q (ReplayFast.packedGroup 6 0x3a240d28fda80b705ac9294017a6ea05c44e24013a61e568c98a92ff0a660482006c01300b600349b08008801b016c039890b001a005c5fa8b5700b6004c03986a922f21da460283fd011a10bc58c407380b6005c009800d17ea30448f385c307ca302c039930f01522b7c396874b0d962d5c2518507220e1a9404f8833107a437c41f954f0fe21dd4279829f0612101c05b8b19240e1b5c19b8335059a08a411d8039181101ce2e18c0b0e5a479c1f28b570d522eac1fe81570fea2c6202dc0a10026005c606800d17ea01cc6028b570b6201fc2178b19011a2b7c02d80a9a4022f92046d30f26022eac1f28363027901fe00b818e80e7005c0098073181a01fc03180070f5101fe00b818f00e7004c00482c10049005e050807f0026005c046807316b2129c054886d10d621148fc880d085e2c0c36780c116c2143403184f10e7e117c23383b316be1b643bc93250c76101c2138b4f049e2d4439b8367072503062178b030b8656345af833b169d023600b80a100fe004c00680732402175c0608427261e1df43bf877917b61aec0c2851f094e02a446d808c818310bc2eb80c117b6031c3a6851f015221b4435887123f247ec0a3856d0e7618f49cc80ff0db21de43259325080e4a845bd827d1761051e421928d01ff2ecc5f68b2107d20d8c4c240c7975a30645f38b1b0e9e0fa4360806309460a9c39d87a5182e192c3bc8c15080e438441188a2818310bc3be91e70b86563420383e5018202a443891fb254205345d940c1818e2eb2046cbed15ce141cb2b4073802e028403f8013001a175c2e49245038a491cad1847d17b6431c85e85bb12b9005e050807f00e62d94365872f002e2d642d881ad0f0a117c2338b61064a2d7a039c08d0142175c009800d00e60ff499b91e7240a2f6c85040738026480403f81cb001a004c050808d01fe0304365872f13c201cc8f383e50b86051c23381ad17ce08c4aff8884829b26a45d6414797da305c5d984a30a3e0ca4afb8b2080e7278439785d717b61e1460c85fb176a2fbc28f91091fe61114206896500e630c4a698b8c81832ee460e89930e9e0d8c1f485b10a3e02a40be886b10e202c48fd8407254656bc33382a3164e2bb40a38c350686030436b8c38828f051c886818681ff023400980bb8b92021a046c07f0142004c006845301764804365872f13c2053498780ff030a02a40d6808d10d906165f38ae1115e305a0a6c5d717b64c3c3c28c1917de25ac57440bb88a630740f380a910da20e4883930f15d90236233883915ce441c5f6407f80fe00345aa80a1002610bc58b928f17ee147c9008be3249221c48fd808d1752083405d408d884e4c3c3be8add12fa2ffa03fc00d002e2fdc28f8c030e5e02845aa801324022f8c924886b0f2a2154145878517fe1aa48f388dd07ca2ff43b985ff00fe2b741fd8ba92bee0ad203fd24910da1a9403f84d30dae0a8458b401780261724af5818b010d004e00b8b63001a004c00b808d0f0e475c5b0413d82fa58948fe95ae802f005c607800d002602348eb8787181902ee15392a2802f0034009814d011a005c09e8b3d176e563c217928d171e2c9405d8c32827b109c31387790196306c7508c330e6604f200bc14d011a003400985bd0f0e065c20085bd0f0e065c1fb8729085e06140c48407002e594c38188710f2a47ec45e92a10f762e9c5da939b1761005e60c8b1b175a597c00b869b182906161fb87290309065e213862703131de43be877f183230c435d80978e66025a0c2c42f23ae37ac5da8189164505360068c01001a004c046878723ae2ffa046c08d16c60034009808d0f062d920a3c64b05d626c49418a7f0c4104f636381ac815316c4b16409788ce06b2046c00d0026175c4fc813d015202343c18c01181e2edc6198c7715e61b2c0e38b25012e2fc40a385ab0196148c9e54147981e06b49238c1a812f48fc44288410c7a20d411b910715d5023659e8c03182230ec5dc8c35012e1ca40a3808d2c5102a62eb89f90da219340548783181e2edc39781c7164a07cc4698f5c81530c9422f864d0da22cf4601899718762ee421485bd0f7622ec4598845238a442cb12814d183a2bb411b80a8827b003400985d713f204f40cb87831802303c63b8af30d96061460d80cb035b129cb1689cd10da17949d04185831610dc0c28b25056e108c1f69566832f04f400680130bae27e460181a3182230ec61a85bd028e2fcc9cd8c2f0f7622cc8e29653272630720a3c351247d04f600680130bae27e407fc3250c9a21ec0628da30e7a11d41478f5d088e0da4a5a40a9964e2ee405483632d2d02a66018b270d9e4ee486e8bf2801b45ac006408d8b62147c1b1817d028d01fe28f85b107e6492404f965710da21c42f587ed0f8e1bfc0e483372a620b34337837506fe58ca028d337116a2d42025d6bd18310036006807f0096023436a80a90f0648ecaf29227066e18f407f83fd23ce30b45db8b6300a22baa07fd5e50cbe1aac46086d52476172c25489c706a502a6025808d0d5601fc00680ff0f0648ec4608b63181e0d2404b8b25038e02a45db40ff8daa12a43a891e7040a0b5c91d40cb8b7a16c460d40a98d565abc36a8757056246bc1ae86250fde0b8491d408d8096480407f404b80fe1d2c00681ad0daa07f4025808d047a1aa48f389e1180a) (ReplayFast.packedGroup 6 0x239a007c00f002200fc022800f0b0200fc00881730cfe19dc39e86ff2da6088a01fc581007d01162b7873c807f00449ff805c801f1cfc39d867f0eee003c00888d50cba00fc33b827e807f011401f805f0cee1d9c33f86f90b02067a02fc67f0cee1be40088079087e273c5244045807e15e4008867f0c0219dc301856f0dfe5b4cae280450cee1d9c008817300f219fc2c0821b00761ddc1034045802217b4a46403f8e761cfc0088171280a09ac11e401180be019c00d812b008a4d1401f805f002201e42ec405f80c2161c0229345007e1cf4030849f2d86004433b876900f2276c53182af287628841ab8236807f018439c867f0cee1be4008876900f200fa02ec7392cd6273c03c8a48808b004433f86770ed21bfc03c867f007f1ddc13e40118006113402284e1056a011433b876700ba00445d0806102de00fc39e8299227247b42c280892822041c02f80ef0425017e6b48a11010500fe301860500c215e4b2d805f056a011433b876700ba00445d0816f007e091c03c86010e72127c8e8829b01be028c263855311c6140c4ee40a39ad236246e78a110895020e50780a280bf000c24084891c0d017606b867700be0114001844d09c20ad434387670e7a017489c808281af19dc33f805f0dfa0ad4022941d008a38c4001844d0c021cf450882951c06322202fc2b3008a000c22684e1056a180c30280610af2596c03c867f0c0219dc39c87670dfe571464f927104ea2cd402e805f01ae131c07d85e30bbe359207dcc4f0462217206bc68724e6020e8f6825a80bf284400180331ad2373c0ae820a808b018429f801180be1cf433f877700c2017c24f808300220114a4482b52d86003c06b8205038e161c0448d8b1bee37446b68d0d19d232dc0eb811081af0b0403040458cfe19dc37f80d700c2017c33f86770dfe066c1598083008a090a041c67f0c0219dc3019345052e1bfcae240118cfe1ddc03082b50af20a3c02f8079001e0b4410283fd0106081414d86890e420f8c99a8a610c061814b2d849f01f637541a981690022041c12f89f685a35b0c24f82c180f2161c47889de856b1604030428f80be19fc33b86ff008a0acc14780d780c201e406b8a48851f017c0cd8061048701e430186050bae15ecb2d8b35000600cc6b68dd11a1a05641054207801e178453d416d86e6292202fc0610e720a5403c867f0c0219dc37c805f02da081c06b8a74840f000c22683912812182ca05405f80c21ce414a86030c0a15ecb2d856700bd05b603c8a6f01af08c41b9405f800600cc6b68e1d1c6634346c5805f0dd6035a030c0610e7d00fe01f8a6b16690186030913902d9028e0018d691c32352465a8d270992028a0b6c0790bee05b410382430d121c841f086770ed248741728003089a1a1c33b84e514a60fe46344243840e000c22686870cee05b42728061243a17dc03c8601143e294c5368ce304762814102824282db01842fb82070e7603ec0b68079051e23ac2468a6f00f2276214ac003089a1c7c38c8601052a181a159c05f1aca03c46ab42af85ca1a24390913d046e0f841f7423785ca000c22686870cee13943008c691af2295450e823b140503ee33f867701f608da143ca41148e27d451f8633147909fe3b4807904e501161438dc504fe35da01fc045007e337214fc41b13e909f6007827384c22922135c8592d8a0ff2130c7811495067e3bb89f88253003410e4079801a01e4139821c80f301e4094819f00f204a41308079025214fc293426180061134086853f09c24fea094c00d025201e413985790c061814b2d85b3269633a46b68d0d1c3a34f40ce85eb1a9a2ad45608260833f14fc4b740798e7e01e439f80612272067c030827328220034103873b0e3e159433f86870c061814a4384fb06ca4d2c12f8c5884871cec14e927f24be006c0b6867704d61004202931504fa4e3c121428f840a063a03cc28f00f2019446a873a851f09cc9ba427d8cfe1ceca0996d284e716042f785f704fa173c139427d8e7e1cec38f8caf04fa158a139c2730bed067e6b68d4d033e32da143cdc51b5909f693d88d484e719fc3bb873f0e76175c0c1823d82e219fc33b823d226509ae413840484c3074c694425f9a7a33a2121d6d306b508f6a7f82378dfe5b4a119c113121906be1c78d6b1a6206bc6ae422f82f605e45d6414d891e05320cbc67d045e065a065c0cb1559084655d8aa68313062471c81d703be1bbc0ea41898422062435c415f82fa2a820a8c15f02a22d1c80a4071803e092403842318af2018a106d589095204cc27f41c58fd206e20a0c569009a24fc18e402b927650bc19184990055003600681c5127650bc14e814083fb5144220832283e73d840d8902483932c9459387831639014e88d8052838f0f4c1fe41c5a04e00320dcc45b0a91065e0cb826a836b19f46794197870609ca0c7d2010135062e318841c831306e40da8e34828f051c5ad418798961d020c2c569009a14aa0a0c141027e0f0a0b5caaf168a2dd456341578d6e1ad4a764093812626e40ab415f82be2a520abd01502b2057479a414d890a122c858414787d22eba09ec4511e7a0ddc7a740a1840a0282090c53f0ac903fe5ed8c44818f123c3d040c1a8a2459419140a980f258aa050c2b10d6e28b4527868e811b42942aa8faa80ff01dc46c40739e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x7be0028862836f001417c41b1800a21320cdc00510910336002882e810300142244067800a2072032c005103101360028802809300143ff4047800a12ba014c005005100f600280808033032c349400384fe000a004c23d0ba9001619e88f7000a019401e806711c2072c10d804d009200242b4819b040626dc00c89aa807b00240e58047009200f408085f10b82376a057ce5703b2390200dcff30de23f8200cc0090396019c032804d008e012485f83510aaa3c2c26182192055002600492470396019c032801b0032011c02481930432040201ec06700ca522a004c00503960124023837f0202376c262801b003206440048581015e5ab4118803d13ca26f448e81f5135d02be0328049008e040400c80af09ba14fc0d8400980ca00244708067036e175c8eb80cd0eb20b0c0c1821883a7077c7c041b780ce01941118009819a1d641ce829903ee238400480190036064c8eb80cd0eb2175c1914009801216ac92288e1019a00242df85bd095a444c4cf4009a22600220cdc04d009240ac7c7903308fe269a004c8e103360e741c884c50011066e0fb86e500ca011c024885f0b3a07bc1d1808f11c2006c00c81cb03220134023804903621f3c2a185c7074a0d4423f838b03a606dc0cd43a591c2011c4d5899b0406027c77290290a2a40ba1d1c59d2ca106c6470801b0032072c0c8804700921f3c08380ab03620f4c9ec43238646060a1ced1d713310e463c180cc83ef011c02481f707210e4e21380248013002455140cd9322006c0668019067a06441c9433d801a2382066c8e1001a0334b528dda819b0cf403380650432011c02480cc867b019c0328219008e01248f383d306790e4e032806704320e46023804906790e3e7e081d91e210a664c8878312e100f6212803c83eb02fc0268047233d00f601e81f505310e2e023804915e2125423f42418542090218bc6d7062d0e162aa8f1087073bcc277906a87030de484043238aee0c8a1bfc0650fa101be1d0806e863b491c29487550af20c7449d437d8e6a225202cc5290eaa016208cc11916fa06421bccef709de42121bbd28d18610dd612e836114950d9636696a086c309741ad83eb14650d7613e873e86b7097450d4359892e4dc439d43358d4e2672160c3e526022a62058c1810a3e0d9c20583350eba02c2159c5210ea224ec1608751056624ea1abcaa708162ed21a9c39d0ac90c6604888a8859f05ec60942898202504418c41b39faa3fa40d981b71e52398ca08825f0201044e08992a4831712640c58631059d049e1448126847f357c11f435189823b321a7c00d14350b6635482ae801705f4005828b0e1a1c543ca87c30ce219a4ae542c390620dec0629663058615ec0958f5e84ff1aac25486d5247609fc16c93ea8697133495380aa86870d0c525434782e249a21a1c3eb14350cf608088f68677285420c840b17710cd639b8a2e866709ac8ac432f80c617da194c57b00c5043e0878972864f3d8c1724323809242aa18ec26b01de07f416092d081df1d04077926c85830b04813423984d6052a115c6cf0e9e460a0e1c22b04520a4cad04095a536025406d40b3ac4e170411c8b66803f092c00f80b28377070c0dd8e7883f72c940fd8b4d0f022c9a18ccf391d7a073c794415d938228e40ae8bd4862f06d41974131826231f2188c5810bed0c2e20d8b1485673d8c1594095812a08ba184ca0107ca4c02183c17b13190236046909c853b58c45f9402ba85e409c14e802a841b05ec0be8a968007000c10640138006004a02dc00300b50c1600183788607000c21942db80060b6a061c00301850bf600183a485b3000c16c42f7800617a2178c00314f90bae001888685cf000c3c742e5800651ea16bc00327190b5600189ba80db000c03642d1800626ca163c00309b501be001806e81ab000c06a42c58006599a160c00326a90ad600196b68567000cb2342af8006473a14dc00329610a6600186e0852b000c89b428f80065352146c003295909fe00194608237000c08d427d800651ca13ac00325a509ae001938a84bf000c9c4425b8006452a123c00325fd090e00190d6847b000c456423780063cea087c003021d08be001868e8427000c392416782f64fd20a1c0030a421d5c813893b02ce050a105c4151721081e2338a46840b57dc50041f392a2288a0ebc8ab260e4c1421083690db24edc7b59507083a1d12041c083141507465558aa70f022aa2013c021004e12dc3ef40118e2a00420cfd5532c59057e117815f152102d6a7680b483370f4c780414582f64aa205ad475016602d4080801d00ea05120cbc17b183905a639982c482bb05ec4c5412b8006235a088c5d70519041e4168f3881ef458400180f7063103ee1f88bb481df000c3af40eb88062b7a06fc0df03a23f540ee8ee481bf074481240d793ea104c51940a393ea1064511408983e63a7a041c411146501e620c8b0680d31bc4553406184e6293202fcbf317e21e045f7400f8912003a015c02b204d01760bb82c6808b0c5c0cb403f8d5a1c72019c03305a900463998856801716c4005400f899203aca3f884b0a35000e0088003089a13840078047007e2984032801900f21a1c2c08b2911d623944718507098e3862008c03f001e01a400880790cfe19dc21f86ff13d623ba01fc00f195e0134024807906ca) (ReplayFast.packedGroup 6 0x17cc611401f802e080c100800d24fa17cc5718b5b183e027c11d928f182616d40bd8e812d26398200bc01f0b7612f42da817d013e005c3b3867b0d5200cc02b85a5014a58ec0208a2b0de2160463f40578ed6088400694ed038e01042c084e700ae515c7294057801a2a8c0968189012244bc1734041a4fa0e42019c7670d521dac93e9411031e394c02080572272071c89e93e31cd20544736807b21a239d41c6824d050200cc1dd8e6f1036032443285731ce1015e0c794111ca61d9c33d876b044200342d2805706222a8c5cd82b3026a31b200bc00d043a0274b1f8016813b49f400684bd013905f600f85b50b7605f416c963f03a90b660be801f0b760b649f185f915c50b6600f85b50b7607565708ae30a460cb20bec01f0b6a57ac570401f801a007c0be821d002f1dacaf58017044105f600f84bd2c7e003493e809d843a542c2c08bc0803f007c04f800d02fa027416c876b07ca0f4cab1836f282244e47c681d5202e02441c6912f048e2b421b7c7670d52007c04f927d15d212f41c8858104622b8c3c28aec85b30034540409d801a007c04f809d05b20294a0884f7150105f60be800d251e06520bec01f013e00347e995eb02f9007e25e95a3003e0dbc73b963b0de240b21b7c00d2652540474686f11d55007e25e927d003e49f45b08ae9047630aa00fc00d003e4ca43d3824d1d01007e73b801f20090d868888a4081b3036436a8242866b417483a83011dfd0c761b382a70d92095c65695c11026222c0ec96048457128c11540198bae0062075c0eb1819005600a8a18824b057c09243078ede02620b7c75906c102863ab80a0818705bc061413f8afa01f409f902081ab024406a41f78e7e07dc39e42df8a923d7c1d4413d827a246a106d0991ec206f474f415d82ba0b7c10643059f563fa40ed909885b30b647fc800d04be1d5c3aa815e85bf1e04181420d85be0832181c307157a2f420bec94702fa05e454142d987ce003416c41418af6050216cc64112ed08361068abe85af05c416ac1730e7d09be07a81eb2205023e07c808f04dd0b3e13c9218858317b4ac0411383ca044a156cf611e52076c78e427f95e2097c74f414f829e00bc0208485119d0966613841b0826106458e8baf262a2e22090c52128220482027d16b009d06e65998c24809f013c13f831c809f475c15682fb04fe2a8c52181b922d60b3c609804f032a09640828087058216ac5fc93f5175e21c48fd84d884b3001c8b582fb154609647e491611d9e02fc5fc425995462da45fc81750f361a4412c404f84fe0ab40dc916b000e0b3c609874d05f62a8c521930f020a0d5416a8d37009e2fe42d58c2315c6129ca8e93f485ab1d4c3bd83d904e90b3e13f8aa3059e290a0dcc27f1546290c1678c25184608c42908a43182616dc34a875322d6409ca178bf90c7a0c0c09593f50baa3d7c0dc886d089a307c42784f885932b5460942ada4862c7213fc00d148509661f283f10ed23092103d02721fa04ac16441ff82ee09fa073c1ff01ce1b9403040e784621d4c25e873f0e76039c09581fc81cf08c439d80e7251a4dc451f8163217900463df813508ce00420ffc207148607fc8bb4207840e001c11887a8840f175c1b941ffac1e00d41b94175881e129c0c092f30e221c1438587132a75058e1038a3c823f0d2415695ba81db5374124409bad3e4b3a00bd2010ea2016c00b950b0b0249f45e0405780ae0874123927d12f64a049d2407fa4022fba02bd3052b461db498a8355056a015c03f804f14160f945248a01143628fc52686bf08360a84b5088c90fda43ac890404f9d3a013ca08930b0b5901fe03f811f149101fe98a876d023e2ef202bd20113ea568c3b6931506aa0844b1d804e805b0f9c04d854a802f015c12c80ed0d521d4421b8163005a084c1b783d107aa0b54ad181750cba05d432f8751021e005ca2885490b0e0b5c0ff40178ba64d843a8853d28ca184c39f873b00fe005ca02846d060a5662016c437074a00340768a0b0d9a1aa4290802d144e101c3ba88c523461d9c28e93611486174c52091e91475058e21b833481db0adc16c8423262a03b401682bb0dae1d442e195a3244e05d4087865d02c651948e985490b0e0ae21d2c00d074a00343be8a4c84b3479c02bc057079a003412c83a5884e293212cc02d0ea209642c085cf065a016c2fc4259801a46dc1b94057874a00341e6805704b2108c016876f07820dca02bc3cd0d7e0fec1f2800d0ede1d2c5058bbd14020a8450d8a4106e6480491e8a3b148a129402b43cd801a29221e0d66324be0cb21d2c00d149200343b7945906e50e8ea9794fe84ef320c6248afb04ee2dc2189c17b0b5622841898be4873b05ec18943918a8e4e942a6438b93da2ed20bac73d0e7605d4934870086ff05ec2db9416800b1724002434d8a420bf449d433d87d2495a08fc5a90a96047c14441c1838222a2196c58124cd026609b8981155500163aa852f28e24914291821301320012191c78315450c0e813812b09cd04662e085ee800b001408c423f800a08fa013c005004d071600281c48027001400942f9800a0cb2175c005060500b6002802c831b00140c642d5800a0baa15cc00506990a6600289da84ff001415c4223800a0b52053c005014d086e0028906807f001401f41f7800a15ba0fac005116d)) (q (ReplayFast.packedGroup 6 0x2a9c554858101da2a8a077c29929d5023e0478581046224c2047c6e5011e0744077808f155204ec0908aa081df04ec55080ef153e45ac54e84a7011e2aa434a874d2c5a21b40b4968881df03bc04786e503a21cfc3bd875300de471a090c5b713e903be506808f8ea2023c2e785d31536053c29082750aca048408a80ef03fa45ac498414f954627d409d8aa1153e147c924897d10e22a048fd878515564c3c3bd8a91024a101c19e8a8a827704ec0a8823d029e1dac1eb8220829f04dc0a78aa7046204645064151827651c20a7d1d7026d04ee09b813b23ae2a9a09dc5c10b92283209bc13703a21724047c08f24022a6a09bd6a515522aac09b8581064504de3c18aa30046598a076c78301d7475c555405382e2014a063c7570771023e00b89f4811b008c3a24073802e2fba035c13720ed017e05e873e80b7003410e966300a70034a7f950b043a1e9c10c808f03de02a4029813b2d96016c035962700bd01ae006950b11561dec982877722d6001c946806d0cea1a14200825d204211ec17a8073011a03aa02fc00d2d9603d402f80ed018e0874054814f080209740358274829f0034b6580f500be03b43a8823728a103b63918352818f017c006814280bf003410e96cb0152542c1168df914521bc402f83031e52398c0de8fe90b9e100202fc6f10152003498a805f0b9e074497081fa80bf0da43ab84fd00be1b6c8f7405f86d24c543ab80a91dda140434683e3018e0e7c2e7805f03f60c0474384c920c5016e09d800d043a016c2e780ec8277014c006950b0f4e07bc4bb810380b61d44076c757023a09746f7406b82ba34fa029c00d043a014c2c0806b001a087407683d70fae031e11b85ee80d7003410e87a7011e0864b1f8053029e53fca8580f5018e5b2c07683d30ef646741eb87d7015225ec13a82df25d2101468f8151031613f4094806b06a2384470590bf03a2122c08181df293a04ea0a8c3892be609a423a96d10c1204a403583511c22382c85f81d11056077c785412982522ffa0a7c00d043a014c07683d7047903b60068195029e1002029c00d011e53fc3d3950b03de086407a80ed0732014c11e8194829f17140434053801a023ca7f87a72a1607bc10c80f501da0e7c20387d702ee087405482012932108413e851d0142053c0298151223629dc0fd4151849a099c5744053801a23f4029876922364a043b5874b0cea19ec12685ab0b8a140413b8c430b2e21b443887cd02a22a245428ab70f1a2b120a8c26703c62b2c05f8af6829f516447e81fb066a1bc483c41379d1206fc7a240ed801a0874b1f80ed001a4ba410e40ed81521ce42f7800d0fae1dec07681951186166c0e88213041a0e6c195813681db1f5c08d93b3048e166c9a840a985da008a029cb7907e60fdc5808053192d023e3d383c2809302840548049084e023c006930f02a2053c3808060811f4c0415880a90092023c006842707c20da40768151a9be0182076c73f02e21ac2054c0a101f21f4a047c0a1009207a407c82b1043a08640b9946f023203e410c8173011e570c04593b7038a03b2024c0a101f20ac43ab93e726564a74a6b81130116570ca37872306e20124111802902a200348db930f00c20dec17886d10e464d9c054948d030a11ec255935882a3064c8ed821c829f0a5c0db40a1829e1604050414f82a2053c15893bb05de1eac1ed83e103d208f407641518bee0282076c7a701d9053eb3180a0829b1e045b2412f971e30ec5548c0f0d7e43e2094cc010f02300a074c85f037622a2050ca2d0eee0ac4ada80a113f1037635584e4818f153405ec5810251027619d8a8c804717dc1618023013a03f407a8a56813b1b540b881f5043227ec8e5809c804717dc0b8802303ea4ba2011c5f701ba03f410b80f501d2053405e82c30e0219349b880c5064e24cc01185d7153a42fc1a88155153e119c84090bd20ce123c16740bd829a17dc07e80f501d20c5c380821705860314193864d00464dc406e91d702a202f4499863d0bae42fc1a88e1102aa04bc0be80c706f2053c13c8382818f420485e906704f2031a0bec6c708ce4e64785918d03be231cb50412f982211cc59340bda3ae300c0a685f701fa03d407483170e02085c16180c5064e1934011863d01ba2fd458b872d08360d9446491f90c5618a4128825508c211940be8301017a04bc7cf417d870a3b320a6c5f701fa03d407483170e02085c16180c5064e193401193712cc2037403b91d702e205441bd85d7154a2ff40a68b49293e31e20a6c933217e0d44708810302aa05f421c827d274a053490c813b0aaa420413c906682fb168459040e98bee17bc07e8701042e0b0c326937101ea03e403b8171280a0314380864d01d2084c1939661036a475c1cf91630f2256ec0be859b1dd105f61f183fd00a2023484c8305060e2ae20a8c0c5025503262d5843c813b1c0437c86ad2d69015e9238a40808301048eb80570b9a290c03dc787149101a611d900080af174c5254041949a174c52585cd0065000e355800280671e0c521402d8f52290a00fd2b72799005e9fc84bd001a005c100801f005a53b40c7963b2b4601a4515402d802e080474d80170066080425e802c8067005c100801f001a4f8c01985db154500ce9f18915002d007e00b8203040212f400f94ed031e58ec51586f12b46) (ReplayFast.packedGroup 6 0x5e93e911b006a00340028068801701540068005006a002cad191e7002e01a62e4808e802f00d402a800d000601a41018017261e002c8f383e50b861aa410e96a52402004c60a8ae1044e305c5f386c5013e01bc5c391191192213c41c87ed25fa441c166863d17ee0cdc66c406fa61e39fc12690068027000c101930f23ce0f942e1806f011a0e7457387950e5a1b14465931b22322b240098ad080df00d400192012d4a479c1f2821d00de2e0420c814480df5a948f383e5006a0874009830b028901a600b930f0016170cad1803500aa00340018005184e307c5718c210e961b142e4920118262fa4252839d29b61e5458e88cb002644645c440178016479c1f285c32b4600d402a800d0006001400b8c2718422ebc39686c524b21724609401780aa00340058003040600d410e96a50311002e01a8055001a000c00280171872308c034806f261e4c0c5da800b0b923062037c055006a003410e801718460a946158ae9047605c48034069a49e01ca00bc03500aa003410e80030ea2005c3b580690b9203b40778c1280d3005c01a8055001a08740018005040657e43c2800d0006065c0344017806a0154006821d00060014900806f184e307c5f486bf002e1724609839d10e21e548fd88cb10d244645d78b89261e0ad45718171013e08ec05a8e8280df4804037878517e501be01a800d002e17243c2808e80ab001401a80552d4a05b202ac005149a480402a8035148632643a88579040d015601a92011476290c0378055147a00145268a410e9628fc4f4851f0e5e21b4435879505161e142038a4923ce01fc04180d124120ff40e180130072288c18d8a448107170c52386d50d5204ac505823f244e40f45228a010d3a090203fc0d701460a7c0098a0a80df16ac92789e080ab2904276875100aa58b451f92010af2409c13a811d22a5015601a8005149a290c4368795109e47e41458055147e01bc52385c302d901be2038035000a29345218785149215e439d90fd0c7a291431592fd049e2804af8930f0105015636584ed006a290c3c2872f149206b42e18162800b1d44002807f010e16ac0878055146629041b1806f085e282c15380bb018221c48fd83c7080e1dea060d16b147a58b451f928d018102ee1f2930100a101be03f80551482001404385ab024a01bc412879527ea06da037c07f00aa0014092877b080e28cc1b1939d06120f2202ac751000a021c087807f001a057c0ca876f006a03ac003875123ae1dec3bb916b2b4a19d4037810101e603dc02a898f184501fe05d8005a36e00148eb876f006a46dc07581051492308c60c930f15d20fcc046807e820b1dbc01a91b701d61d440c78a43009e301c609930f239a05ec03183270ef6075c571810506aa2e241f981351f364a9c7bc418f831e1dbc8db80eb0366080c0dbd16b147906ce8e6930f031e06cc8b58af4836700d498791cd06aa46dc10e9012831f00d48db821d0ede03ac0c79687261e47341aa96bd2025063e27691b7031e4804073418f894e14343b780eb0b6205ec2ca91cd261e21b442292bd15920fcc0468770831700d45518be9184e2ebc12c84a507bd01a601a808f00d106260ca81251fa906168e187e11b2905f61a7800282e72924073c0e7147505c69e493ab0e7901be03783270abe0bf20b4cc1d0f02306a0aecbb90f022eda0abc5b702f61ecca0b415182a20cba0a7d5190eed02c639b874901621d6c0a7415582a24d0416189cb02ca016c5244151a68205542e0815082ab533c2e0917521ee455c33d868303e21dfc00680e714b61d9c1304151a2ae044ca2985f0829f0d9c205851f11625a0c28f82ca80bb01745df81d31db104ee77d81d91f490386070902f01ca3b92020c0410ba9048620d820a80f301e459340cf8536246411740a984063f52053c2bd0051019e0678067056e04842038171014e53fc89980f50152292419886e301ce28ec9408060814f4c541b496bf03ca0ec413182ea80cf282c5268121053e085c0338a0b053e085c0b883bf05f2029c4bd406780ce16240118060819f293409080d7042e033c52480670b12008a067c6e5019e0182095c1f3149904860b8940525d10476a1782750af21104095820881df05ec0d940ed801a08743a887690ed6055c08780aa80d300340348bb9032a58347e6408f96ca3074613800302f6080c10e83e5011e03b45f9822518760fec0ca8fd481db309c00183e5011e04740bd85b12402100415880ed11664714b118c03051a27e2076cc3b0f760b744fc408f87ca2bb420281e7011b0e7498890da80d32d9488d94dd185e4c04576824b07e601a2001c0eb01da023c55380c500062a7c1618aa30f060482001c0eb01da023c55382e9154a1cb4362813b154203bc28f8003153a46b4233886d035a47e455193990c7a0232001c54f01da023c55382e9018a000c54d814f15524d84551821d0f51053e09d8aa113ea147c1698795117a5a4454541219552480410340ef93ea023c553813b154216dc2d88aa926c22a8a075c08f01d62a9a076c5870b0a023c55380ed153a1b5407740ed81da15e454f40ed81da480454d808f154e4d84551813b154211142e18aa481df03b49008a9b011e2a9c4fa91e707ca4d8455186a902762a842bc8a9f249221b43f680ef0dfe2a0419b82b92a620a8454340ed811e))) (q (q (ReplayFast.packedGroup 6 0xd8c009967f149902863b780030826106c20c80d3175e056409080a11711034e00184130f06106420d876f01c605640908105014357dc046c0b7293100e632083e504be00e40b58c41012204340148191011a115c05085f50246051a01cc6410a7e17dc3d481968043115c050401d81ea07ac0698021003a00e41b492a482eb27d440788f282e72ecc5e18bd1033e2f2201bc0371645058eb3187390045026e04d80f2824711c481a85eb218d01ee03d8a3e81cf255481a407b80f60146028806080f701ec059c051149101ee076812313ea153c51980630d2a01ec52180b3141645ac0df8a3d01ce05d405f8a41251a11ac0b18f0a816701ec521877b0a9e018c076812313ea28cc2158a23016602c4520407b8dca01ec07641238ef6153c0288a4900c645ac0b98a3d085e282c0768a33085a288c0a285f7251a1cfc0f48a4707664f54091825714821d840e1418b8ef615ec047405194660144505818b039f290c02bc03701d90146afb80ed0dae489c0c58a43146601443c18a4d148a28043be88ab085e1c9c2038a2313ea0d9c4da92c90b72015c51d418b81da073c1bd8a3d031628ea0e7c311068a0b0c51f837b147629140e782d70435073e39380510e060d820c5c0c914660d1452285fd0e4e062c3508763117622cc8eb9529149a282c3658ce7040907260118060838f02fc8be41c5a036072c77e8fa7039e462c7f241c3928258b20dfd3270bed007e05f84a7003e06f61008310811f023c2fb40e982020f4c07441858d5a504c1218184836f06dc92a83e28023095c3648010837703f49b9409b983e2d6c04d8ae282132fa4084878317e506e6047877a836f0adc94d408992220224a088af08367176c52141ad842e05020d1c435058a10e2020c74925a900160028040825300140944009800a0022097c005025d065e00281b8831f00141c54019800a00620c5c00506850626002835a830700141ba4171800a068a088c005022105b600281d080c300140304169800a09ca0afc00511f90576002825c82b300140e44153800a060a065c0050195051e00283aa828b00144ec4139800a154a096c00513fd049e00283dc82430014534411d800a559a08cc00523e9043e0028c2c821300145f84105800a2e3a07bc005164903ce0028c2481df001450340ed800a292a075c0051865038e0028bb681af001460040d1800a303a060c005187502ee0028c368173001460d40b7800a101205ac00516c502a600285d4814f001420040a38632064204ec00502ba2ed2047c7532486023c04e834d086102760478577251a45ac47f950b013a408403a852d25490276a8594192041023e0f691c6811b4f9c1074081912e49540e64073aa2e054202ac00502d1012e2bb8118808b09aca814035800a27e2018cff71ee606947584007889e40aa002c08d006a023c006821d00620154022928f000a1dec921877706aa19d43b483fd07a6001c4c7804b02f60842002c055000a1ff40394055811e0034001805523ae01ca02ac08f001a00c401a821d0d524a3c002808d013a05ec8f3818901520f940a293b700aa106c1238b0301020aba04ed28f000a2d62047c00514350116022930100620fec01a821d251e0622046c035000a2d6a03cc12100f1021e0a38a4281070d5c5c64031806a0014018407f8676145c04e4073800a2d9202ac419000a2d3a022c005069d00e615d80a707c500de01b91d700d100de3c183c50eb2375c17d83c5007219e43c1899713262e4403981cb00d21e1c15387491b92208c41091fb22e247e445f8045186a1b2412b8735024600dc656837d062a486c142848701c6054c3ce81270e4e205c02a83bc808b175c3ac86d110f601149138c2f0f7616bc9a78295183901ce1e28783007224d403487870bae1d640018dd700e601fc43d864d04ca1cf203fc2a700062e448fb882322e224d41e282fb087630d436482570e6a416c18a921b04e202dc09692b11f4d01ce15383c51bae2e448fb882323f245c45b2899713260ffc15f86ad118230d4364825702460c7401b837d062a0edc1da8487017245ea034c7870f0601a461c406f904a04d40bc8203272901a601c87870e922e344c1840900d22d8439483eb25ee208c410917123f201541bb40698f0e00e48b58bff171a1f2403d4055901a0d8c36482a704ae1cd40918037259a32b41be921b062a57ec14283b70212038c2ab8487027100e63c3803916c20fac3ac85d713f20a9cac7916b00062ffc20786cf017e4bdc411884500aa1ebc33284f30bd64cbc03d40558b7a01ea01cc78323ae00e40068a4c8073475c02a8783054e0bec1e2809916ca1ebc34d8c2f0cae00e439e82350766573a02ac7830b7a475c526401787e2103c15385b72451001e0039012802708ec34f872b104620843f6880721d659dc1a0838702b22052005c36308260f22002c00b24fa1724009800b24fa16ac01a8055001a08740018005032a04940548035001a304c900818a8027015403480130016005c01a800d0006304c0bd930f15c649f42d586af043a48040a18be9016a0c4c252809f0d4a398c43693b710724b5c9f2401380d20154005930f002e446c1f2800d00061e14900801317de30640468ae8802700340a180350006080c987821d0b86195c01c89370026305c114813325d901a600585c924f9) (ReplayFast.packedGroup 6 0x1be0ca85c100de021c051c0a700a2002c3eb806f00060574051823304be22a2055d2430259028e05180a7015601ba051c06f02ba029c028800b0006504408680a2801704dc0988183014e24e400580f2826f0c44098c183026e04c4037818300a2000c0538f0103b23eac09ec16500b504c6028806f00a604c407a82c10e7d04c60378087817a01442f7821c80172ebc09e813118262ebc028806f010e2d6c613800302f2002c8fd88bf2d22491c084413d80a2000c098806f16b61dec2038179067a47ec45f9691059104c6098808700a216340ca806f000605ec09bc0a71fd104c603780510006080c0ae80510b1a0654001806f02f6029c10e8fcc80df02cc03d8057828a062c0304051801a28cc03d806f00a200342178a0b00ae15dc521406f801a28cc03d8131085e282c03781ce8263003402840ef94160ce407740118dca004200bc163002d031e06380168253068c00b4121830a005a08fc345002d037606e80168047008c00b40d981b2005a08ed5bb002d046608f801682230b0c00b410facf2005a082d5f7002d0186372806081ff06d400b40fb8f22005a07bc9ad002d03ae17b801681af0bc400b40d38b1e005a068c8dd002d00fe01f8016819f1f0400b40cd858a005a065c325002d0316af8801681770ee400b40b9851e005a058d1d7002d0276a3e8016811f4e6c00b40839182005a03fc6e5023101e6326801680e71b5400b40638d5a005a02cc6ab002d013e372835480870d2400b4037a3ae00463bd916b0086053c00884251416013c01b40438ef610940088058806f0044505801700e6010c03c91b7000605ec03f88710f9a2c743bd88ff080e2c1c0c58063163204d401b407f8022282c0b3837f1662062c596407980222c6a039c01101ed016603f80f6809f2c6c2db80f680971ca434a81568033032c00c8a42806b3e7c7f081d91ded0046008916b05f61dec21380170652062c2108003006a2fd45c1813500960544039928d02920a445fe82571f2e1bc47ca404b831645ac5fa8003026a005c06b8a3d06521dec2038bf706fe05ec43887cd006f06640f040358ef6109c00180bf002245ac17d8017065206fc0c5928d0bee06ec1ac83810de23c3a008c77b0842109c8b5928d0006012c01a8bf918422e240088c06806b4a343bd84210096109c8b58017006e00d40018017011e00443c380d080971dec213800322d610842038017009e0274058808304ae01e41be94cb08be0cfc02580bf0086035a025c0170d860c343fb8847006e012c25387870172016408740b1806a005a04ed28d011f1e1c07540838ef6109c001916b080e095c03c86ed195901e636188891116211c3cb81c7006d012e28684f280871e1c00b40378f0e035a01ac7870209007e9db8248802f00dc0e58035003e1dec00b8421171a473459180430b1a02ec3bb916b02864a3435d807918e6318c0088c8c802f005c00f80cf17ad005e01a877b080e1d4c02180bb002e09d41af92db1491005e01b80bb0086005c5c680b11819005e01a8037078a010c05d88ab1646005c03d401f806a1d4c021858d017600dc3bd818b080e16048b592e92cc618f400f88ff06ba0e7c29294d101064b940b9804b07d60622025c1810095020e01a818b003e23fc05d80430b6e01ea00fc0350316303401b8b8d0176010c058803522d61dec2038043006e2ffc5da91cd164629240bd801e80df023c3bd404b8e0e0f2c3339122806b30e40b4876f006a598c2c080530bed00de00180370bae012c030815300d300ac10b89ca8097175c3bd91b703160e4c03d403b87ea05f201bc037154e00d48b5958f251a04fca179405204d00de553803b018a00d401d80bb031e10bc01b404398320c3c60c8043006a08f406683d90ef5010e5da8069181a034c55380bb00863064025838900d2034c0a7808300de308a021c03500960e240698a3118321d5403480bb086a05b404e85c122221604944823902524a0c098836701761d2439b81351f5e3eb47d88d1b08c6154423387610eb635fc4528821118e202c8fb92bb1b9218e4961839505520aac0bf89ef008501be03d806f09d1034e034807b022200d460c806900f60444069916b085e491c0c7804b01762ffc07f8bef1646386c350822a81a702ec03480fb00f501a660c80690095025e92381fd0e7501a61c48155017601a404b8627009e08741528b6114920fdcad4901e812f0e24034893b0ef656940f890e680d30e2404b404b80d230645c6875500960d343bd404b817630e43c1804b184501a660c8c0d079a2e340348137187200d42e0911117fe034c071c3690479034e05d8bb5260608f41af836d06d605bc0ff81a080d3148c0a78c2311562c8c05d8069048e2ed2021c27b0085033e2eb818e818b175c8db8034818306f43e540a18af60266029873e812f055401a408d827a286a03cc78718322ffc6068c310b5e025a009c0a100261dec0604013802602343be81590142000c03c809906d21df461380c50006293410e8de10b7a40d400483b9180606dc8e0408d8ef600d203fcb230f0e2c72009c013248200d2009c0a10efa004c03f877d018a57dc5b282b715da309c36b8003149a08746f080b7023a16f480e925d02ee0dc43d880cf0d560a72009c77d2bee2bb436b86e505f6000c1c49227185e02345dc82a316ca)) (q (ReplayFast.packedGroup 6 0x34c018801502be0034016821d0006008450c94ed261656b44549457031900ce00a80b6803b005405b800d005a087401980c30fae0072019c033006b0da4005403380620034016821d047a04340ca935129920ad4123853b031900b601883112c7e0c3c00a80b7006200349db8033002a0c44a4a87a7004623fc1b49499074602f4029813d02be01ac1d6826d030e00b40654033801a0c44b658098805b01fc3c096cc8043003400180211d362444023810707a6035a010c2ff002b0054016800d004600843d3950b0092094c026873e80430c4400ac00d00621f5c0168003043a002ca6b8369047a084c43a8021002a14ec1a54031801a0002016c02d07ca0034000800b11fe0f4c0178031025a007a018c00d0002087400180b500260222017c0e3001500b6188802d001a000401183d31a3e014c9f4402d856a002a013c0110259008e0378000803b14fc0d7401b8f5214fc09140198006011c09680cd0176020200bc0ed003200cc00b801d00f6006c064806300461d5c082802d00e6020c090401b80362904064837b1402009c51d91f10f2a22f49678a1a805b006401180031416106c00d802700021cbc0bb87d50182297200dc30f0035008e00c8033061e009c0118a40804f007451f4023802e007403d80271402286c39482b106f60064397851f147647c4381886b07ca21548c08a230082008a013c017003a03241bd830f039628fc5208a3b23e2047c3ca8a45117a00ec3dd402381a2291a00ec019002e0444019401b94861e0c00cc0170162293200bc057003201ea007c781025d001e0018757115209d48de4005800a002c0038369068e003c9e7873e801f0014005800706d2044c1b8800f00060144187931e801f002c002800727ce58fc07e8215001e0a4ca609359043e00f2007c283069d001e00593e72c7e03f492e929d2b26013cb5a83a3298202c400681e5011a0ebc095400583d203f41cb82d529fd00060038005000201b4007856d0e7d0016003800104de0014003800102ca504400d8003002e07748938a72802f00140009411000e05948938df8800b002c0008005000e0594a7f907d0ef6005c15b82b1141603fc19c80ef0f02282200bd53f02610016002877b000e00040b294ff2822003c00d80670016007400181dd0ef63af477b8efb005e056c787848f0de203ec4f9817507124892000c0230002000c00b830500ba1dec02240238006006c000802700ba097c0118007034a190415640239cae076c74f4017800e000c000805d01ea0f944ad800a8003001c01880010036001c0018017034e06ac0114017801e15b4003801700090006003800f0ada00140008017805a072403080170e89008e05785a700c9000601b80070f4e542c000800f0036009c00285d7000601c405780f90b4e07bc8998bbb00ca04ec01781a9142e0b1c0118fab1d9a3efc16d848f01ca01dc01a82852431008e16380f90bae076478082db00463bdc03bc32105c254ba038c037000e006c00181a50206019675e81d91e39011600380f500c202cc07980b6806f001c018c0f50fa5008e142816103b23c3c24780f10f4204d4912400f801e00dc005400f800e1e9c01380050006003c2f680650af603d416880c9142d003e00d8027000e008c0078045282200c2007d0c50036001c01380231d620214a8580050bae0724030874502220dec08f8079001e18f485c9627026651940878286808b006c01380070006008c7e0803103b2190478840238f4e542c00181ef04be05941c7401b800e001400d80c91ff217b4011873e8037006c003825303ed00b601b81b900f500a639f80a10391007600e9315056e04c2013c7570eaa04946a7401980220182003c311000b002c0388029000a009c199802900e25044003825f043a006405281b2803300a40388005004e0ccc00c402786d20bf40934019843a1ea4002808f148500160148071000e097c10e9411004e148402284cd148600142ed4007843a009c00180190052087400180df005a01c417e8027015212f410e800301be00a401683a1074e4c540388289282214840d885250a6614e4172809300fa01dc266808709be038412d84fd000e080c07480bf1639001e814860f000d01de0138004805b08740148071066600b403b8029012a1c6c047c071004e00a419980a9043a5044047409580e2009c03b8029066602a410e94110a42023e9e384cc80ef009c10e80030033006407340718eae009c31689791a9d00a60058037025a000c10e80270052023c02c810101461d5c04a8247262a031c0cd80d91566036c05b807700e102560018101014600dc21c8129063e03da014c0a902720bca013c2e3043a12cc3aa80270d0619ec00180a302022acc07b80ab0129009e01381170b4604542568008804f009c25c8029012e0dac11e4097a82212cc0a59159012d02d60018047816a2bc2021c11b042608dc023887501b9007e1e983d700c60ac43ab825f01721a0c02180d9296e495403b809d023a03ac00f404380860464062809d22c504c6089963d254903a651e820317f100562038015282203a206bc1c110bd00861e9875704be008205cc2b10eae035c05c81b681e7018c3ab810501b102d62418a92814f053405a40a3839a07e400140879dca067476c4051a1323eac0ef8f008017014400580a3043a) (q (ReplayFast.packedGroup 4 0x2c00080150006003c018800307a6057c00a800907b2001a004c311000200c400183d308ae03dc00a81290fae097c1ec801100122862008c0010062115c00a80cf013a03dc048810d227a064c30b92450c7a16ac00d809a800700c43eb80030622000400a801925a244f489c8075204e011c01c80f30026004200cc0030062000400a8019016e007c00e804680330c44001803100020064082929d007e49540238031002a00767b1918a803300c43eb8003002a057c009887f0116097c05680750389004600180310fae0c440008015237a011c13f801100b2035407b8018802300c400a91bd0006042404f8ad1237e2b7a007c105087100160588001803a0014010800f0022008c000963f0621008e2eb8153035a272a010c005003a005496880690215003e2eb8023238e0092002c005003a008c2eb8025001e085c015400f803a001401185d713960092002c01d0042003400a800102ee009c00e85ed04020044187800507ca01540538029001e000c00a812f00963042002c05b00ea014c00e830f00024edc00a811302ee1e9c1008011005a00140b88141001d00b6008804902be091414180a6804f10f400e40218bee160400ec12d0022002a00ac02d0016009c0168035002a0024018800b0eae003401793b70085005600e80330016) (ReplayFast.packedGroup 0 0x2e000c00680050001000e029805e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31364 : (runProg 6 (evenMask 217) (s31364,get4 s31364 0) p31364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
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
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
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
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h47 h64 h78 h90 h96 h104 h106 h111 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31364 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3548,Z7401,(R u1 Z8 1)⟩,⟨Z758,(R (R (R Z4755 u32 32) u78 78) u96 96),Z758,Z758⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5606 u32 32) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6612,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3784,(R (R Z7670 u47 47) u111 111),(R u68 Z174 68)⟩,⟨(R u4 Z984 4),(R (R Z4908 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),Z5821,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),Z6802,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z387,(R (R Z4138 u32 32) u96 96),Z387,Z387⟩,⟨Z1135,Z5189,Z1135,Z1135⟩,⟨(R (R Z2027 u104 104) u111 111),Z6134,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z2910 u104 104) u128 128),(R (R Z6998 u47 47) u111 111),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z615,(R (R Z4452 u32 32) u96 96),Z615,Z615⟩,⟨Z1309,(R (R Z5431 u32 32) u96 96),Z1309,Z1309⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6370,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R u64 Z3266 64),(R (R Z7185 u47 47) u111 111),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,Z7453,(R u65 Z30 65)⟩,⟨(R Z809 u96 96),(R (R Z4797 u78 78) u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1592,(R (R Z5633 u32 32) u96 96),Z1592,Z1592⟩,⟨(R Z2610 u122 122),(R Z6666 u104 104),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z249,Z3830,(R (R (R Z7756 u47 47) u104 104) u111 111),Z249⟩,⟨(R u53 Z1027 53),(R (R Z4983 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1871,Z5966,Z1871,Z1871⟩,⟨(R u53 Z2761 53),Z6854,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z452,(R (R (R Z4261 u32 32) u90 90) u96 96),Z452,Z452⟩,⟨Z1164,(R (R Z5242 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6210 u104 104),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2943 121),Z7056,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z655,Z4491,Z655,Z655⟩,⟨Z1373,Z5501,Z1373,Z1373⟩,⟨(R Z2342 u111 111),(R Z6426 u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3355,(R Z7242 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3682,(R (R Z7509 u47 47) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨Z897,(R (R (R Z4830 u32 32) u78 78) u96 96),Z897,Z897⟩,⟨(R u65 Z1689 65),Z5657,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,(R (R Z6728 u47 47) u111 111),Z2669,Z2669⟩⟩,⟨⟨Z302,Z3880,(R (R Z7827 u47 47) u111 111),Z302⟩,⟨Z1082,Z5035,Z1082,Z1082⟩,⟨Z1929,Z6036,Z1929,Z1929⟩,⟨(R u53 Z2809 53),Z6902,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z538,Z4352,Z538,Z538⟩,⟨(R Z1207 u32 32),Z5297,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2177 106),Z6258,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7098,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨Z671,Z4618,Z671,Z671⟩,⟨(R u124 Z1430 124),Z5535,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u106 Z2375 106),Z6494,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3427,(R (R Z7284 u47 47) u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3729,Z7601,(R u4 Z158 4)⟩,⟨Z952,(R Z4853 u78 78),Z952,Z952⟩,⟨Z1773,Z5732,Z1773,Z1773⟩,⟨Z2715,Z6775,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1116,(R (R Z5119 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z1971 u104 104),Z6082,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2847 117),(R Z6940 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4434 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2224,Z6318,Z2224,Z2224⟩,⟨(R u64 Z3174 64),(R (R Z7142 u47 47) u111 111),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R Z728 u47 47),Z4694,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1498,Z5583,Z1498,Z1498⟩,⟨Z2469,Z6550,Z2469,Z2469⟩,⟨Z3501,(R (R Z7340 u47 47) u111 111),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R (R Z7420 u47 47) u111 111),(R u1 Z12 1)⟩,⟨(R Z779 u32 32),(R Z4767 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1564,(R (R Z5619 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2560,Z6634,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z202 65),Z3791,Z7683,(R u65 Z202 65)⟩,⟨(R u4 Z990 4),Z4933,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),Z5839,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2748 117),Z6819,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4167,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1143,Z5215,Z1143,Z1143⟩,⟨Z2033,Z6150,Z2033,Z2033⟩,⟨(R u57 Z2918 57),(R (R Z7013 u47 47) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z640,(R (R Z4456 u32 32) u96 96),Z640,Z640⟩,⟨Z1341,(R (R Z5436 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u124 Z2285 124),Z6386,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u64 (R Z3285 u60 60) 64),(R Z7196 u104 104),(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R (R Z7465 u47 47) u111 111),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R Z4805 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1596,(R (R Z5638 u32 32) u96 96),Z1596,Z1596⟩,⟨Z2634,Z6682,Z2634,Z2634⟩⟩,⟨⟨Z264,Z3840,Z7772,Z264⟩,⟨(R u53 Z1041 53),(R (R Z4989 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1900 117),Z5986,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2781 117),(R Z6863 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4278 u90 90),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1174,Z5247,Z1174,Z1174⟩,⟨(R u121 Z2121 121),(R (R Z6222 u47 47) u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2953 57),(R (R Z7065 u47 47) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z659,Z4526,Z659,Z659⟩,⟨(R Z1389 u123 123),(R (R Z5510 u32 32) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2347 u111 111),(R (R Z6440 u47 47) u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3376,(R Z7251 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3689,Z7524,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z914 u90 90),(R (R (R Z4834 u32 32) u78 78) u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u65 Z1703 65),Z5683,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2693,Z6738,Z2693,Z2693⟩⟩,⟨⟨Z315,Z3884,(R Z7838 u104 104),Z315⟩,⟨Z1093,(R (R Z5060 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨(R u53 Z2819 53),(R Z6911 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z544,(R (R Z4370 u32 32) u96 96),Z544,Z544⟩,⟨Z1212,Z5306,Z1212,Z1212⟩,⟨(R (R u106 Z2186 106) u122 122),Z6278,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7114,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z678,Z4628,Z678,Z678⟩,⟨Z1470,Z5555,Z1470,Z1470⟩,⟨(R u106 Z2380 106),Z6508,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3462,Z7295,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3735,(R Z7619 u104 104),(R u68 Z162 68)⟩,⟨Z961,(R Z4881 u78 78),Z961,Z961⟩,⟨Z1797,Z5746,Z1797,Z1797⟩,⟨(R u53 Z2728 53),Z6782,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4023 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1120,(R (R Z5123 u32 32) u96 96),Z1120,Z1120⟩,⟨Z1975,(R (R Z6090 u47 47) u111 111),Z1975,Z1975⟩,⟨(R u64 Z2873 64),Z6946,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4440 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 Z1274 121),(R Z5356 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2240 u111 111) u123 123),Z6334,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R (R Z3206 u122 122) u128 128),(R Z7152 u104 104),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z734,Z4706,Z734,Z734⟩,⟨Z1506,(R (R Z5591 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u64 Z2473 64),Z6556,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3528,(R (R Z7359 u47 47) u111 111),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,Z7430,(R u65 Z20 65)⟩,⟨(R Z783 u32 32),(R Z4775 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1568,(R (R Z5624 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2583,(R (R Z6644 u47 47) u111 111),Z2583,Z2583⟩⟩,⟨⟨(R u65 Z212 65),Z3803,(R (R Z7694 u47 47) u111 111),(R u65 Z212 65)⟩,⟨(R u68 Z1006 68),(R (R Z4966 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),Z5848,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,Z6827,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4202 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1153,Z5233,Z1153,Z1153⟩,⟨Z2044,Z6170,Z2044,Z2044⟩,⟨(R u57 Z2926 57),(R (R Z7028 u47 47) u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4464 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1355,(R (R Z5442 u32 32) u96 96),Z1355,Z1355⟩,⟨(R Z2316 u47 47),Z6406,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3325,Z7200,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,Z7479,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z851 65),(R Z4812 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1600 u96 96),(R (R Z5643 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2649,Z6694,Z2649,Z2649⟩⟩,⟨⟨Z277,Z3868,(R Z7797 u104 104),Z277⟩,⟨(R u117 Z1058 117),Z4995,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),(R Z6006 u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2785 117),(R (R Z6875 u47 47) u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z503,(R Z4296 u90 90),Z503,Z503⟩,⟨Z1179,Z5261,Z1179,Z1179⟩,⟨(R u121 Z2128 121),Z6236,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3012 57),Z7073,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z663,Z4548,Z663,Z663⟩,⟨(R Z1393 u123 123),(R (R Z5515 u32 32) u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2352,Z6454,Z2352,Z2352⟩,⟨Z3390,Z7261,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3694,(R (R Z7561 u47 47) u111 111),(R u4 Z144 4)⟩,⟨Z924,(R Z4841 u78 78),Z924,Z924⟩,⟨(R Z1736 u42 42),Z5691,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2699,(R (R Z6745 u47 47) u111 111),Z2699,Z2699⟩⟩,⟨⟨Z327,Z3892,Z327,Z327⟩,⟨Z1100,(R (R Z5089 u32 32) u96 96),Z1100,Z1100⟩,⟨Z1946,Z6054,Z1946,Z1946⟩,⟨(R u117 Z2833 117),Z6920,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4421 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1224,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1224,Z1224⟩,⟨Z2191,Z6286,Z2191,Z2191⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7122 u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z708,Z4656,Z708,Z708⟩,⟨Z1474,Z5562,Z1474,Z1474⟩,⟨Z2388,(R (R Z6522 u47 47) u111 111),Z2388,Z2388⟩,⟨Z3470,(R Z7301 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3741,Z7633,(R u68 Z166 68)⟩,⟨Z968,(R Z4887 u78 78),Z968,Z968⟩,⟨Z1805,Z5797,Z1805,Z1805⟩,⟨(R u53 Z2735 53),Z6786,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4044 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1124,Z5131,Z1124,Z1124⟩,⟨(R Z1998 u47 47),Z6106,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u64 Z2879 64),Z6967,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4444 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u121 Z1280 121),(R Z5393 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6342,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u64 Z3216 64),(R Z7161 u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z743,Z4719,Z743,Z743⟩,⟨Z1510,(R (R Z5596 u32 32) u96 96),Z1510,Z1510⟩,⟨(R (R Z2502 u104 104) u111 111),Z6562,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3534,(R Z7384 u104 104),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3586,(R (R Z7441 u47 47) u111 111),(R u65 Z24 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4780 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1572,(R (R Z5628 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2602,(R Z6658 u104 104),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z219 65),Z3809,(R (R Z7738 u47 47) u111 111),(R u65 Z219 65)⟩,⟨(R u68 Z1013 68),Z4978,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),Z5903,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),(R (R Z6845 u47 47) u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4226,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1158,(R (R Z5238 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2055,Z6196,Z2055,Z2055⟩,⟨(R u121 Z2939 121),Z7042,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4468 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1368,Z5476,Z1368,Z1368⟩,⟨(R Z2321 u47 47),Z6416,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3341,(R (R Z7224 u47 47) u111 111),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3675,Z7492,(R u68 (R u65 Z64 65) 68)⟩,⟨Z879,(R Z4825 u78 78),Z879,Z879⟩,⟨(R Z1604 u96 96),(R (R Z5649 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2663 u123 123),Z6717,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z289,Z3876,(R (R Z7809 u47 47) u111 111),Z289⟩,⟨(R u117 Z1065 117),Z5028,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1917 117),Z6022,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2789 117),(R Z6895 u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z515,Z4328,Z515,Z515⟩,⟨Z1186,Z5290,Z1186,Z1186⟩,⟨(R u106 Z2167 106),Z6246,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u124 Z3098 124),(R (R Z7079 u47 47) u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z667,Z4598,Z667,Z667⟩,⟨(R Z1415 u32 32),(R (R Z5520 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2362,Z6474,Z2362,Z2362⟩,⟨Z3418,(R Z7272 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3722,(R Z7582 u104 104),(R u4 Z152 4)⟩,⟨Z938,(R Z4847 u78 78),Z938,Z938⟩,⟨(R u106 Z1752 106),Z5718,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u124 Z2706 124),Z6764,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z332,(R (R Z3986 u78 78) u90 90),Z332,Z332⟩,⟨Z1105,Z5108,Z1105,Z1105⟩,⟨Z1950,Z6064,Z1950,Z1950⟩,⟨(R u117 Z2843 117),(R (R Z6929 u47 47) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4425 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1232 u96 96),(R (R (R Z5344 u32 32) u90 90) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2210 u47 47),Z6306,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3158,Z7133,Z3158,Z3158⟩⟩,⟨⟨Z716,Z4660,Z716,Z716⟩,⟨Z1485,Z5570,Z1485,Z1485⟩,⟨Z2465,Z6542,Z2465,Z2465⟩,⟨Z3475,(R Z7326 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3778,(R (R Z7649 u47 47) u111 111),(R u68 Z170 68)⟩,⟨(R u4 Z976 4),(R Z4896 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,Z5810,Z1815,Z1815⟩,⟨(R u117 Z2739 117),(R (R Z6790 u47 47) u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4107,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1128,Z5147,Z1128,Z1128⟩,⟨Z2022,Z6118,Z2022,Z2022⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z6986 u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z602,(R (R Z4448 u32 32) u96 96),Z602,Z602⟩,⟨Z1300,(R Z5414 u90 90),Z1300,Z1300⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6362,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R (R Z3259 u123 123) u128 128),Z7176,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R Z754 u111 111),(R Z4744 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1520,(R (R Z5601 u32 32) u96 96),Z1520,Z1520⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R Z6592 u47 47) u111 111),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3543,(R (R Z7392 u47 47) u111 111),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3550,Z7402,(R u1 Z9 1)⟩,⟨Z762,(R Z4756 u78 78),Z762,Z762⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5607 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6614,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3786,(R Z7674 u104 104),(R u1 Z176 1)⟩,⟨(R u4 Z986 4),Z4913,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),Z5824,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),(R (R Z6803 u47 47) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4139 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1137,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1137,Z1137⟩,⟨(R (R Z2028 u104 104) u111 111),Z6136,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R (R Z2911 u104 104) u128 128),Z7005,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z637,(R (R Z4453 u32 32) u96 96),Z637,Z637⟩,⟨Z1310,(R (R Z5432 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u106 Z2281 106),Z6374,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u64 Z3267 64),Z7190,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z7457,(R u65 Z31 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4800 u32 32) u78 78) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1593,(R (R Z5634 u32 32) u96 96),Z1593,Z1593⟩,⟨(R Z2611 u122 122),Z6674,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z250,Z3833,Z7759,Z250⟩,⟨(R u53 Z1032 53),(R (R Z4984 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),Z5970,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),(R Z6857 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z461,(R (R (R Z4262 u32 32) u90 90) u96 96),Z461,Z461⟩,⟨Z1165,(R (R Z5243 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6212 u104 104),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2944 121),Z7058,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z656,Z4499,Z656,Z656⟩,⟨Z1375,Z5504,Z1375,Z1375⟩,⟨(R Z2344 u111 111),(R Z6428 u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3357,Z7243,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3683,Z7513,(R u4 (R u1 Z91 1) 4)⟩,⟨Z903,(R (R (R Z4831 u32 32) u78 78) u96 96),Z903,Z903⟩,⟨(R u65 Z1692 65),Z5659,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2672,Z6732,Z2672,Z2672⟩⟩,⟨⟨Z303,Z3881,(R Z7833 u104 104),Z303⟩,⟨Z1087,Z5040,Z1087,Z1087⟩,⟨Z1931,Z6038,Z1931,Z1931⟩,⟨(R u53 Z2810 53),Z6905,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z540,Z4355,Z540,Z540⟩,⟨(R Z1208 u32 32),Z5302,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2180 106),Z6266,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z7101 u104 104),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨Z672,Z4620,Z672,Z672⟩,⟨(R (R Z1441 u90 90) u96 96),Z5538,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2376,Z6496,Z2376,Z2376⟩,⟨Z3451,(R (R Z7287 u47 47) u111 111),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3730,(R (R Z7609 u47 47) u111 111),(R u68 Z159 68)⟩,⟨Z954,(R Z4854 u78 78),Z954,Z954⟩,⟨Z1776,Z5734,Z1776,Z1776⟩,⟨(R u53 Z2722 53),(R (R Z6776 u47 47) u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4004 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1117,(R (R Z5120 u32 32) u96 96),Z1117,Z1117⟩,⟨(R Z1972 u104 104),Z6084,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2848 117),Z6942,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4436 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6322,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3183,Z7143,Z3183,Z3183⟩⟩,⟨⟨(R Z729 u47 47),Z4695,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1499,(R (R Z5587 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u64 Z2470 64),Z6552,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3503,Z7341,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3574,Z7423,(R u1 Z13 1)⟩,⟨Z780,(R (R (R Z4771 u32 32) u78 78) u96 96),Z780,Z780⟩,⟨Z1565,(R (R Z5620 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2576,Z6636,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z206 65),Z3792,(R (R Z7685 u47 47) u111 111),(R u65 Z206 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),Z5841,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2749 117),(R Z6823 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4175,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1146,(R (R Z5222 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2036,Z6154,Z2036,Z2036⟩,⟨(R u57 Z2920 57),(R (R Z7019 u47 47) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z641,(R (R Z4461 u32 32) u96 96),Z641,Z641⟩,⟨Z1346,(R (R Z5438 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u124 Z2287 124),(R (R Z6390 u47 47) u111 111),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u64 (R (R Z3290 u32 32) u60 60) 64),Z7197,(R u64 (R (R Z3290 u32 32) u60 60) 64),(R u64 (R (R Z3290 u32 32) u60 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R (R Z7471 u47 47) u111 111),Z35⟩,⟨(R u65 Z843 65),(R Z4806 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1597,(R (R Z5639 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2635,(R (R Z6689 u47 47) u111 111),Z2635,Z2635⟩⟩,⟨⟨Z270,Z3854,(R (R Z7779 u47 47) u111 111),Z270⟩,⟨(R u53 Z1043 53),(R (R Z4990 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),Z5990,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2782 117),(R Z6870 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4282 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1176,Z5251,Z1176,Z1176⟩,⟨(R u121 Z2123 121),(R (R Z6224 u47 47) u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2955 57),Z7070,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z660,Z4528,Z660,Z660⟩,⟨(R Z1390 u123 123),(R (R Z5512 u32 32) u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2348,Z6442,Z2348,Z2348⟩,⟨Z3382,(R (R Z7254 u47 47) u111 111),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3690,(R Z7525 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z915 u90 90),(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1706,Z5685,Z1706,Z1706⟩,⟨(R u124 Z2694 124),Z6739,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z316,Z3885,(R (R (R Z7840 u47 47) u104 104) u111 111),Z316⟩,⟨Z1095,Z5069,Z1095,Z1095⟩,⟨Z1939,Z6048,Z1939,Z1939⟩,⟨(R u53 Z2820 53),Z6913,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z545,(R (R Z4372 u32 32) u96 96),Z545,Z545⟩,⟨Z1215,Z5308,Z1215,Z1215⟩,⟨(R (R u106 Z2187 106) u122 122),Z6280,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7115 u47 47) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z705,Z4650,Z705,Z705⟩,⟨Z1471,Z5557,Z1471,Z1471⟩,⟨Z2382,(R Z6510 u104 104),Z2382,Z2382⟩,⟨Z3465,Z7296,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3737,(R (R (R Z7620 u47 47) u104 104) u111 111),(R u68 Z163 68)⟩,⟨Z964,(R Z4882 u78 78),Z964,Z964⟩,⟨Z1799,Z5748,Z1799,Z1799⟩,⟨(R u53 Z2729 53),Z6783,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4024 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1121,(R (R Z5125 u32 32) u96 96),Z1121,Z1121⟩,⟨(R Z1976 u104 104),(R (R Z6092 u47 47) u111 111),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u64 Z2876 64),Z6950,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4441 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 Z1276 121),(R Z5366 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6336,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R (R Z3207 u122 122) u128 128),(R (R Z7155 u47 47) u111 111),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z736,Z4708,Z736,Z736⟩,⟨Z1507,(R (R Z5592 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u64 Z2474 64),(R (R Z6557 u47 47) u111 111),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3530,(R (R Z7367 u47 47) u111 111),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R (R Z7431 u47 47) u111 111),(R u65 Z21 65)⟩,⟨(R Z784 u32 32),(R Z4776 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1569,(R (R Z5625 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2585,Z6646,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z213 65),Z3805,(R Z7719 u104 104),(R u65 Z213 65)⟩,⟨(R u68 Z1008 68),Z4972,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),Z5849,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),Z6839,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4204 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1154,Z5234,Z1154,Z1154⟩,⟨Z2052,Z6174,Z2052,Z2052⟩,⟨(R u57 Z2927 57),(R (R Z7031 u47 47) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4465 u32 32) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1363,Z5457,Z1363,Z1363⟩,⟨(R Z2318 u47 47),Z6410,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3331,(R (R Z7212 u47 47) u111 111),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3671,(R (R Z7480 u47 47) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨Z859,(R (R (R Z4813 u32 32) u78 78) u96 96),Z859,Z859⟩,⟨(R Z1601 u96 96),(R (R Z5645 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2658,(R (R Z6702 u47 47) u111 111),Z2658,Z2658⟩⟩,⟨⟨(R Z279 u78 78),Z3873,(R (R Z7800 u47 47) u111 111),(R Z279 u78 78)⟩,⟨(R u117 Z1059 117),Z5000,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1911 117),Z6010,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2786 117),(R (R Z6878 u47 47) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z506,(R (R Z4318 u32 32) u96 96),Z506,Z506⟩,⟨Z1180,Z5263,Z1180,Z1180⟩,⟨(R u106 Z2163 106),Z6238,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3013 57),(R Z7076 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z664,Z4550,Z664,Z664⟩,⟨Z1394,(R (R Z5516 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2356,Z6458,Z2356,Z2356⟩,⟨Z3413,(R (R Z7262 u47 47) u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3696,(R Z7572 u104 104),(R u4 Z145 4)⟩,⟨Z926,(R Z4842 u78 78),Z926,Z926⟩,⟨(R u106 Z1743 106),Z5692,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u124 Z2700 124),Z6749,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z328,(R (R Z3923 u32 32) u96 96),Z328,Z328⟩,⟨Z1101,Z5101,Z1101,Z1101⟩,⟨Z1947,Z6058,Z1947,Z1947⟩,⟨(R u117 Z2834 117),Z6923,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4422 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1229 u96 96),(R (R (R Z5340 u32 32) u90 90) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2193,Z6294,Z2193,Z2193⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7123,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z710,Z4657,Z710,Z710⟩,⟨Z1476,Z5564,Z1476,Z1476⟩,⟨(R u106 Z2391 106),Z6534,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3471,Z7303,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,(R Z7637 u104 104),(R u68 Z167 68)⟩,⟨Z969,(R Z4888 u78 78),Z969,Z969⟩,⟨Z1808,Z5798,Z1808,Z1808⟩,⟨(R u53 Z2736 53),(R Z6787 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4047 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1125,Z5136,Z1125,Z1125⟩,⟨(R Z2001 u47 47),Z6108,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2882,(R (R Z6968 u47 47) u111 111),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4445 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1282 u90 90),(R Z5398 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2267 u60 60),Z6350,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u64 Z3220 64),(R (R Z7164 u47 47) u111 111),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z745,(R Z4736 u78 78),Z745,Z745⟩,⟨Z1517,(R (R Z5597 u32 32) u96 96),Z1517,Z1517⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z6578 u104 104),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3538,(R (R (R Z7385 u47 47) u104 104) u111 111),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3587,Z7444,(R u65 Z25 65)⟩,⟨(R Z806 u78 78),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1573,(R (R Z5630 u32 32) u96 96),Z1573,Z1573⟩,⟨(R Z2607 u122 122),(R (R (R Z6661 u47 47) u104 104) u111 111),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z225,Z3823,Z7744,Z225⟩,⟨(R u68 Z1015 68),(R (R Z4979 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),Z5927,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),Z6848,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4239,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1160,(R (R Z5239 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2056,Z6197,Z2056,Z2056⟩,⟨(R u121 Z2940 121),(R Z7047 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z651,Z4472,Z651,Z651⟩,⟨Z1369,Z5481,Z1369,Z1369⟩,⟨Z2328,Z6418,Z2328,Z2328⟩,⟨Z3351,Z7228,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3677,Z7502,(R u68 (R u65 Z65 65) 68)⟩,⟨Z882,(R (R (R Z4826 u32 32) u78 78) u96 96),Z882,Z882⟩,⟨Z1605,(R (R Z5652 u32 32) u96 96),Z1605,Z1605⟩,⟨(R Z2665 u123 123),Z6719,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z291,Z3877,(R (R Z7812 u47 47) u111 111),Z291⟩,⟨(R u117 Z1067 117),Z5029,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1919,Z6030,Z1919,Z1919⟩,⟨Z2806,Z6897,Z2806,Z2806⟩⟩,⟨⟨Z517,Z4336,Z517,Z517⟩,⟨(R Z1203 u32 32),Z5293,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2169 106),Z6250,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z7085,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z668,Z4607,Z668,Z668⟩,⟨(R (R Z1419 u32 32) u60 60),Z5521,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2363,Z6478,Z2363,Z2363⟩,⟨Z3422,(R (R Z7275 u47 47) u111 111),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3725,Z7588,(R u4 Z153 4)⟩,⟨Z940,(R Z4848 u78 78),Z940,Z940⟩,⟨(R u106 Z1755 106),Z5723,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u124 Z2707 124),Z6767,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z333,(R (R Z3988 u78 78) u90 90),Z333,Z333⟩,⟨Z1110,(R (R Z5115 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1959,Z6072,Z1959,Z1959⟩,⟨(R u117 Z2844 117),Z6932,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4426 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1233 u96 96),(R (R (R Z5345 u32 32) u90 90) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2212 u47 47),Z6310,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u64 Z3170 64),(R (R Z7134 u47 47) u111 111),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z717,Z4668,Z717,Z717⟩,⟨Z1495,Z5571,Z1495,Z1495⟩,⟨(R u64 Z2466 64),Z6544,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3486,Z7333,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3780,Z7656,(R u68 Z171 68)⟩,⟨(R u4 Z978 4),(R Z4899 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,Z5812,Z1816,Z1816⟩,⟨(R u117 Z2740 117),Z6794,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4122,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1129,Z5168,Z1129,Z1129⟩,⟨(R (R Z2024 u104 104) u111 111),Z6122,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2907 u128 128),(R (R Z6989 u47 47) u111 111),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z603,(R (R Z4449 u32 32) u96 96),Z603,Z603⟩,⟨Z1302,(R (R Z5418 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u124 Z2274 124),Z6364,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z7179,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩,⟨⟨(R Z755 u111 111),(R Z4749 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1535,(R (R Z5602 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2507,Z6594,Z2507,Z2507⟩,⟨Z3545,(R (R Z7395 u47 47) u111 111),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3563,Z7407,(R u1 Z10 1)⟩,⟨Z771,(R Z4761 u78 78),Z771,Z771⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5617 u32 32) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6618 u47 47) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3787,(R (R (R Z7675 u47 47) u104 104) u111 111),(R u1 Z180 1)⟩,⟨(R u4 Z987 4),Z4917,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),Z5833,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R Z6812 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4140 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1140,(R Z5202 u90 90),Z1140,Z1140⟩,⟨(R Z2029 u111 111),Z6142,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2916 57),(R (R Z7006 u47 47) u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z638,(R (R Z4454 u32 32) u96 96),Z638,Z638⟩,⟨Z1311,(R (R Z5434 u32 32) u96 96),Z1311,Z1311⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6378 u104 104),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u64 Z3272 64),Z7191,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R (R Z7458 u47 47) u111 111),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R Z4802 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1594,(R (R Z5636 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2622,(R (R Z6678 u47 47) u111 111),Z2622,Z2622⟩⟩,⟨⟨Z251,Z3835,(R (R Z7760 u47 47) u111 111),Z251⟩,⟨(R u53 Z1036 53),(R (R Z4986 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1879 53),Z5974,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),Z6859,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4264 u32 32) u90 90) u96 96),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1167,(R (R Z5245 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6214,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7062 u104 104),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z657,Z4510,Z657,Z657⟩,⟨Z1379,Z5505,Z1379,Z1379⟩,⟨(R Z2345 u111 111),Z6434,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3359,(R (R Z7245 u47 47) u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3684,(R Z7516 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z911 u90 90),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u65 Z1698 65),Z5661,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2673,Z6733,Z2673,Z2673⟩⟩,⟨⟨Z306,Z3882,(R (R (R Z7834 u47 47) u104 104) u111 111),Z306⟩,⟨Z1088,Z5043,Z1088,Z1088⟩,⟨Z1933,Z6042,Z1933,Z1933⟩,⟨(R u53 Z2817 53),Z6908,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z541,Z4364,Z541,Z541⟩,⟨Z1209,Z5303,Z1209,Z1209⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6270 u104 104),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),Z7108,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨Z676,Z4624,Z676,Z676⟩,⟨Z1447,Z5540,Z1447,Z1447⟩,⟨Z2377,Z6498,Z2377,Z2377⟩,⟨Z3456,(R (R Z7290 u47 47) u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3732,(R Z7612 u104 104),(R u68 Z160 68)⟩,⟨Z956,(R Z4855 u78 78),Z956,Z956⟩,⟨Z1779,Z5736,Z1779,Z1779⟩,⟨(R u53 Z2724 53),Z6779,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4008 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1118,(R (R Z5121 u32 32) u96 96),Z1118,Z1118⟩,⟨(R Z1973 u104 104),Z6086,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2859,(R (R Z6943 u47 47) u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4437 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u57 Z1244 57),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z6326 u104 104),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3204,(R Z7146 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z732,Z4696,Z732,Z732⟩,⟨Z1500,(R (R Z5589 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u64 Z2471 64),Z6553,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3505,Z7353,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z7424,(R u1 Z15 1)⟩,⟨(R Z781 u32 32),(R Z4772 u78 78),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1566,(R (R Z5621 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2581,Z6638,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z207 65),Z3799,Z7688,(R u65 Z207 65)⟩,⟨(R u68 Z1002 68),(R (R Z4953 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),Z5843,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z6825,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4183,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1150,Z5224,Z1150,Z1150⟩,⟨Z2038,(R (R Z6158 u47 47) u111 111),Z2038,Z2038⟩,⟨(R u57 Z2921 57),(R Z7023 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z644,(R (R Z4462 u32 32) u96 96),Z644,Z644⟩,⟨Z1347,(R (R Z5439 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2295,Z6394,Z2295,Z2295⟩,⟨Z3317,Z7198,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,(R Z7475 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z845 65),(R Z4808 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1598,(R (R Z5641 u32 32) u96 96),Z1598,Z1598⟩,⟨Z2639,(R (R Z6690 u47 47) u111 111),Z2639,Z2639⟩⟩,⟨⟨(R Z275 u78 78),Z3861,(R (R (R Z7784 u47 47) u104 104) u111 111),(R Z275 u78 78)⟩,⟨(R u117 Z1053 117),Z4991,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),Z5994,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2783 117),(R (R (R Z6871 u47 47) u104 104) u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z493,(R Z4286 u90 90),Z493,Z493⟩,⟨Z1177,Z5259,Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z6226,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3010 57),Z7071,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z661,Z4539,Z661,Z661⟩,⟨(R Z1391 u123 123),(R (R Z5513 u32 32) u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2350,Z6450,Z2350,Z2350⟩,⟨Z3385,Z7258,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3691,(R (R Z7528 u47 47) u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z916 u90 90),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1712,Z5687,Z1712,Z1712⟩,⟨(R u124 Z2697 124),(R Z6742 u104 104),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z317,Z3886,(R (R Z7843 u47 47) u111 111),Z317⟩,⟨Z1097,Z5072,Z1097,Z1097⟩,⟨Z1942,Z6050,Z1942,Z1942⟩,⟨(R u53 Z2821 53),(R (R Z6914 u47 47) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z546,Z4407,Z546,Z546⟩,⟨Z1218,Z5309,Z1218,Z1218⟩,⟨(R (R u106 Z2188 106) u122 122),(R (R Z6282 u47 47) u111 111),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7116,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z706,Z4652,Z706,Z706⟩,⟨Z1472,Z5558,Z1472,Z1472⟩,⟨(R u106 Z2385 106),(R Z6512 u104 104),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3467,Z7297,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3738,(R Z7621 u104 104),(R u68 Z164 68)⟩,⟨Z966,(R Z4883 u78 78),Z966,Z966⟩,⟨Z1802,Z5789,Z1802,Z1802⟩,⟨(R u53 Z2731 53),Z6784,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4035 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1122,(R (R Z5126 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1977,Z6094,Z1977,Z1977⟩,⟨(R u64 Z2877 64),Z6952,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4442 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u121 Z1277 121),(R Z5368 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,(R (R Z6338 u47 47) u111 111),Z2242,Z2242⟩,⟨(R Z3208 u128 128),(R Z7159 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z737,Z4714,Z737,Z737⟩,⟨Z1508,(R (R Z5593 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2493,(R (R Z6558 u47 47) u111 111),Z2493,Z2493⟩,⟨Z3531,(R Z7371 u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3583,Z7439,(R u65 Z22 65)⟩,⟨Z791,(R Z4777 u78 78),Z791,Z791⟩,⟨Z1570,(R (R Z5626 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2598,(R Z6654 u104 104),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z214 65),Z3806,(R (R (R Z7720 u47 47) u104 104) u111 111),(R u65 Z214 65)⟩,⟨(R u68 Z1010 68),Z4975,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z5859,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),Z6841,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4218,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1155,(R (R Z5235 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2053,Z6178,Z2053,Z2053⟩,⟨(R u57 Z2928 57),(R (R Z7034 u47 47) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4466 u32 32) u96 96),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1364,Z5463,Z1364,Z1364⟩,⟨(R Z2319 u47 47),Z6412,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3337,Z7215,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3672,(R (R Z7483 u47 47) u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨Z864,(R Z4819 u78 78),Z864,Z864⟩,⟨(R Z1602 u96 96),(R (R Z5646 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2660 u123 123),Z6713,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R Z280 u78 78),Z3874,(R Z7803 u104 104),(R Z280 u78 78)⟩,⟨(R u117 Z1062 117),Z5005,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1913 117),Z6014,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),Z6886,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z512,(R (R Z4319 u32 32) u96 96),Z512,Z512⟩,⟨Z1181,Z5266,Z1181,Z1181⟩,⟨(R u106 Z2164 106),Z6242,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3014 57),Z7077,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z665,Z4552,Z665,Z665⟩,⟨Z1396,(R (R Z5517 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2357,Z6466,Z2357,Z2357⟩,⟨Z3415,(R Z7266 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3719,Z7574,(R u4 Z146 4)⟩,⟨Z930,(R Z4843 u78 78),Z930,Z930⟩,⟨Z1744,Z5707,Z1744,Z1744⟩,⟨(R u124 Z2701 124),(R Z6758 u104 104),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z329,Z3959,Z329,Z329⟩,⟨Z1102,(R (R Z5102 u32 32) u96 96),Z1102,Z1102⟩,⟨Z1948,Z6060,Z1948,Z1948⟩,⟨(R u117 Z2835 117),(R Z6926 u104 104),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4423 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1230 u96 96),(R (R (R Z5341 u32 32) u90 90) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2198,Z6298,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7128,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z711,Z4658,Z711,Z711⟩,⟨Z1478,Z5565,Z1478,Z1478⟩,⟨(R Z2398 u78 78),Z6536,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3472,(R (R Z7304 u47 47) u111 111),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3763,(R Z7646 u104 104),(R u68 Z168 68)⟩,⟨Z970,(R Z4890 u78 78),Z970,Z970⟩,⟨Z1813,Z5800,Z1813,Z1813⟩,⟨(R u117 Z2737 117),Z6788,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4070 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1126,Z5141,Z1126,Z1126⟩,⟨(R Z2003 u47 47),Z6110,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2892,Z6978,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4446 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1296,(R Z5399 u90 90),Z1296,Z1296⟩,⟨(R (R Z2268 u42 42) u60 60),Z6354,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R Z3237 u47 47),(R (R Z7167 u47 47) u111 111),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z748,(R (R (R Z4738 u32 32) u78 78) u96 96),Z748,Z748⟩,⟨Z1518,(R (R Z5599 u32 32) u96 96),Z1518,Z1518⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6582,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3540,(R Z7386 u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,Z7449,(R u65 Z28 65)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R Z4787 u78 78) u90 90),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1590,(R (R Z5631 u32 32) u96 96),Z1590,Z1590⟩,⟨(R Z2608 u122 122),(R (R (R Z6662 u47 47) u104 104) u111 111),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z228,Z3827,(R (R Z7751 u47 47) u111 111),Z228⟩,⟨(R u68 Z1016 68),(R (R Z4980 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z5956,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),Z6852,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z436,Z4240,Z436,Z436⟩,⟨Z1161,(R (R Z5240 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2083,Z6206,Z2083,Z2083⟩,⟨(R u121 Z2941 121),(R (R Z7050 u47 47) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z653,Z4486,Z653,Z653⟩,⟨Z1370,Z5490,Z1370,Z1370⟩,⟨Z2330,Z6422,Z2330,Z2330⟩,⟨Z3352,(R Z7232 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3679,Z7503,Z88⟩,⟨Z885,(R (R (R Z4827 u32 32) u78 78) u96 96),Z885,Z885⟩,⟨(R u1 Z1663 1),Z5655,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,(R Z6725 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z295,Z3878,(R (R (R Z7820 u47 47) u104 104) u111 111),Z295⟩,⟨(R u117 Z1069 117),Z5032,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,Z6032,Z1924,Z1924⟩,⟨(R u53 Z2807 53),(R (R Z6898 u47 47) u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z525,Z4340,Z525,Z525⟩,⟨Z1205,Z5294,Z1205,Z1205⟩,⟨(R u106 Z2173 106),Z6254,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z7086,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z669,Z4608,Z669,Z669⟩,⟨(R (R Z1420 u32 32) u60 60),Z5525,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2364,(R (R Z6482 u47 47) u111 111),Z2364,Z2364⟩,⟨Z3424,(R Z7279 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3726,(R Z7591 u104 104),(R u4 Z155 4)⟩,⟨Z948,(R Z4851 u78 78),Z948,Z948⟩,⟨Z1761,Z5725,Z1761,Z1761⟩,⟨(R u124 Z2709 124),Z6769,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z334,(R (R (R Z3997 u32 32) u78 78) u96 96),Z334,Z334⟩,⟨Z1113,(R (R Z5116 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1968,Z6074,Z1968,Z1968⟩,⟨(R u117 Z2845 117),Z6934,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4428 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1234 u96 96),(R (R (R Z5346 u32 32) u90 90) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2215 u47 47),Z6312,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u64 Z3171 64),Z7137,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z719,Z4679,Z719,Z719⟩,⟨Z1496,Z5576,Z1496,Z1496⟩,⟨Z2467,(R Z6546 u104 104),Z2467,Z2467⟩,⟨Z3489,(R Z7337 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3782,(R (R Z7657 u47 47) u111 111),(R u68 Z172 68)⟩,⟨(R u4 Z980 4),(R Z4903 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,Z5813,Z1817,Z1817⟩,⟨(R u117 Z2741 117),Z6796,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4126 u90 90),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1131,Z5174,Z1131,Z1131⟩,⟨(R (R Z2025 u104 104) u111 111),Z6126,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2908 u104 104),Z6992,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z609,(R (R Z4450 u32 32) u96 96),Z609,Z609⟩,⟨Z1305,Z5424,Z1305,Z1305⟩,⟨(R u124 Z2278 124),Z6366,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7182 u104 104),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4750 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5603 u32 32) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6602,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3546,Z7399,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R (R Z7408 u47 47) u111 111),(R u1 Z11 1)⟩,⟨Z773,(R Z4766 u78 78),Z773,Z773⟩,⟨Z1553,(R (R Z5618 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6630 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3789,(R (R Z7682 u47 47) u111 111),(R u1 Z186 1)⟩,⟨(R u4 Z989 4),(R (R Z4924 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),Z5837,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),(R (R Z6815 u47 47) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4143,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1141,(R (R Z5209 u32 32) u96 96),Z1141,Z1141⟩,⟨Z2032,(R Z6146 u104 104),Z2032,Z2032⟩,⟨(R u57 Z2917 57),(R Z7010 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z639,(R (R Z4455 u32 32) u96 96),Z639,Z639⟩,⟨Z1313,(R (R Z5435 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6382,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨(R u64 Z3278 64),Z7193,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,Z7459,(R u65 Z33 65)⟩,⟨Z833,(R Z4804 u78 78),Z833,Z833⟩,⟨Z1595,(R (R Z5637 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2623,(R (R Z6680 u47 47) u111 111),Z2623,Z2623⟩⟩,⟨⟨Z258,Z3837,(R (R Z7763 u47 47) u111 111),Z258⟩,⟨(R u53 Z1038 53),(R (R Z4987 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1885 53),Z5978,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2780 117),(R (R Z6860 u47 47) u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4272 u90 90),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1172,(R (R Z5246 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6218,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2951 57),Z7064,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z658,Z4520,Z658,Z658⟩,⟨Z1384,(R (R Z5509 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2346,(R (R Z6438 u47 47) u111 111),Z2346,Z2346⟩,⟨Z3373,Z7248,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3686,Z7522,(R u68 (R u65 Z115 65) 68)⟩,⟨Z913,(R (R (R Z4833 u32 32) u78 78) u96 96),Z913,Z913⟩,⟨(R u65 Z1700 65),Z5680,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2692 u60 60),Z6736,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z310,Z3883,(R (R (R Z7837 u47 47) u104 104) u111 111),Z310⟩,⟨Z1090,Z5053,Z1090,Z1090⟩,⟨Z1935,Z6044,Z1935,Z1935⟩,⟨(R u53 Z2818 53),Z6910,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z543,Z4368,Z543,Z543⟩,⟨Z1211,Z5305,Z1211,Z1211⟩,⟨(R (R u106 Z2185 106) u122 122),Z6274,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3105,(R Z7112 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z677,Z4626,Z677,Z677⟩,⟨Z1469,Z5541,Z1469,Z1469⟩,⟨(R u106 Z2379 106),Z6506,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3458,Z7293,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3733,(R (R Z7615 u47 47) u111 111),(R u68 Z161 68)⟩,⟨Z958,(R Z4876 u78 78),Z958,Z958⟩,⟨Z1782,Z5745,Z1782,Z1782⟩,⟨(R u53 Z2725 53),Z6781,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4016 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1119,(R (R Z5122 u32 32) u96 96),Z1119,Z1119⟩,⟨(R Z1974 u104 104),Z6088,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2871,Z6944,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4438 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u57 Z1248 57),(R Z5352 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2239 u123 123),Z6330,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R Z3205 u122 122) u128 128),Z7148,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z733,Z4704,Z733,Z733⟩,⟨Z1505,(R (R Z5590 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2472,Z6554,Z2472,Z2472⟩,⟨Z3527,Z7358,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R Z7428 u104 104),(R u1 Z18 1)⟩,⟨(R Z782 u32 32),(R Z4773 u78 78),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1567,(R (R Z5623 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2582,(R (R Z6642 u47 47) u111 111),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z208 65),Z3801,(R Z7691 u104 104),(R u65 Z208 65)⟩,⟨(R u68 Z1004 68),Z4965,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z5845,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),(R (R Z6826 u47 47) u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4190 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1151,Z5228,Z1151,Z1151⟩,⟨Z2040,Z6162,Z2040,Z2040⟩,⟨(R u57 Z2922 57),(R (R (R Z7024 u47 47) u104 104) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z645,(R (R Z4463 u32 32) u96 96),Z645,Z645⟩,⟨Z1349,(R (R Z5441 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2300,Z6402,Z2300,Z2300⟩,⟨Z3323,(R (R Z7199 u47 47) u111 111),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3637,(R (R (R Z7476 u47 47) u104 104) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z849 65),(R Z4809 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1599,(R (R Z5642 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2646,(R (R Z6692 u47 47) u111 111),Z2646,Z2646⟩⟩,⟨⟨(R Z276 u78 78),Z3866,Z7792,(R Z276 u78 78)⟩,⟨(R u117 Z1056 117),Z4994,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),Z6002,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),(R Z6872 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z500,(R Z4290 u90 90),Z500,Z500⟩,⟨Z1178,Z5260,Z1178,Z1178⟩,⟨(R u121 Z2126 121),Z6234,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3011 57),Z7072,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z662,Z4540,Z662,Z662⟩,⟨(R Z1392 u123 123),(R (R Z5514 u32 32) u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2351,Z6453,Z2351,Z2351⟩,⟨Z3386,Z7260,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3692,Z7535,(R u4 Z143 4)⟩,⟨Z917,(R Z4838 u78 78),Z917,Z917⟩,⟨(R Z1734 u42 42),Z5689,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2698,Z6744,Z2698,Z2698⟩⟩,⟨⟨Z322,Z3889,(R (R Z7849 u47 47) u111 111),Z322⟩,⟨Z1098,(R (R (R Z5075 u32 32) u90 90) u96 96),Z1098,Z1098⟩,⟨Z1945,Z6052,Z1945,Z1945⟩,⟨(R u53 Z2822 53),Z6917,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4416,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1221,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1221,Z1221⟩,⟨Z2189,(R (R Z6284 u47 47) u111 111),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7119,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z707,Z4654,Z707,Z707⟩,⟨Z1473,Z5559,Z1473,Z1473⟩,⟨(R u106 Z2386 106),Z6518,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3469,Z7298,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3739,(R (R Z7627 u47 47) u111 111),(R u68 Z165 68)⟩,⟨Z967,(R Z4885 u78 78),Z967,Z967⟩,⟨Z1803,Z5794,Z1803,Z1803⟩,⟨(R u53 Z2732 53),Z6785,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4036 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1123,Z5127,Z1123,Z1123⟩,⟨Z1984,Z6102,Z1984,Z1984⟩,⟨Z2878,Z6957,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4443 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u121 Z1279 121),(R Z5372 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2264 u42 42),(R (R Z6340 u47 47) u111 111),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3211,(R (R (R Z7160 u47 47) u104 104) u111 111),Z3211,Z3211⟩⟩,⟨⟨Z739,Z4717,Z739,Z739⟩,⟨Z1509,(R (R Z5594 u32 32) u96 96),Z1509,Z1509⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R Z6560 u47 47) u111 111),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3533,(R Z7377 u104 104),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,Z7440,(R u65 Z23 65)⟩,⟨Z793,(R Z4779 u78 78),Z793,Z793⟩,⟨Z1571,(R (R Z5627 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2599,(R Z6656 u104 104),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z218 65),Z3808,(R (R Z7727 u47 47) u111 111),(R u65 Z218 65)⟩,⟨(R u68 Z1012 68),Z4977,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),Z5871,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),Z6844,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4222,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1156,(R (R Z5236 u32 32) u96 96),Z1156,Z1156⟩,⟨Z2054,Z6194,Z2054,Z2054⟩,⟨(R u57 Z2929 57),Z7038,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4467 u32 32) u96 96),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1367,Z5474,Z1367,Z1367⟩,⟨Z2320,Z6414,Z2320,Z2320⟩,⟨Z3339,(R Z7221 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3674,(R (R Z7486 u47 47) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨Z873,(R Z4824 u78 78),Z873,Z873⟩,⟨(R Z1603 u96 96),(R (R Z5648 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2661 u123 123),Z6716,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z281,Z3875,(R (R (R Z7805 u47 47) u104 104) u111 111),Z281⟩,⟨(R u117 Z1064 117),Z5008,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),(R (R Z6018 u47 47) u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2788 117),Z6889,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z514,(R (R Z4320 u32 32) u96 96),Z514,Z514⟩,⟨Z1182,Z5283,Z1182,Z1182⟩,⟨(R u106 Z2166 106),Z6245,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3015 57),Z7078,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z666,Z4596,Z666,Z666⟩,⟨Z1397,(R (R Z5519 u32 32) u96 96),Z1397,Z1397⟩,⟨Z2358,(R Z6470 u104 104),Z2358,Z2358⟩,⟨Z3417,(R (R Z7269 u47 47) u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3721,Z7579,(R u4 Z147 4)⟩,⟨Z935,(R Z4844 u78 78),Z935,Z935⟩,⟨(R u106 Z1749 106),Z5717,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u124 Z2703 124),(R (R Z6761 u47 47) u111 111),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z330,Z3970,Z330,Z330⟩,⟨Z1104,Z5107,Z1104,Z1104⟩,⟨Z1949,Z6062,Z1949,Z1949⟩,⟨(R u117 Z2836 117),Z6928,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4424 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1231,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1231,Z1231⟩,⟨Z2204,Z6302,Z2204,Z2204⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7131 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z713,Z4659,Z713,Z713⟩,⟨Z1479,Z5568,Z1479,Z1479⟩,⟨Z2454,Z6538,Z2454,Z2454⟩,⟨Z3473,Z7305,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3775,Z7648,(R u68 Z169 68)⟩,⟨(R u4 Z973 4),(R Z4894 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,Z5809,Z1814,Z1814⟩,⟨(R u117 Z2738 117),Z6789,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4072 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1127,Z5144,Z1127,Z1127⟩,⟨Z2016,Z6114,Z2016,Z2016⟩,⟨Z2898,(R (R Z6979 u47 47) u111 111),Z2898,Z2898⟩⟩,⟨⟨Z599,(R (R Z4447 u32 32) u96 96),Z599,Z599⟩,⟨Z1299,(R Z5401 u90 90),Z1299,Z1299⟩,⟨(R u106 Z2269 106),Z6358,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z7173,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4740 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1519,(R (R Z5600 u32 32) u96 96),Z1519,Z1519⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R Z6590 u47 47) u111 111),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3542,(R (R Z7389 u47 47) u111 111),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,(R (R Z7450 u47 47) u111 111),(R u65 Z29 65)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z4792 u78 78) u90 90),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1591,(R (R Z5632 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2609,(R (R (R Z6664 u47 47) u104 104) u111 111),Z2609,Z2609⟩⟩,⟨⟨Z248,Z3829,(R Z7755 u104 104),Z248⟩,⟨Z1023,(R (R Z4982 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u68 Z1864 68),Z5958,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),(R (R Z6853 u47 47) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z440,Z4252,Z440,Z440⟩,⟨Z1163,(R (R Z5241 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u57 Z2095 57),Z6208,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),Z7053,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z654,Z4488,Z654,Z654⟩,⟨Z1372,Z5493,Z1372,Z1372⟩,⟨Z2339,Z6424,Z2339,Z2339⟩,⟨Z3353,(R (R Z7235 u47 47) u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3680,(R Z7506 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨Z887,(R (R (R Z4829 u32 32) u78 78) u96 96),Z887,Z887⟩,⟨(R u1 Z1674 1),Z5656,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2667,Z6727,Z2667,Z2667⟩⟩,⟨⟨Z301,Z3879,(R (R Z7824 u47 47) u111 111),Z301⟩,⟨Z1076,Z5034,Z1076,Z1076⟩,⟨Z1925,Z6034,Z1925,Z1925⟩,⟨(R u53 Z2808 53),Z6901,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z526,Z4344,Z526,Z526⟩,⟨(R Z1206 u32 32),Z5296,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u106 Z2175 106),Z6256,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R Z7089 u104 104),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z670,Z4616,Z670,Z670⟩,⟨(R u124 Z1429 124),Z5528,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2368,Z6486,Z2368,Z2368⟩,⟨Z3425,(R (R (R Z7280 u47 47) u104 104) u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3727,(R (R Z7594 u47 47) u111 111),(R u4 Z156 4)⟩,⟨Z950,(R Z4852 u78 78),Z950,Z950⟩,⟨Z1765,Z5730,Z1765,Z1765⟩,⟨(R u124 Z2710 124),(R Z6773 u104 104),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1114,(R (R Z5118 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1970,(R Z6078 u104 104),Z1970,Z1970⟩,⟨(R u117 Z2846 117),Z6937,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4433 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1235,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1235,Z1235⟩,⟨Z2219,Z6314,Z2219,Z2219⟩,⟨(R u64 Z3173 64),Z7141,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z722,Z4692,Z722,Z722⟩,⟨Z1497,Z5582,Z1497,Z1497⟩,⟨(R u64 Z2468 64),(R Z6548 u104 104),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3491,Z7339,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3783,(R Z7667 u104 104),(R u68 Z173 68)⟩,⟨(R u4 Z982 4),Z4907,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,Z5819,Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z6797,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4137 u32 32) u96 96),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1134,Z5176,Z1134,Z1134⟩,⟨(R Z2026 u104 104),Z6130,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z6995 u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z611,(R (R Z4451 u32 32) u96 96),Z611,Z611⟩,⟨Z1308,Z5429,Z1308,Z1308⟩,⟨(R u106 Z2279 106),Z6368,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3263 u111 111) u123 123),Z7184,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4754 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5604 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6606 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3547,Z7400,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31364 ok31364)
