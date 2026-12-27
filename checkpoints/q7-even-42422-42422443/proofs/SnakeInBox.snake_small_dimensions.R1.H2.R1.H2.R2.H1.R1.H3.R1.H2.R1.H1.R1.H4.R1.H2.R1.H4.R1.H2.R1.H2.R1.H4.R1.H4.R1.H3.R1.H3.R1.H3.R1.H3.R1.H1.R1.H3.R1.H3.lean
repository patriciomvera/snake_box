import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s32787 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 6493974571253223391252) (lf 90117)) (node (lf 15637749927) (lf 112156226453509) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114897932) (lf 14362001492) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056431) (lf 1144026463994544204) (lf 2056431) (lf 2056431))) (node (node (lf 1384601) (lf 3187075) (lf 8117315072439892623382) (lf 1384601)) (node (lf 62125695672361) (lf 12482723868) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775720983) (lf 9371783753541599313964) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 1144040757645852762) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 14362001413) (lf 8117360113933724549152) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 927853678659469340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 68725718605901) (lf 9298239972726016966702) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905775325369) (lf 7305577262904345001996) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51129505521691) (lf 1008901982968873006) (lf 8117459206319666413624) (lf 51129505521691)) (node (lf 1515697) (lf 11677630510) (lf 1515697) (lf 1515697)) (node (lf 123709958062240) (lf 918834385179476022) (lf 123709958062240) (lf 123709958062240)) (node (lf 3326223) (lf 8117540246923703418892) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335429) (lf 3424597) (lf 7305703368091958116372) (lf 1335429)) (node (lf 11745452171) (lf 1144027563506122757) (lf 11745452171) (lf 11745452171)) (node (lf 52232104534087) (lf 15435874394) (lf 52232104534087) (lf 52232104534087)) (node (lf 16175177901) (lf 963883575995449422) (lf 16175177901) (lf 16175177901))) (node (node (lf 7453250302387237781643) (lf 3309953) (lf 999881586957221910) (lf 7453250302387237781643)) (node (lf 16174686353) (lf 918828887084204060) (lf 16174686353) (lf 16174686353)) (node (lf 122609976631495) (lf 9371909854331165917228) (lf 122609976631495) (lf 122609976631495)) (node (lf 1126035163149123762) (lf 972854491970469900) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 98966248267908) (lf 16912449541) (lf 990879885126402080) (lf 98966248267908)) (node (lf 12416622761) (lf 6040485916) (lf 12416622761) (lf 12416622761)) (node (lf 16913268957) (lf 837768492777685044) (lf 16913268957) (lf 16913268957)) (node (lf 2056379) (lf 6125012663782550487052) (lf 2056379) (lf 2056379))) (node (node (lf 15100813465) (lf 98961684070405) (lf 990899676335702084) (lf 15100813465)) (node (lf 13758963909) (lf 123157382692916) (lf 13758963909) (lf 13758963909)) (node (lf 57731273252903) (lf 8486511180285328752694) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 6125012664882062114830) (lf 3195173) (lf 3195173)))) (node (node (node (lf 565253) (lf 3473755) (lf 7305793440084505690132) (lf 565253)) (node (lf 11879686285) (lf 1080981567239487574) (lf 11879686285) (lf 11879686285)) (node (lf 1071978770998018190) (lf 139654083887216) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8523735087) (lf 1144031961552699476) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198713999) (lf 123151744991237) (lf 7969741122048971030554) (lf 113811198713999)) (node (lf 6863008549520194945170) (lf 1080959575597105180) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769429) (lf 8264952088618760306734) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 972862188551864346) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410071) (lf 918828887084204037) (lf 792724799251415078) (lf 3825410071)) (node (lf 9224227823600260169882) (lf 139646433181724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202833862871) (lf 98962086985780) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148555360443678942) (lf 8117288045344570212364) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11611218085) (lf 100064484343862) (lf 11611218085) (lf 11611218085)) (node (lf 5436416071) (lf 138550679928886) (lf 5436416071) (lf 5436416071)) (node (lf 13282196226605859799080) (lf 8855364999165921312826) (lf 13282196226605859799080) (lf 13282196226605859799080)) (node (lf 3178801) (lf 8560081961807954444302) (lf 3178801) (lf 3178801)))) (node (node (node (lf 335879) (lf 3539307) (lf 7010456384819777716246) (lf 335879)) (node (lf 131403519221927) (lf 1117019160351539302) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107603027) (lf 810742496966901804) (lf 6107603027) (lf 6107603027)) (node (lf 7584161873) (lf 1144050653250650196) (lf 7584161873) (lf 7584161873))) (node (node (lf 5436088337) (lf 12080021509) (lf 8117459189826991996954) (lf 5436088337)) (node (lf 34638441930791) (lf 100061195714588) (lf 34638441930791) (lf 34638441930791)) (node (lf 52233044189211) (lf 8486430111093989425198) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577781975) (lf 138004279394384) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942553) (lf 1135001673158066220) (lf 8117423173124600873008) (lf 14563942553)) (node (lf 1432213954964701238) (lf 102266124582956) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 6510321753) (lf 9298167918430513791028) (lf 6510321753) (lf 6510321753)) (node (lf 3162371) (lf 7010591487311040937996) (lf 3162371) (lf 3162371))) (node (node (lf 8486322024707362447494) (lf 102260219002885) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5302231115) (lf 13690945612) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 1144016568389943354) (lf 909421) (lf 909421)) (node (lf 3211577) (lf 6124994653782087483412) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 155655) (lf 3375437) (lf 720657309608706068) (lf 155655)) (node (lf 12416589993) (lf 1080976069681348684) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 16107044948) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 1035940071327088716) (lf 1663147) (lf 1663147))) (node (node (lf 1006739467) (lf 3416479) (lf 8191147084731138834454) (lf 1006739467)) (node (lf 11879702701) (lf 14362001436) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 7896134299634698403884) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 679987) (lf 1144050653250650202) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 15033475168) (lf 828750297735561248) (lf 14161207443)) (node (lf 31339772813353) (lf 1035940071326973980) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057749) (lf 7600878312461798129716) (lf 68725987057749) (lf 68725987057749)) (node (lf 1121531563521933528) (lf 8191020978444014092300) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 18143888187405) (lf 1080959577006932014) (lf 8191345261806441168952) (lf 18143888187405)) (node (lf 104465954111648) (lf 126455514972206) (lf 104465954111648) (lf 104465954111648)) (node (lf 811043) (lf 963870381587464246) (lf 811043) (lf 811043)) (node (lf 3211543) (lf 5903624714399380570126) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3359063) (lf 8191147083631627206676) (lf 1335431)) (node (lf 1417261) (lf 6040485895) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 17046683738) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484301) (lf 1080977167783510094) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000833945388945089052676) (lf 229383) (lf 8560289131788860375062) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 94564040146972) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068439) (lf 1144008871808548908) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131061) (lf 720657310883774484) (lf 8121131061) (lf 8121131061))) (node (node (lf 84023517546404981246148614) (lf 17046741118) (lf 8191327234213792120864) (lf 84023517546404981246148614)) (node (lf 16711622809) (lf 138546787287068) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 7600977391653600460852) (lf 1826911) (lf 1826911)) (node (lf 16980549853) (lf 7305604284502109274124) (lf 16980549853) (lf 16980549853))) (node (node (lf 11208532131) (lf 1116991671687872517) (lf 1044943972181082182) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 138550545711156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 9298194941127789690934) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162407) (lf 8117261024846317568014) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1613957) (lf 3318163) (lf 972858889278717972) (lf 1613957)) (node (lf 1433647) (lf 123151745499141) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 6641611587432091074604) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194319) (lf 138546787336276) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 131948911755271) (lf 7969786158045244817434) (lf 7600842263877932630150)) (node (lf 11363716797751741530148) (lf 837768490630152220) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 136904298930391) (lf 819750795733286958) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800663) (lf 1130524463487221792) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893717) (lf 94564040146949) (lf 828753596270444582) (lf 5972893717)) (node (lf 12550840493) (lf 1144037459110920220) (lf 12550840493) (lf 12550840493)) (node (lf 139653010940118) (lf 1144013269855010868) (lf 139653010940118) (lf 139653010940118)) (node (lf 9408965512754617893054) (lf 8117306059743079727116) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 30239724216359) (lf 1035927976698888199) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286981) (lf 12482936890) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404873) (lf 102260621869114) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309873) (lf 7305793436785970806798) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605869320014184452) (lf 3482023) (lf 8191048005539336503318) (lf 79791760605869320014184452)) (node (lf 105015105904783) (lf 1135039056419192944) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134419) (lf 9371756731943835041836) (lf 14430134419) (lf 14430134419)) (node (lf 111225344864161882050265136) (lf 1144031961552732246) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 11879456911) (lf 12214902838) (lf 1044919782925271066) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 1035927976698888220) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 95663552102446) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 6124958620587021942796) (lf 2039929) (lf 2039929))) (node (node (lf 32437539397643) (lf 1144008872412823596) (lf 891809488611885104) (lf 32437539397643)) (node (lf 17114325179) (lf 117659287601196) (lf 17114325179) (lf 17114325179)) (node (lf 6510288977) (lf 9372026952319524274228) (lf 6510288977) (lf 6510288977)) (node (lf 3383707) (lf 8191183108030599725068) (lf 3383707) (lf 3383707))) (node (node (lf 3288670247) (lf 102263507599418) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 136353133035596) (lf 13758980291) (lf 13758980291)) (node (lf 892971) (lf 9298239979323086733370) (lf 892971) (lf 892971)) (node (lf 3326265) (lf 8191029990041315360788) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 286731) (lf 3408207) (lf 8560009907512451268628) (lf 286731)) (node (lf 3154485291) (lf 1135019264605519877) (lf 3154485291) (lf 3154485291)) (node (lf 1062962225558880396) (lf 14362034262) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194637) (lf 1144026463994593356) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403029131) (lf 3539325) (lf 8191183113528157863958) (lf 10403029131)) (node (lf 11879702673) (lf 16107044892) (lf 11879702673) (lf 11879702673)) (node (lf 122610110882003) (lf 1008900880974118956) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007251) (lf 9150666047623862812768) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 15436144742) (lf 7969849211738563002400) (lf 1220629)) (node (lf 94300641405253634983526424) (lf 113255335444508) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725987057693) (lf 8264961099116549947444) (lf 68725987057693) (lf 68725987057693)) (node (lf 1121531562716496056) (lf 6493929530858903093260) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10478164982626875818004) (lf 1135002771930857477) (lf 990896377800818750) (lf 10478164982626875818004)) (node (lf 13356277955) (lf 139649654702126) (lf 13356277955) (lf 13356277955)) (node (lf 15637979301) (lf 1144014369366638646) (lf 15637979301) (lf 15637979301)) (node (lf 3375389) (lf 7305577264003856629774) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3490135) (lf 7969822183543728963604) (lf 1597579)) (node (lf 90673421184014633310388236) (lf 131950321729620) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122609439694991) (lf 138553498501216) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211047) (lf 8855446074954330406990) (lf 7584211047) (lf 7584211047))) (node (node (lf 774698310208405636) (lf 98959536390151) (lf 7010483408616565243930) (lf 774698310208405636)) (node (lf 12550840499) (lf 1135001672419213340) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 9371981911925203976236) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980582645) (lf 828743701940862996) (lf 16980582645) (lf 16980582645))) (node (node (lf 819738705199775878) (lf 783720902222528556) (lf 8560081973902582349860) (lf 819738705199775878)) (node (lf 11585104751532957909018) (lf 1080981565829988380) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701911) (lf 8855355988668131672116) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523800671) (lf 8191048000041778364428) (lf 8523800671) (lf 8523800671))) (node (node (lf 12013854883) (lf 837769590141796357) (lf 990910671452045392) (lf 12013854883)) (node (lf 127008023109831) (lf 113261912113206) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 9372080996614564446262) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375405) (lf 720654011073822734) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3457383) (lf 8117540251321749930004) (lf 581639)) (node (lf 34637770711055) (lf 136348368306266) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461298487368) (lf 783720899202629676) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16040911023) (lf 1135030259721961556) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 139646432673799) (lf 7010591495007622332442) (lf 1140973581)) (node (lf 12416622771) (lf 963869282075574300) (lf 12416622771) (lf 12416622771)) (node (lf 136904298930377) (lf 837765193840148526) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986667575) (lf 96765278289968) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893333) (lf 1035922481355735084) (lf 8117423167627042734118) (lf 10268893333)) (node (lf 2072749) (lf 1135039055815114780) (lf 2072749) (lf 2072749)) (node (lf 53332690051153) (lf 9371909858729212428340) (lf 53332690051153) (lf 53332690051153)) (node (lf 8523817073) (lf 7969741114352389636108) (lf 8523817073) (lf 8523817073))) (node (node (lf 100617059377319) (lf 1135007169977434117) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159881) (lf 126456320278586) (lf 7047159881) (lf 7047159881)) (node (lf 16712081641) (lf 963872580879171642) (lf 16712081641) (lf 16712081641)) (node (lf 3473717) (lf 891790796914212878) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646727) (lf 3473779) (lf 7010483406417541988374) (lf 1646727)) (node (lf 8781505959783715651750) (lf 1135043454465704056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132995510293) (lf 819749696221659180) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507124990128) (lf 8855473100950141190230) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 792721505079378060) (lf 12483354682) (lf 8560280126788628873242) (lf 792721505079378060)) (node (lf 105015777091751) (lf 918836583665713180) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 8265105211006091182126) (lf 1810525) (lf 1810525)) (node (lf 8121131113) (lf 7969633027961332547596) (lf 8121131113) (lf 8121131113))) (node (node (lf 102264984453258) (lf 837765192095219717) (lf 999895880608383024) (lf 102264984453258)) (node (lf 140200551866551) (lf 131952938975276) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025212121) (lf 7600896327959819272246) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293449) (lf 8191210129628363997196) (lf 3293449) (lf 3293449))) (node (node (lf 3825541157) (lf 1080966174076698682) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 117661569302606) (lf 1679437) (lf 1679437)) (node (lf 811083) (lf 927853679464792140) (lf 811083) (lf 811083)) (node (lf 3473723) (lf 6789095454835348815892) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 7010510426915794632724) (lf 548899)) (node (lf 11745468587) (lf 113255335444485) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 136353804124246) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 9298276018015710412876) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476787339) (lf 3441023) (lf 882787995705966614) (lf 11476787339)) (node (lf 11879686289) (lf 783720896249823260) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881943) (lf 963864884297777196) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 9298240003512342544486) (lf 2023603) (lf 2023603))) (node (node (lf 810731505810817156) (lf 16107233392) (lf 8117450185926272122912) (lf 810731505810817156)) (node (lf 136901614297269) (lf 1035941170838618140) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718491165) (lf 9371765743541136310324) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007707) (lf 8117243009348296425484) (lf 1007707) (lf 1007707))) (node (node (lf 1318945) (lf 1144009971790233646) (lf 8560280146579838173246) (lf 1318945)) (node (lf 945866985711370435) (lf 113261777895476) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 129757942939812) (lf 1008906378532306998) (lf 129757942939812) (lf 129757942939812)) (node (lf 3178785) (lf 7305586271203111387150) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 7969849205141493235732) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 138547391594580) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978770998051014) (lf 138553901154406) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523735143) (lf 1008923970718318676) (lf 8523735143) (lf 8523735143))) (node (node (lf 918828891648401540) (lf 112155286536197) (lf 8191075029336124031002) (lf 918828891648401540)) (node (lf 12282388643) (lf 927837185984806940) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 6862999539014284247086) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549813) (lf 1130525562327777302) (lf 16980549813) (lf 16980549813))) (node (node (lf 963870385950048390) (lf 819749699241558060) (lf 990882084149657636) (lf 963870385950048390)) (node (lf 12819325099) (lf 126450683035676) (lf 12819325099) (lf 12819325099)) (node (lf 69825364451407) (lf 927840485325258804) (lf 69825364451407) (lf 69825364451407)) (node (lf 115457101795695841518534718) (lf 7010483400919983849484) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 29140078370853) (lf 927841587722567734) (lf 1044957166320730192) (lf 29140078370853)) (node (lf 8486466157489772093574) (lf 123157516910646) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108016365720617126) (lf 8855355991966666555450) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506477) (lf 8191102044336818536462) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1630343) (lf 3391851) (lf 8560289130689348747284) (lf 1630343)) (node (lf 97318524510375) (lf 1080987064797626464) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553901350691461298454544) (lf 6715425585324827770924) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 1117024657037197396) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 11543830572) (lf 8117423161029972967450) (lf 2214731789)) (node (lf 12416622741) (lf 1080962874132037660) (lf 12416622741) (lf 12416622741)) (node (lf 1117015867454570648) (lf 9150422825756193669166) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130743) (lf 855785090914435128) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805780629) (lf 1116987274514333740) (lf 8191345251910836518950) (lf 10805780629)) (node (lf 34638576148527) (lf 1144052852273938460) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018337) (lf 1135006070466101300) (lf 53332690018337) (lf 53332690018337)) (node (lf 8389599329) (lf 7969786150348663422988) (lf 8389599329) (lf 8389599329))) (node (node (lf 127005875364007) (lf 918836583665713157) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270277) (lf 139650460008506) (lf 14564270277) (lf 14564270277)) (node (lf 16712016041) (lf 9371909862027747311674) (lf 16712016041) (lf 16712016041)) (node (lf 3408183) (lf 8117540248023215046670) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646725) (lf 3408249) (lf 8191075027137100775446) (lf 1646725)) (node (lf 8781505959233624260750) (lf 11543085084) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974708232082422267924) (lf 9371765739143089799212) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958563) (lf 1035951066443415642) (lf 958563) (lf 958563))) (node (node (lf 1812127763) (lf 13825531982) (lf 7010510433512864399392) (lf 1812127763)) (node (lf 135802505322647) (lf 102260621656092) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332555816989) (lf 9371954891426951331886) (lf 53332555816989) (lf 53332555816989)) (node (lf 8120901689) (lf 6124985642184786214924) (lf 8120901689) (lf 8120901689))) (node (node (lf 102264984453258) (lf 95666437783598) (lf 8560289146082511536176) (lf 102264984453258)) (node (lf 1564857) (lf 98967723868206) (lf 1564857) (lf 1564857)) (node (lf 123709958095064) (lf 8855274924974350483510) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162383) (lf 8117459182130410602508) (lf 3162383) (lf 3162383))) (node (node (lf 7046897705) (lf 1144016568389681157) (lf 7046897705) (lf 7046897705)) (node (lf 59928551661581) (lf 131955220676686) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958125) (lf 1008918473160163404) (lf 1958125) (lf 1958125)) (node (lf 3309887) (lf 8117261028144852451348) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 6789122476433113088020) (lf 155653)) (node (lf 11879653541) (lf 1008918473160097797) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 737364) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958091) (lf 963882476483821644) (lf 1958091) (lf 1958091))) (node (node (lf 1646745) (lf 3219847) (lf 8191102048734865047574) (lf 1646745)) (node (lf 11215841098488869093392) (lf 13690830876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 7896125292435443646508) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 1135039055815114842) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 14362402902) (lf 8191147090228696973344) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 112155823800348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398229021) (lf 9372062977818008420398) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905641238745) (lf 666609716033650700) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15944730714125) (lf 1035923580733145134) (lf 972878680488017976) (lf 15944730714125)) (node (lf 1515681) (lf 117659421818926) (lf 1515681) (lf 1515681)) (node (lf 123709823844512) (lf 918834385582129206) (lf 123709823844512) (lf 123709823844512)) (node (lf 3195157) (lf 8191345237617185357836) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597573) (lf 3473749) (lf 792714903646765076) (lf 1597573)) (node (lf 12550758563) (lf 1144027563976278094) (lf 12550758563) (lf 12550758563)) (node (lf 43435743043599) (lf 16107044954) (lf 43435743043599) (lf 43435743043599)) (node (lf 2072813) (lf 8265105228598277226574) (lf 2072813) (lf 2072813))) (node (node (lf 1155085) (lf 1105925) (lf 1044917583902015510) (lf 1155085)) (node (lf 8855234388183685070992) (lf 927836086473162780) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976631447) (lf 1035922479141044268) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 1130524462145044492) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 16912523388) (lf 999887084515360800) (lf 1237015)) (node (lf 12416622745) (lf 123151745450012) (lf 12416622745) (lf 12416622745)) (node (lf 138553499295948) (lf 8264979113515059462196) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072701) (lf 6493947545257412608012) (lf 2072701) (lf 2072701))) (node (node (lf 15100813457) (lf 98962086723589) (lf 999906875724660804) (lf 15100813457)) (node (lf 918844288368394372) (lf 126455917625396) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798918) (lf 8855446061760190873654) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227941) (lf 6493947546356924235790) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1155205) (lf 3490139) (lf 8117450179329202356244) (lf 1155205)) (node (lf 11611185293) (lf 1080981565829988359) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092016033906830) (lf 138555109113976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 123151745499220) (lf 7449731119) (lf 7449731119))) (node (node (lf 113811198697611) (lf 126452763508764) (lf 8117315074638915878938) (lf 113811198697611)) (node (lf 1482805) (lf 1135002771930857500) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 8855247898978539700270) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147479) (lf 1130524463084568602) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893719) (lf 918828887084204039) (lf 8117360117232259432486) (lf 5972893719)) (node (lf 1532085) (lf 1035951066443415580) (lf 1532085) (lf 1532085)) (node (lf 140202833862863) (lf 1008905279020630068) (lf 140202833862863) (lf 140202833862863)) (node (lf 1148555360443678910) (lf 8191075021639542636556) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12148121765) (lf 1008906378532012037) (lf 12148121765) (lf 12148121765)) (node (lf 5973286983) (lf 139650191573046) (lf 5973286983) (lf 5973286983)) (node (lf 16175145191) (lf 9150512904345811009594) (lf 16175145191) (lf 16175145191)) (node (lf 3211569) (lf 8117396132835138928654) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598023) (lf 3285391) (lf 693636811356061718) (lf 598023)) (node (lf 105015240155279) (lf 1135033558995271782) (lf 105015240155279) (lf 105015240155279)) (node (lf 5704933395) (lf 8264952087519248678956) (lf 5704933395) (lf 5704933395)) (node (lf 7584161841) (lf 1144052852273938516) (lf 7584161841) (lf 7584161841))) (node (node (lf 5436219409) (lf 12080685108) (lf 8560181047596826542106) (lf 5436219409)) (node (lf 34638441930775) (lf 963870381587218460) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133398278171) (lf 8855364992568851546158) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577781943) (lf 5460875833932270125068) (lf 16577781943) (lf 16577781943))) (node (node (lf 14564139161) (lf 1144008871808172037) (lf 8191210149419573297200) (lf 14564139161)) (node (lf 1432213954964668462) (lf 112161729380396) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 6510321745) (lf 9371954894725486215220) (lf 6510321745) (lf 6510321745)) (node (lf 3260675) (lf 828739302619283468) (lf 3260675) (lf 3260675))) (node (node (lf 8486322024707295297670) (lf 102263507550266) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107537483) (lf 123158993305676) (lf 6107537483) (lf 6107537483)) (node (lf 893027) (lf 8855446063959214129210) (lf 893027) (lf 893027)) (node (lf 3227961) (lf 6789077440436839301140) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286727) (lf 3440973) (lf 7969714097152671875092) (lf 286727)) (node (lf 15637815465) (lf 1080976068271767559) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629901) (lf 16643981396) (lf 130306960629901) (lf 130306960629901)) (node (lf 1126030764565676202) (lf 1080976068271882316) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 1812045835) (lf 3441021) (lf 8560081966206000955414) (lf 1812045835)) (node (lf 132503030849709) (lf 737308) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151126) (lf 9371873825534146887724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395718072385586) (lf 1144052852273938522) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 15033491552) (lf 7969822190140798730272) (lf 12013756563)) (node (lf 31339772813337) (lf 1117004865827602460) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555767837) (lf 819754093865517108) (lf 53332555767837) (lf 53332555767837)) (node (lf 1121531563521933496) (lf 8559955859918876213260) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129505521685) (lf 1080959575597105159) (lf 8560280143281303289912) (lf 51129505521685)) (node (lf 4765294659) (lf 131953073193006) (lf 4765294659) (lf 4765294659)) (node (lf 15906709701) (lf 100061598613558) (lf 15906709701) (lf 15906709701)) (node (lf 3227927) (lf 6124985643284297842702) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3408215) (lf 8560081965106489327636) (lf 1597575)) (node (lf 26941055082509) (lf 123151745449989) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644899552838074382) (lf 126458870415456) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484269) (lf 1117005965339344974) (lf 16980484269) (lf 16980484269))) (node (node (lf 81000834017446539126980612) (lf 1105948) (lf 6125039693076896153626) (lf 81000834017446539126980612)) (node (lf 3557187619) (lf 1008900880973791260) (lf 3557187619) (lf 3557187619)) (node (lf 9076798002144061571270) (lf 8855446056262632734764) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566549) (lf 747678910258659348) (lf 8389566549) (lf 8389566549))) (node (node (lf 10256777044238889312262) (lf 17046683655) (lf 8191345248612301635616) (lf 10256777044238889312262)) (node (lf 9150418326558640242840) (lf 139646433132572) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 53332690034775) (lf 918833285667848244) (lf 53332690034775) (lf 53332690034775)) (node (lf 16980484317) (lf 693631313797922828) (lf 16980484317) (lf 16980484317))) (node (node (lf 11476967587) (lf 1116991672560844852) (lf 8117540278809540624454) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 139650057355316) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288199) (lf 9298239977124063477814) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227943) (lf 8559982882616152113166) (lf 3227943) (lf 3227943)))) (node (node (node (lf 122887) (lf 3514795) (lf 990873288056635412) (lf 122887)) (node (lf 34637904994343) (lf 131948912263173) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192783) (lf 6715398563727063498796) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 139646433181780) (lf 16175194287) (lf 16175194287))) (node (node (lf 927837190414786694) (lf 138546786828293) (lf 8117360110635189665818) (lf 927837190414786694)) (node (lf 11363716797751741530132) (lf 918833285130780700) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709622509721) (lf 8486322024702932336686) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800631) (lf 792724802137096230) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825475609) (lf 94566926204972) (lf 8117396146029278461990) (lf 3825475609)) (node (lf 16980074669) (lf 1080990361923141660) (lf 16980074669) (lf 16980074669)) (node (lf 139653010940110) (lf 963869282344288308) (lf 139653010940110) (lf 139653010940110)) (node (lf 8523849849) (lf 6494001588452941152268) (lf 8523849849) (lf 8523849849))) (node (node (lf 30239724199971) (lf 1080963973643681797) (lf 30239724199971) (lf 30239724199971)) (node (lf 7047028805) (lf 117660227125306) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404841) (lf 1008908577555513402) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375413) (lf 882783597659455502) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1187975) (lf 3359091) (lf 6125039690877872898070) (lf 1187975)) (node (lf 105015105872015) (lf 1144046255204073477) (lf 105015105872015) (lf 105015105872015)) (node (lf 117661905731730) (lf 6863008545114027376684) (lf 117661905731730) (lf 117661905731730)) (node (lf 132507124990184) (lf 8486511197877514797142) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10805715085) (lf 12214919222) (lf 8117540254620284813338) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 1080963973643681820) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 1008901980485746734) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147481) (lf 6493893502061884063756) (lf 8121147481) (lf 8121147481))) (node (node (lf 50031738724379) (lf 810743593928343557) (lf 8117459201921619902512) (lf 50031738724379)) (node (lf 12819292335) (lf 11543461932) (lf 12819292335) (lf 12819292335)) (node (lf 53332287299617) (lf 9372062981116543303732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178761) (lf 855760900383555596) (lf 3178761) (lf 3178761))) (node (node (lf 3825541159) (lf 1008908577555300357) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 138552156323916) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 9372026955618059157562) (lf 909411) (lf 909411)) (node (lf 3359035) (lf 5903651739295679725588) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548875) (lf 3440975) (lf 7305649324896429572116) (lf 548875)) (node (lf 3959791659) (lf 1135019265209892940) (lf 3959791659) (lf 3959791659)) (node (lf 1062970472097464460) (lf 123159664394326) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584194605) (lf 8855446073854818779212) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 3359103) (lf 855766397941694486) (lf 11476770955)) (node (lf 16174686383) (lf 16643981340) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748119) (lf 1035922479140995116) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007219) (lf 9298240000213807661152) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 16107044869) (lf 8117423164328507850784) (lf 46732801187861)) (node (lf 11511308765289750265880) (lf 963883575726948380) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718556749) (lf 8486322028001467220020) (lf 68725718556749) (lf 68725718556749)) (node (lf 1121530463204868280) (lf 7010438364923710062604) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10478164982626875817996) (lf 1135002772535476270) (lf 999903577189777470) (lf 10478164982626875817996)) (node (lf 14161584323) (lf 100067638165556) (lf 14161584323) (lf 14161584323)) (node (lf 15906414757) (lf 8486466144289054965814) (lf 15906414757) (lf 15906414757)) (node (lf 3440925) (lf 666610815545278478) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3178841) (lf 8117396136133673811988) (lf 1335443)) (node (lf 11068532859376786292748) (lf 136347495596037) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 122609439662223) (lf 139653010145376) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751535) (lf 9371954909019137376334) (lf 8523751535) (lf 8523751535))) (node (node (lf 918813498284261508) (lf 102258473926661) (lf 720660608143589402) (lf 918813498284261508)) (node (lf 12148170915) (lf 1144008871808172060) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 9372026947921477763116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2040053) (lf 855765299705135124) (lf 2040053) (lf 2040053))) (node (node (lf 963853893275631750) (lf 810742494416699397) (lf 7969822192339821985828) (lf 963853893275631750)) (node (lf 11585104751532957843482) (lf 1117010363385823260) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701903) (lf 9371864822732938641460) (lf 69825498701903) (lf 69825498701903)) (node (lf 8523800639) (lf 6125039685380314759180) (lf 8523800639) (lf 8523800639))) (node (node (lf 12013887651) (lf 837769595174993974) (lf 999917870841004112) (lf 12013887651)) (node (lf 7896134315035445444742) (lf 12214501430) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108016365787996358) (lf 918836584202731578) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3391789) (lf 8117288046444081840142) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1171591) (lf 3506535) (lf 8560262109091584475156) (lf 1171591)) (node (lf 91277957943850287122169894) (lf 138546787336197) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 8264925065921484406828) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718415) (lf 1144037459110920276) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731791) (lf 11543085061) (lf 8117396139432208695322) (lf 2214731791)) (node (lf 12148170917) (lf 98962086723612) (lf 12148170917) (lf 12148170917)) (node (lf 136904298930329) (lf 7896044228741662457902) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114800375) (lf 138000521101360) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805780631) (lf 1080958476085460997) (lf 8191210143922015158310) (lf 10805780631)) (node (lf 16980025517) (lf 1144046255204073500) (lf 16980025517) (lf 16980025517)) (node (lf 6510338141) (lf 1008905279020679220) (lf 6510338141) (lf 6510338141)) (node (lf 8523817057) (lf 8117315066942334484492) (lf 8523817057) (lf 8523817057))) (node (node (lf 127005338443943) (lf 1135007170581987382) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512069) (lf 131953878499386) (lf 13490512069) (lf 13490512069)) (node (lf 16175145161) (lf 8265105217603160948794) (lf 16175145161) (lf 16175145161)) (node (lf 3506485) (lf 8117459183229922230286) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1187973) (lf 3506547) (lf 720658409120333846) (lf 1187973)) (node (lf 8781442908838841073806) (lf 1144050653720461432) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726248130400632900) (lf 8264961094718503436332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507124957360) (lf 9298194958719975735382) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1204243) (lf 13691314252) (lf 8117306070738196004896) (lf 1204243)) (node (lf 135802102669463) (lf 927843783054671900) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555817045) (lf 8855401021365870575662) (lf 53332555817045) (lf 53332555817045)) (node (lf 8121131097) (lf 8117206980551277395980) (lf 8121131097) (lf 8121131097))) (node (node (lf 10403070090) (lf 837765197128482862) (lf 1044931877553176624) (lf 10403070090)) (node (lf 140200551866543) (lf 136350985551916) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025212065) (lf 837769591886659638) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326217) (lf 8560145011103226118156) (lf 3326217) (lf 3326217))) (node (node (lf 7046766629) (lf 1080966172666970119) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 13825163342) (lf 51132727140421) (lf 51132727140421)) (node (lf 811051) (lf 9298086866831360507980) (lf 811051) (lf 811051)) (node (lf 3506491) (lf 7010456383720266088468) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 7305658332095684329492) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 1080977169192976462) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784583) (lf 138552827412566) (lf 52232238784583) (lf 52232238784583)) (node (lf 1974509) (lf 113255738146894) (lf 1974509) (lf 1974509))) (node (node (lf 13624270987) (lf 3473791) (lf 8191237156723686408214) (lf 13624270987)) (node (lf 16174686381) (lf 810742494416699420) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415303) (lf 8265105209906579554348) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056403) (lf 9372063014101892137072) (lf 2056403) (lf 2056403))) (node (node (lf 83572884127876) (lf 16643981317) (lf 891800692518862880) (lf 83572884127876)) (node (lf 12416639145) (lf 1080977167783411740) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218701) (lf 7527109350565335220276) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007675) (lf 8191029985643268849676) (lf 1007675) (lf 1007675))) (node (node (lf 1297054836503805968) (lf 837768490630152197) (lf 891820483728162884) (lf 1297054836503805968)) (node (lf 1613893) (lf 12080283700) (lf 1613893) (lf 1613893)) (node (lf 134155989450916) (lf 1035927976699183158) (lf 134155989450916) (lf 134155989450916)) (node (lf 3211553) (lf 8117243010447808053262) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106501) (lf 3359067) (lf 8117423157731438084116) (lf 106501)) (node (lf 11611234445) (lf 139646433132549) (lf 11611234445) (lf 11611234445)) (node (lf 999912930287337614) (lf 139653412798566) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449927759) (lf 1035945568885194836) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 5637373957) (lf 8560009910810986151962) (lf 1171471)) (node (lf 12282388627) (lf 95663149137948) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 7527082325669036064814) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007221) (lf 1130500273828397082) (lf 2007221) (lf 2007221))) (node (node (lf 1253401) (lf 837764092583575557) (lf 8560289139485441769508) (lf 1253401)) (node (lf 12819325083) (lf 131948912263196) (lf 12819325083) (lf 12819325083)) (node (lf 69825364418639) (lf 8265069185507607035956) (lf 69825364418639) (lf 69825364418639)) (node (lf 140204310388959) (lf 7305631306099873546252) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88253503491431971867082756) (lf 100061195714565) (lf 8191345279398627213400) (lf 88253503491431971867082756)) (node (lf 8486466157489704943750) (lf 126456051843126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 9371864826031473524794) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 792711605111881742) (lf 3408175) (lf 3408175)))) (node (node (node (lf 57349) (lf 3441003) (lf 5903651740395191353366) (lf 57349)) (node (lf 105015240155307) (lf 1135030259721961477) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553901350691461164236816) (lf 6862999537914772619308) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856716849) (lf 1135039055815114836) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473613) (lf 11677319173) (lf 8560145018799807512602) (lf 3288473613)) (node (lf 12148056213) (lf 1144013269854748700) (lf 12148056213) (lf 12148056213)) (node (lf 1117012018962432152) (lf 918829987132964910) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114783975) (lf 104460249071678) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393365) (lf 1116987274648551468) (lf 828759093828583472) (lf 12416393365)) (node (lf 69823216705591) (lf 95669054717996) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338129) (lf 1144013269855060020) (lf 6510338129) (lf 6510338129)) (node (lf 8389533793) (lf 8117360102938608271372) (lf 8389533793) (lf 8389533793))) (node (node (lf 6715398561535624495238) (lf 918836587491065914) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012101) (lf 113263388508236) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803273) (lf 1008908577555562554) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424567) (lf 8191345238716696985614) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253521) (lf 3424633) (lf 8191093041535610290198) (lf 1253521)) (node (lf 1450033) (lf 11677319196) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 7600896322462261133356) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958547) (lf 1080987063388209242) (lf 958547) (lf 958547))) (node (node (lf 5570224147) (lf 688133) (lf 8117315077937450762272) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 1008908577555300380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294605) (lf 8855473078959908634670) (lf 51133398294605) (lf 51133398294605)) (node (lf 66527500640313) (lf 6493920523659648335884) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 102264984453258) (lf 95666572001326) (lf 855785089639366712) (lf 102264984453258)) (node (lf 1564849) (lf 100067235512366) (lf 1564849) (lf 1564849)) (node (lf 1013431976714764448) (lf 9150422830154240180278) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211535) (lf 990868890010124300) (lf 3211535) (lf 3211535))) (node (node (lf 11342766245) (lf 1144016568860000314) (lf 11342766245) (lf 11342766245)) (node (lf 100344237589254090412032012) (lf 136353267253326) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056429) (lf 1035940071327039564) (lf 2056429) (lf 2056429)) (node (lf 3350935) (lf 8191048004439824875540) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 7010483405318030360596) (lf 548869)) (node (lf 12416524453) (lf 1008918475643289676) (lf 12416524453) (lf 12416524453)) (node (lf 121509793849485) (lf 15033172052) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958059) (lf 8486466156383682871372) (lf 1958059) (lf 1958059))) (node (node (lf 1646761) (lf 3375485) (lf 792716003158392854) (lf 1646761)) (node (lf 11216124826914795094032) (lf 13825064988) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 47834326425623) (lf 9371864818334892130348) (lf 47834326425623) (lf 47834326425623)) (node (lf 811091) (lf 1144046255204073562) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 737285) (lf 8560081971703559094304) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 112156226453532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 6863008549512073887796) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641107641) (lf 7969660049559096819724) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129237069845) (lf 1035923578652311559) (lf 990893079265935416) (lf 51129237069845)) (node (lf 1450145) (lf 11677679662) (lf 1450145) (lf 1450145)) (node (lf 843875) (lf 927841584434233398) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 8560280119092047478796) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1138823) (lf 3490133) (lf 7969786154746709934100) (lf 1138823)) (node (lf 12550758539) (lf 117653516222469) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 16643981402) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941709) (lf 9371909873022863589454) (lf 1941709) (lf 1941709))) (node (node (lf 42334217805837) (lf 139647037456389) (lf 8191327228716233981974) (lf 42334217805837)) (node (lf 1466419) (lf 94563637493788) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 1080958476085837868) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389599349) (lf 990869989991612430) (lf 8389599349) (lf 8389599349))) (node (node (lf 10256632912558071889926) (lf 16912539772) (lf 1044923081460154400) (lf 10256632912558071889926)) (node (lf 16711622837) (lf 126450682986524) (lf 16711622837) (lf 16711622837)) (node (lf 16913244364) (lf 8855274923874838855732) (lf 16913244364) (lf 16913244364)) (node (lf 8389501021) (lf 6789095450437302304780) (lf 8389501021) (lf 8389501021))) (node (node (lf 123156108083344) (lf 1008905279020367877) (lf 1044942872669454404) (lf 123156108083344)) (node (lf 1630279) (lf 131953475846196) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 9298167919530025418806) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260709) (lf 7010456380421731205134) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1220741) (lf 3539291) (lf 891794095449096212) (lf 1220741)) (node (lf 15906218125) (lf 1117010364258517078) (lf 15906218125) (lf 15906218125)) (node (lf 53331750412365) (lf 139654620758136) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 126450683035732) (lf 16175194343) (lf 16175194343))) (node (node (lf 783705509597364358) (lf 126452897726492) (lf 7010555466210603302938) (lf 783705509597364358)) (node (lf 31339638464533) (lf 1144009971319816220) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048137830297584074776) (lf 9371756733043346669614) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147447) (lf 999883786316136474) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797333) (lf 94563637493765) (lf 8191147093527231856678) (lf 2214797333)) (node (lf 1532077) (lf 1080987063388209180) (lf 1532077) (lf 1532077)) (node (lf 140202699579599) (lf 1080962874132299828) (lf 140202699579599) (lf 140202699579599)) (node (lf 1148555360443547838) (lf 8560009903114404757516) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6641602578041397330052) (lf 1008906381015384118) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 112162668904506) (lf 7047028807) (lf 7047028807)) (node (lf 16712016103) (lf 9371873833230728282170) (lf 16712016103) (lf 16712016103)) (node (lf 3244337) (lf 8117423154432903200782) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598033) (lf 3441009) (lf 7969687076654419230742) (lf 598033)) (node (lf 131403519221903) (lf 1144040758115811430) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 8486313016404165951532) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 1008923970718351446) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956877) (lf 12080701492) (lf 990876586591518746) (lf 9731956877)) (node (lf 31339772698647) (lf 100061598367772) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909840411) (lf 9298086850338686091310) (lf 52232909840411) (lf 52232909840411)) (node (lf 16577650871) (lf 5682236762817187397644) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 1144008872278605868) (lf 882802289357127728) (lf 1269787)) (node (lf 12819325111) (lf 113261241024556) (lf 12819325111) (lf 12819325111)) (node (lf 53332555735073) (lf 8855473082258443518004) (lf 53332555735073) (lf 53332555735073)) (node (lf 3416479) (lf 7969822179145682452492) (lf 3416479) (lf 3416479))) (node (node (lf 1384489) (lf 963872583764852794) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 126457528238156) (lf 6107553867) (lf 6107553867)) (node (lf 1007725) (lf 9298167921729048674362) (lf 1007725) (lf 1007725)) (node (lf 3277113) (lf 7010438369321756573716) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548871) (lf 3457357) (lf 8117288049742616723476) (lf 548871)) (node (lf 15637881001) (lf 1117004865827602437) (lf 15637881001) (lf 15637881001)) (node (lf 1062970472097464516) (lf 16912449620) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 1117004865827717196) (lf 1941613) (lf 1941613))) (node (node (lf 1812062219) (lf 3473789) (lf 828744800177422358) (lf 1812062219)) (node (lf 11879702697) (lf 15033171996) (lf 11879702697) (lf 11879702697)) (node (lf 103367511405016791359471638) (lf 963864884029325356) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023669) (lf 8855473106447699329120) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 15435874309) (lf 8117396142730743578656) (lf 14161240211)) (node (lf 66524279136309) (lf 1135019264605519900) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057741) (lf 7896026217641687826484) (lf 68725987057741) (lf 68725987057741)) (node (lf 1121531563521802424) (lf 5903633720499123699724) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 51129505521677) (lf 1116988374025961518) (lf 8117459209618201296958) (lf 51129505521677)) (node (lf 5033746499) (lf 136351119769646) (lf 5033746499) (lf 5033746499)) (node (lf 15906709669) (lf 1008906378532257846) (lf 15906709669) (lf 15906709669)) (node (lf 3277079) (lf 6493920524759159963662) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3424599) (lf 7010591491709087449108) (lf 1204363)) (node (lf 11068262641749675245580) (lf 126452763508820) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 122609439695047) (lf 131956428636256) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906480301) (lf 1135020364117262414) (lf 15906480301) (lf 15906480301))) (node (node (lf 112709673787531) (lf 94560953008133) (lf 6493974574551758274586) (lf 112709673787531)) (node (lf 3959873587) (lf 1035922479140667420) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 9371954890327439704108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566517) (lf 792714904921833492) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782161559) (lf 17046757502) (lf 792723699739787300) (lf 118209782161559)) (node (lf 1531963) (lf 117653784674332) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 7896125296833490157620) (lf 53332690034767) (lf 53332690034767)) (node (lf 1139548161054703836) (lf 7969687071156861091852) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12013838499) (lf 1135006070465789957) (lf 8191345269503022563398) (lf 12013838499)) (node (lf 127007486189767) (lf 102266795671606) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608413863) (lf 9372026953419035902006) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260711) (lf 6493974567954688507918) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3408231) (lf 999880487445594132) (lf 188423)) (node (lf 26941189316623) (lf 131950321729626) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434513) (lf 783720898799976492) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718439) (lf 1035951066443415636) (lf 17114718439) (lf 17114718439))) (node (node (lf 927837190347636870) (lf 139646432673797) (lf 8191147086930162090010) (lf 927837190347636870)) (node (lf 11363716796102272647188) (lf 927840484519739420) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136903762043081) (lf 9150404811357684154414) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798679) (lf 855780692867924016) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959257) (lf 1008900880973791237) (lf 8560118003799113007142) (lf 5972959257)) (node (lf 1482925) (lf 1135033558256893980) (lf 1482925) (lf 1482925)) (node (lf 139652943757518) (lf 8265105214304626065460) (lf 139652943757518) (lf 139652943757518)) (node (lf 8523849841) (lf 7010510422517748121612) (lf 8523849841) (lf 8523849841))) (node (node (lf 56628540203047) (lf 1080963975053443126) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 12482986042) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915977) (lf 1080966172667183162) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391797) (lf 8117450176030667472910) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1253511) (lf 3391859) (lf 6493974572352735019030) (lf 1253511)) (node (lf 131403384938639) (lf 1144046255673950320) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369429) (lf 819749695819005996) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367919587504) (lf 8855446079352376918102) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879456909) (lf 12482723845) (lf 8191327230915257237530) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 1116992771199516700) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584816600607743361050) (lf 1080959575597416494) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147449) (lf 7010402336126691033100) (lf 8121147449) (lf 8121147449))) (node (node (lf 50031738707987) (lf 819750793317302277) (lf 8560181059691454447664) (lf 50031738707987)) (node (lf 17114325175) (lf 123156845821996) (lf 17114325175) (lf 17114325175)) (node (lf 6510288929) (lf 9372080995515052818484) (lf 6510288929) (lf 6510288929)) (node (lf 3227913) (lf 7969849200743446724620) (lf 3227913) (lf 3227913))) (node (node (lf 7046766631) (lf 1008908580038639674) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 139651667968076) (lf 13893198019) (lf 13893198019)) (node (lf 909387) (lf 9298276008120105762874) (lf 909387) (lf 909387)) (node (lf 3391803) (lf 6125012668180596998164) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3457359) (lf 6494001592850987663380) (lf 286739)) (node (lf 3959808043) (lf 1144026463994478597) (lf 3959808043) (lf 3959808043)) (node (lf 8707854107422429315212) (lf 126458199326806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 9298167931624653324364) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 3383707) (lf 8117423158830949711894) (lf 13624254603)) (node (lf 132503030849681) (lf 16912449564) (lf 132503030849681) (lf 132503030849681)) (node (lf 122610110881991) (lf 1080958476085788716) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056439) (lf 9372026976508780085344) (lf 2056439) (lf 2056439))) (node (node (lf 83417800140907063963435012) (lf 16107217008) (lf 7305793446681575456800) (lf 83417800140907063963435012)) (node (lf 11511308765289616048152) (lf 113255738097692) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 51132995575837) (lf 8855256909476329340980) (lf 51132995575837) (lf 51132995575837)) (node (lf 1024123) (lf 675616915288408076) (lf 1024123) (lf 1024123))) (node (node (lf 10478164980977407000588) (lf 1135002772669693998) (lf 8117540274411494113342) (lf 10478164980977407000588)) (node (lf 13624729795) (lf 102266661453876) (lf 13624729795) (lf 13624729795)) (node (lf 134156258181316) (lf 8855401025763917086774) (lf 134156258181316) (lf 134156258181316)) (node (lf 3490077) (lf 7969660050658608447502) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3227993) (lf 8191183112428646236180) (lf 1597587)) (node (lf 11068532857727317475340) (lf 136348368306260) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 131405532684431) (lf 131956831289446) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 9298194954321929224270) (lf 7584211023) (lf 7584211023))) (node (node (lf 7527046280383705464964) (lf 102263507337244) (lf 7969714100451206758426) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 810743593928343580) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 9372062976718496792620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 1130524462681915412) (lf 16712114357) (lf 16712114357))) (node (node (lf 7896026202252887867526) (lf 810742499986800684) (lf 8117423166527531106340) (lf 7896026202252887867526)) (node (lf 11585104749883086422042) (lf 1135024762163740700) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909938767) (lf 927840484922605620) (lf 52232909938767) (lf 52232909938767)) (node (lf 8523735103) (lf 6493974566855176880140) (lf 8523735103) (lf 8523735103))) (node (node (lf 1351717) (lf 918834388467810358) (lf 999920069864292432) (lf 1351717)) (node (lf 8486430125394151096454) (lf 117659958689846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365787996326) (lf 7896125300132025040954) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3440941) (lf 738668409583337486) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1237127) (lf 3309929) (lf 8191345242015231868948) (lf 1237127)) (node (lf 91277957943850287122169870) (lf 139646903238746) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901283135817486237712) (lf 8486285994806401679404) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718383) (lf 1080990361923141716) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473615) (lf 11543814188) (lf 8191183115727181119514) (lf 3288473615)) (node (lf 12148170901) (lf 1008905279020367900) (lf 12148170901) (lf 12148170901)) (node (lf 1117015867454570696) (lf 837765194242801710) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130791) (lf 990888681689284656) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393367) (lf 1080958477495304236) (lf 891803991053746214) (lf 12416393367)) (node (lf 138550948823212) (lf 1135043453861691420) (lf 138550948823212) (lf 138550948823212)) (node (lf 53332690051105) (lf 1035926877187555380) (lf 53332690051105) (lf 53332690051105)) (node (lf 8523751521) (lf 7010555458514021908492) (lf 8523751521) (lf 8523751521))) (node (node (lf 100617059360931) (lf 1135007170716205110) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564270279) (lf 136351925076026) (lf 14564270279) (lf 14564270279)) (node (lf 16175145129) (lf 8855401027962940342330) (lf 16175145129) (lf 16175145129)) (node (lf 3522869) (lf 990869989521752078) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253509) (lf 3539315) (lf 7969714098252183502870) (lf 1253509)) (node (lf 8781505959783715651726) (lf 1144052852273938437) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762089264516544363790356) (lf 8486322023603420708908) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132506990739632) (lf 9298239994716249522262) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1543675923) (lf 13825064965) (lf 6494001599448057430048) (lf 1543675923)) (node (lf 105015642841239) (lf 102260219002908) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332555817037) (lf 1144009971320176686) (lf 53332555817037) (lf 53332555817037)) (node (lf 8121032793) (lf 5682263784414951669772) (lf 8121032793) (lf 8121032793))) (node (node (lf 12483518610) (lf 918829990421299246) (lf 8191345257408394657840) (lf 12483518610)) (node (lf 140200551833775) (lf 138550008840236) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025179297) (lf 7896044233139708969014) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195149) (lf 8117450174931155845132) (lf 3195149) (lf 3195149))) (node (node (lf 3825606697) (lf 1116994971095728186) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 123159127523406) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 963882476215369804) (lf 614443) (lf 614443)) (node (lf 3522875) (lf 693635711844433940) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 8117315071340380995604) (lf 1138821)) (node (lf 11745452195) (lf 1117005966212005966) (lf 11745452195) (lf 11745452195)) (node (lf 44535523106831) (lf 139652339056726) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980517101) (lf 1035941170838667342) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476885643) (lf 3506559) (lf 8191246163922941165590) (lf 11476885643)) (node (lf 132503030833297) (lf 819749693805658140) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441649815) (lf 8486466138791496826924) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 9372081028500401651824) (lf 2056371) (lf 2056371))) (node (node (lf 810731505810817156) (lf 16644087928) (lf 8117459193125526880288) (lf 810731505810817156)) (node (lf 12416639129) (lf 1135020364117164060) (lf 12416639129) (lf 12416639129)) (node (lf 138553499295948) (lf 7600896326860307644468) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072827) (lf 5903651734897633214476) (lf 2072827) (lf 2072827))) (node (node (lf 10625756950164750401552) (lf 918833285130780677) (lf 8117459212916736180292) (lf 10625756950164750401552)) (node (lf 11953832472922519257092) (lf 117659824472116) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 134156257886372) (lf 1080963973643976758) (lf 134156257886372) (lf 134156257886372)) (node (lf 3244321) (lf 8191029986742780477454) (lf 3244321) (lf 3244321)))) (node (node (node (lf 172037) (lf 3391835) (lf 8191210134026410508308) (lf 172037)) (node (lf 11879686309) (lf 139646903238740) (lf 11879686309) (lf 11879686309)) (node (lf 1071970524325265550) (lf 136355548954736) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927727) (lf 1080981565829988436) (lf 7449927727) (lf 7449927727))) (node (node (lf 9961448974183116652550) (lf 6040027141) (lf 8117306067439661121562) (lf 9961448974183116652550)) (node (lf 12550824099) (lf 95663551791132) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603545) (lf 810743596075876398) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023543) (lf 84669039771674) (lf 2023543) (lf 2023543))) (node (node (lf 1677910037) (lf 837764097616855084) (lf 6789194543922755797030) (lf 1677910037)) (node (lf 12550824091) (lf 136347495645212) (lf 12550824091) (lf 12550824091)) (node (lf 12913288357932669026382) (lf 9298086853637220974644) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 140204310257855) (lf 720652911562194956) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10773096719422698307588) (lf 100064484294710) (lf 8560280160873489334360) (lf 10773096719422698307588)) (node (lf 1646665) (lf 131953610063926) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 927843783457488954) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440943) (lf 8117360104038119899150) (lf 3440943) (lf 3440943)))) (node (node (node (lf 139271) (lf 3457387) (lf 6125012669280108625942) (lf 139271)) (node (lf 97318524510351) (lf 1144037459110920197) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 810742496564248620) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 1144046255204073556) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435957261) (lf 11678031918) (lf 8117450182627737239578) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 837769590141796380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9150593986187843141784) (lf 8855355985369596788782) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114783959) (lf 990896378270679102) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563877013) (lf 1135001672419213317) (lf 8117396151526836600880) (lf 14563877013)) (node (lf 69823216705583) (lf 98967589650476) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332689952801) (lf 8486511179185817124916) (lf 53332689952801) (lf 53332689952801)) (node (lf 8121098337) (lf 8191147079233580695564) (lf 8121098337) (lf 8121098337))) (node (node (lf 8486285992611741450374) (lf 927843783054671877) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 13690896460) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803241) (lf 1080966172667232314) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473719) (lf 8560289127390813863950) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384593) (lf 3449251) (lf 7305658333195195957270) (lf 1384593)) (node (lf 26941189365777) (lf 12080021532) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400518164) (lf 837764094328520748) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958515) (lf 1135030259721961562) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 1089620) (lf 7305703374689027883040) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1080966172666970140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605909) (lf 9298194936729743179822) (lf 68725718605909) (lf 68725718605909)) (node (lf 113643491687329514818043960) (lf 6789068428839538032652) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 18143888236565) (lf 963865986695086126) (lf 8117423177522647384120) (lf 18143888236565)) (node (lf 1564833) (lf 102266258800686) (lf 1564833) (lf 1564833)) (node (lf 1013431976714764448) (lf 9297996782744185028662) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244303) (lf 999876089399083020) (lf 3244303) (lf 3244303))) (node (node (lf 11879653543) (lf 112155823800325) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947084) (lf 138552290541646) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941707) (lf 1080976068271833164) (lf 1941707) (lf 1941707)) (node (lf 3547567) (lf 8559982885914686996500) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 7305631310497920057364) (lf 90119)) (node (lf 15637749925) (lf 1035940073407561804) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629957) (lf 15435874388) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056363) (lf 1008918473160212556) (lf 2056363) (lf 2056363))) (node (node (lf 7379454317793767374980) (lf 3391869) (lf 8117360108436166410262) (lf 7379454317793767374980)) (node (lf 11216124826914660876304) (lf 688156) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232641372183) (lf 927836086876094508) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 1135043453861691482) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 1106010) (lf 7010591498306157215776) (lf 12013723795)) (node (lf 1515577) (lf 1008918473160097820) (lf 1515577) (lf 1515577)) (node (lf 53332555767885) (lf 7527091336166825705524) (lf 53332555767885) (lf 53332555767885)) (node (lf 136904835801273) (lf 8117234002149041668108) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51129237069837) (lf 1080959575597105157) (lf 8117540271112959230008) (lf 51129237069837)) (node (lf 12416589985) (lf 123156980039726) (lf 12416589985) (lf 12416589985)) (node (lf 811075) (lf 927841584836886582) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 8560289126291302236172) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3539285) (lf 8117360107336654782484) (lf 1204359)) (node (lf 6862972516324592599178) (lf 6040485893) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929465414) (lf 16912449626) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941677) (lf 1008919572671840334) (lf 1941677) (lf 1941677))) (node (node (lf 80999653353768227677749252) (lf 229381) (lf 8191345243114743496726) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 963864884028997660) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 1135001672419590188) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131093) (lf 675621314609987604) (lf 8121131093) (lf 8121131093))) (node (node (lf 10256777027746147745798) (lf 17046683653) (lf 8117540257918819696672) (lf 10256777027746147745798)) (node (lf 16711622825) (lf 131948912214044) (lf 16711622825) (lf 16711622825)) (node (lf 138553499295948) (lf 9371783757939645825076) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050675347548) (lf 7010456379322219577356) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2617548835) (lf 1080962875541815348) (lf 990900775847329862) (lf 2617548835)) (node (lf 56630687948871) (lf 136351522422836) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 9371954895824997842998) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309861) (lf 7969687072256372719630) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1351813) (lf 3277151) (lf 8117459186528457113620) (lf 1351813)) (node (lf 8707655931444491223180) (lf 1144031962022789206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 139654889193596) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 131948912263252) (lf 17114734831) (lf 17114734831))) (node (node (lf 927820697673220230) (lf 131948911755269) (lf 792718202181648410) (lf 927820697673220230)) (node (lf 64324987297813) (lf 819754091852234780) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509769) (lf 6863008546213539004462) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800679) (lf 1130500274231050272) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410069) (lf 94563637493767) (lf 8560081975002093977638) (lf 3825410069)) (node (lf 2072763) (lf 1135030259721961500) (lf 2072763) (lf 2072763)) (node (lf 123160269340878) (lf 1116991671688134708) (lf 123160269340878) (lf 123160269340878)) (node (lf 1148555359906676926) (lf 738667310071709708) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1368103) (lf 1035927978779656246) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 113262180548666) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803303) (lf 963872580610719802) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260721) (lf 8191210130727875624974) (lf 3260721) (lf 3260721)))) (node (node (node (lf 598057) (lf 3457393) (lf 8117261029244364079126) (lf 598057)) (node (lf 96218744414351) (lf 1135039055815114757) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134467) (lf 8855247897879028072492) (lf 14430134467) (lf 14430134467)) (node (lf 7583965233) (lf 1080981565830021206) (lf 7583965233) (lf 7583965233))) (node (node (lf 10805715087) (lf 12214255621) (lf 999883785980477466) (lf 10805715087)) (node (lf 34638307581975) (lf 1008906378532012060) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 963865983540953134) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9372063017957162926262) (lf 5903597691702104670220) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 32437539397651) (lf 1144008871808172039) (lf 8560172052492199690288) (lf 32437539397651)) (node (lf 12819325103) (lf 11543412780) (lf 12819325103) (lf 12819325103)) (node (lf 6510321697) (lf 9298239976024551850036) (lf 6510321697) (lf 6510321697)) (node (lf 3514795) (lf 8117396131735627300876) (lf 3514795) (lf 3514795))) (node (node (lf 2751782949) (lf 102260621656069) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 131955086458956) (lf 13893214411) (lf 13893214411)) (node (lf 893003) (lf 9371954898024021098554) (lf 893003) (lf 893003)) (node (lf 3309881) (lf 8117243013746342936596) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 155659) (lf 3490125) (lf 8191075026037589147668) (lf 155659)) (node (lf 1400875) (lf 1117004866700378188) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 17046683732) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389533805) (lf 1135019264605634636) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 3506557) (lf 8117396137233185439766) (lf 9597722763)) (node (lf 132503030849705) (lf 15435874332) (lf 132503030849705) (lf 132503030849705)) (node (lf 103367511432038389123694614) (lf 94564040474668) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056437) (lf 9371981940512506298464) (lf 2056437) (lf 2056437))) (node (node (lf 7748434236364146507923) (lf 15435874311) (lf 855771895499833376) (lf 7748434236364146507923)) (node (lf 11511025036863824265240) (lf 1144026463994478620) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555702301) (lf 819754094268170292) (lf 53332555702301) (lf 53332555702301)) (node (lf 9187586568371679461560) (lf 6124994649384040972300) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 51129237020685) (lf 1116988374160179246) (lf 972881979022901310) (lf 51129237020685)) (node (lf 5570617411) (lf 138550143057966) (lf 5570617411) (lf 5570617411)) (node (lf 16443580613) (lf 1135007169977679926) (lf 16443580613) (lf 16443580613)) (node (lf 3293463) (lf 7010429358823966933006) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3473751) (lf 828743700665794580) (lf 1335435)) (node (lf 11068532859376786292772) (lf 131948912214021) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 113813078204559) (lf 136354475212896) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 1144027563506221134) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 98959536390149) (lf 6789122479731647971354) (lf 112711552868493)) (node (lf 12282405043) (lf 1080958476085461020) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 8855473077860397006892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852433461) (lf 1130500273425743892) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145171) (lf 783720902088310828) (lf 8117360116132747804708) (lf 118209782145171)) (node (lf 11585104751532957909034) (lf 1035945568885194780) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701915) (lf 918833286070501428) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089087) (lf 8117261023746805940236) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 1144013270325116980) (lf 8560289158177139441734) (lf 11476983971)) (node (lf 118211393151171) (lf 112162400469046) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143297191) (lf 9372062982216054931510) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309863) (lf 7305631307199385174030) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3424615) (lf 1044916484390387732) (lf 319495)) (node (lf 34637904994319) (lf 136347495645189) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 7895990184446622285868) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 1080987063388209236) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 139646903238684) (lf 8560081968405024210970) (lf 1187857)) (node (lf 11363716797751741415444) (lf 98961684070428) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 136903762043033) (lf 7600896323561772761134) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986798647) (lf 96763667677232) (lf 7986798647) (lf 7986798647))) (node (node (lf 5973155865) (lf 1035922481221517356) (lf 855775194034716710) (lf 5973155865)) (node (lf 2072757) (lf 1144040757645852700) (lf 2072757) (lf 2072757)) (node (lf 1843297) (lf 8855401024664405458996) (lf 1843297) (lf 1843297)) (node (lf 8523849825) (lf 747674509326467084) (lf 8523849825) (lf 8523849825))) (node (node (lf 88858040197222780681601030) (lf 1116992772072472630) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094345) (lf 123157785346106) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915945) (lf 1144016568389894202) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424565) (lf 8191237152325639897102) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384583) (lf 3424627) (lf 6789122477532624715798) (lf 1384583)) (node (lf 7010555477762724118670) (lf 1144046255204073479) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 7896026213243641315372) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587504) (lf 9371954913417183887446) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879587985) (lf 12483338298) (lf 8191345245313766752282) (lf 11879587985)) (node (lf 101717107957911) (lf 1144014369366392860) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825607806998102042) (lf 1144009971320127534) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66528440164409) (lf 639588118269378572) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 50031738707979) (lf 819750798618968110) (lf 990888681219424304) (lf 50031738707979)) (node (lf 17114325167) (lf 126455380754476) (lf 17114325167) (lf 17114325167)) (node (lf 6510223393) (lf 7527109351664846848054) (lf 6510223393) (lf 6510223393)) (node (lf 3260681) (lf 8117423153333391573004) (lf 3260681) (lf 3260681))) (node (node (lf 3288670245) (lf 1080966172666970117) (lf 3288670245) (lf 3288670245)) (node (lf 13893197963) (lf 13825114190) (lf 13893197963) (lf 13893197963)) (node (lf 909355) (lf 9372062984415078187066) (lf 909355) (lf 909355)) (node (lf 3440955) (lf 6493947549655459119124) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548883) (lf 3178833) (lf 6789149498030877360148) (lf 548883)) (node (lf 3959775243) (lf 1144026464464650316) (lf 3959775243) (lf 3959775243)) (node (lf 1062970472097415308) (lf 131955757547606) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8389500973) (lf 9371981929517390020684) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403045515) (lf 3408255) (lf 8191210135125922136086) (lf 10403045515)) (node (lf 11879686313) (lf 17046683676) (lf 11879686313) (lf 11879686313)) (node (lf 135804653084887) (lf 1144008871808499756) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 9372081019704308629600) (lf 2023635) (lf 2023635))) (node (node (lf 83418980732527781374738436) (lf 16107044871) (lf 882793493264105504) (lf 83418980732527781374738436)) (node (lf 12416639157) (lf 1008919572671741980) (lf 12416639157) (lf 12416639157)) (node (lf 68725718556701) (lf 9297978767246163886132) (lf 68725718556701) (lf 68725718556701)) (node (lf 1040507) (lf 7969669056758351577100) (lf 1040507) (lf 1040507))) (node (node (lf 10478164982626875768844) (lf 1144009971319816197) (lf 8191345265104976052286) (lf 10478164982626875768844)) (node (lf 14161600707) (lf 112162266251316) (lf 14161600707) (lf 14161600707)) (node (lf 134156258181284) (lf 9150548930943806783542) (lf 134156258181284) (lf 134156258181284)) (node (lf 3522845) (lf 8117234003248553295886) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597603) (lf 3277145) (lf 8560117993903508357140) (lf 1597603)) (node (lf 11068532859376786243596) (lf 138546787287045) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 131406606491791) (lf 136354877866086) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584210991) (lf 117653784674388) (lf 7584210991) (lf 7584210991))) (node (node (lf 918828891447050372) (lf 102263641554972) (lf 8117288053041151606810) (lf 918828891447050372)) (node (lf 12550856883) (lf 819750793317302300) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 6715425586424339398702) (lf 1777753) (lf 1777753)) (node (lf 2072821) (lf 1044916484390543380) (lf 2072821) (lf 2072821))) (node (node (lf 963870386017198214) (lf 819749699107340332) (lf 891802891542118436) (lf 963870386017198214)) (node (lf 94905178124557991190806554) (lf 1144031961552699420) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451415) (lf 7896134304032744914996) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523604031) (lf 6789122472035066576908) (lf 8523604031) (lf 8523604031))) (node (node (lf 29140078338083) (lf 927841584031383557) (lf 1044956066809086032) (lf 29140078338083)) (node (lf 8486466154191170060422) (lf 12214550582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108013067185733798) (lf 918836584605384762) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3457325) (lf 8117315068041846112270) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3359083) (lf 8560280123490093989908) (lf 1368199)) (node (lf 91277957943849737030778894) (lf 1080987063388209157) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901350691461298487312) (lf 9371729710346070769708) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16040714415) (lf 1135033558256894036) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957263) (lf 11543085063) (lf 7969849208440028119066) (lf 5435957263)) (node (lf 12416622757) (lf 1035926877187244060) (lf 12416622757) (lf 12416622757)) (node (lf 1008925627905540248) (lf 8855274920576303972398) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712130775) (lf 1130524464560963632) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563877015) (lf 1080958476085460999) (lf 990883183661285414) (lf 14563877015)) (node (lf 1564735) (lf 1144050653250650140) (lf 1564735) (lf 1564735)) (node (lf 6510338137) (lf 1080962874132348980) (lf 6510338137) (lf 6510338137)) (node (lf 8389599345) (lf 792710505600253964) (lf 8389599345) (lf 8389599345))) (node (node (lf 127005875298467) (lf 1144014369836744758) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012103) (lf 138550948364346) (lf 15638012103) (lf 15638012103)) (node (lf 16712016073) (lf 9298122885732774887482) (lf 16712016073) (lf 16712016073)) (node (lf 3359031) (lf 1044913185855504398) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1384581) (lf 3252619) (lf 8117288050842128351254) (lf 1384581)) (node (lf 8781505959783715618958) (lf 1144052852743716988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632852) (lf 8855256905078282829868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974965) (lf 9372026971011221946454) (lf 974965) (lf 974965))) (node (node (lf 1812111379) (lf 13825515598) (lf 6789149504627947126816) (lf 1812111379)) (node (lf 135802505322663) (lf 963872580610506780) (lf 135802505322663) (lf 135802505322663)) (node (lf 68725987057755) (lf 8486511175887282241582) (lf 68725987057755) (lf 68725987057755)) (node (lf 8121032761) (lf 5903624713299868942348) (lf 8121032761) (lf 8121032761))) (node (node (lf 12483518602) (lf 95663149137925) (lf 8560280138883256778800) (lf 12483518602)) (node (lf 1144019321196298414) (lf 139649520484396) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123709890961569) (lf 8264979114614571089974) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244301) (lf 891789697402585100) (lf 3244301) (lf 3244301))) (node (node (lf 7046832169) (lf 1135009369605242938) (lf 7046832169) (lf 7046832169)) (node (lf 51132458639373) (lf 126457662455886) (lf 51132458639373) (lf 51132458639373)) (node (lf 109412288176133264657432618) (lf 112156226519116) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3162431) (lf 7969687075554907602964) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 7010555462912068419604) (lf 1204357)) (node (lf 12550791339) (lf 1135020364117164037) (lf 12550791339) (lf 12550791339)) (node (lf 52232238784527) (lf 15033172058) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175177933) (lf 1144027563506171982) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624369291) (lf 3539327) (lf 990874387568263190) (lf 13624369291)) (node (lf 16174686377) (lf 837764092583575580) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415255) (lf 8855401020266358947884) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 9372081032898448162936) (lf 1728691) (lf 1728691))) (node (node (lf 98966046916740) (lf 16644104312) (lf 972865486348484640) (lf 98966046916740)) (node (lf 16711622839) (lf 117653516222492) (lf 16711622839) (lf 16711622839)) (node (lf 15034196172) (lf 7896044232040197341236) (lf 15034196172) (lf 15034196172)) (node (lf 2089211) (lf 6051225687487578062860) (lf 2089211) (lf 2089211))) (node (node (lf 1297089471455625232) (lf 927840484519739397) (lf 8191246189211708604484) (lf 1297089471455625232)) (node (lf 13758931139) (lf 12080332852) (lf 13758931139) (lf 13758931139)) (node (lf 1892455) (lf 1144014369366687798) (lf 1892455) (lf 1892455)) (node (lf 3277089) (lf 5903651735997144842254) (lf 3277089) (lf 3277089)))) (node (node (node (lf 303109) (lf 3440987) (lf 8560145015501272629268) (lf 303109)) (node (lf 97318390243469) (lf 117653784674309) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770998050958) (lf 138554572243056) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8523735119) (lf 1135024762163740756) (lf 8523735119) (lf 8523735119))) (node (node (lf 9961593089371192508422) (lf 8926216220) (lf 7010510430214329516058) (lf 9961593089371192508422)) (node (lf 12550824083) (lf 1008901980485435420) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 810743596478529582) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523817079) (lf 137999044706330) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797335) (lf 837764097751072812) (lf 7305703377987562766374) (lf 2214797335)) (node (lf 12550758555) (lf 138546787336220) (lf 12550758555) (lf 12550758555)) (node (lf 123710025162959) (lf 963869282075836468) (lf 123710025162959) (lf 123710025162959)) (node (lf 140203773386943) (lf 7969714092754625363980) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10773132748219717271556) (lf 963870384741597238) (lf 8560289170271767347292) (lf 10773132748219717271556)) (node (lf 4899528773) (lf 136351656640566) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243881) (lf 927843783860142138) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457327) (lf 8191147080333092323342) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204807) (lf 3506539) (lf 6493947550754970746902) (lf 204807)) (node (lf 97318524477583) (lf 1080990363332509798) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 7896017206044386557996) (lf 5839167571) (lf 5839167571)) (node (lf 7584194609) (lf 1135043453861691476) (lf 7584194609) (lf 7584194609))) (node (node (lf 3288604689) (lf 11678048302) (lf 891797393983979546) (lf 3288604689)) (node (lf 1499191) (lf 927841584031383580) (lf 1499191) (lf 1499191)) (node (lf 1117015867454455960) (lf 927837186387722286) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114783927) (lf 138003473989712) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416458905) (lf 1135001673023848492) (lf 8560118009296671146032) (lf 12416458905)) (node (lf 69823216672815) (lf 100067101294636) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338081) (lf 8855446060660679245876) (lf 6510338081) (lf 6510338081)) (node (lf 1729451534465237088) (lf 8560081960708442816524) (lf 1729451534465237088) (lf 1729451534465237088))) (node (node (lf 8486322021408760414342) (lf 927843786745823290) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 117661435084876) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 1135009369000984634) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3178809) (lf 5903633724897170210836) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646737) (lf 3539321) (lf 747680006884605974) (lf 1646737)) (node (lf 62125695688749) (lf 12214255644) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 7896044227642150830124) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 1144037459110920282) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 1106004) (lf 792721500716531744) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1144016568389681180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294557) (lf 9371981913024715604014) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905775456473) (lf 7010429357724455305228) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143888236557) (lf 1008901980485435397) (lf 891813886658396216) (lf 18143888236557)) (node (lf 12819308705) (lf 113261375242286) (lf 12819308705) (lf 12819308705)) (node (lf 123709958095008) (lf 9371783759039157452854) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260687) (lf 1044912086343876620) (lf 3260687) (lf 3260687))) (node (node (lf 12416524455) (lf 112159246417996) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939107644646129676) (lf 139651802185806) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941675) (lf 1135019264605585484) (lf 1941675) (lf 1941675)) (node (lf 3195205) (lf 6125039689778361270292) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p32787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ca4975c5150a063922594cb2909f62cfa821d04321ba060c7ba52e986ba0d644eb52cf926e24bc1ac893c8fd7161431e86cf0fd5253e4a78937125e24f42c2863d0d9e073410a92ce8fd707342d247698ed21faa973c69109261c32972c29b0436091a971c6d325894b863e887b790d21eda96fc3e5238d4746856900103063cd2855c64908813ffe10a91d09e6742ac79981831ffd4b0e2e386d525854b763248670a5b7171c96cc6450cd94b5e232853709d120564348814a56f011402392b6a5ab0b0435052b58d6a4ad2969c71b042a0d6419752d18086011c1458219048d4b3e2d292a9065d4b363028670a5971efc3f851eda3da1a2a964c53f0b014ad60228047055e4ad2963c31f06ca0bf2962c6470e854b0e32285b4a5831b5c2648708a57f192c149866ca57b0c7c36c870a909f213c43e8812a5770adc17e52b98d6617442ca52b7864a0b7295ac31f05b91db643b876d00d14ace22c8835906a01a2419c8330f0f22043c352b189a6021a955c851108121b6444886d0d1506760ce8e33a5561e2a713c4f71c4d381e72185131c0d389e28084fd1bf1389607a81269c47388c295852d0a5e3892711ce231c6614d47374e238a6e14e47114e219c4e14ec73245078a6214cc71044f58a0e13d470a84fb1ca113d627984f51bfd141e73e8e0f0a0e3922957c28506264ab63f187c49b631b1c3678db09a2f0aa41568d168fb721f43ed486f90fa21bc34547cd91121f323bcc8810ef14aae43b879ca55321443f8482f8d9a122441785a28eeb220c3ba52a7852647fa077c16101de021a952c6012547174433552a18bb619aa94fc77511061e2294ec81f08ed4a6e3f687d8906b4a6c3b6445b88b620d494dc87710311e8e43b87a2a5330a4c1c448438e4205d20bbc6c90a6e1194274884310961fcc44e83330bde1ce20bac177005a05d294bc2a1053e021a94ac21306654a4e3258274a52305040a7848aa51f0ccc94584eea51b0c1417e810502aa04ca932c71f0caa4992945c7f50ffa2112944c71f0db619343a1482d90fa20b242cc635088e17dc42c8426a3b71c6c0b5850323b54a1e3fe87f4a50b1f74428c86910a148fe2fb923f0fe148f638d835b24794a0e8f18884a4871614921528181d2031a93fc3a70b45477e2878619014a477a93ec721056e0d941a0527b87b6021a3b7c76f00d11f8e43b87e290b3216444488108fcf21243f347698ed21ec293cc61f0cd512ce3908647096549de325867090bb21742fb52758c8e1d026a3c64b04e1221e3558d468ecb1d944435273843e182a92bd2570c1520ee44a883aa4e301fc04181a4a4df192433544d98c8e1d1a09cc1050271135626a808309b149b61a3852089670da43a344ad89661a5c256526b87de0fb401c45a78b0a169a934c64f07621b842dc52678dba1d02932c3730e850dd61ba8742a4c708040fd8596a4c30ff491a88090d0a215e3b488570bed1eee2fb825310b222243dd525f8e4e49762fb8885112a215a92dc80f10961ee23b3c76710854966444883ca4af0fac1f48038a3c3478441e5255806a05ca929d24711312036434880ca4a3184c223924f87c202941fe524d88c213ec273524b8d6e188c2cb5249843e09d23dec7bd248f21f44275245842209fc12951cba39617da921c3a70b4d20be4288869105d49062fb8841247f21a442e51dda3ba1ce291ec2ad065d48ee10a82ad066d48e60ab8130a46f117c244523589ce0ff441d8895101145e6333866122f148ce41d889511091efe43487bea4631c5c10a835d04ae1ce43df8869113548be06680cb005a01ec099522d81ce03a41c4522b83b619440ef5229862601a43f2876f90c61dba913c2bb0d42042417f522587220ed2058c043048202c23c1c78311061e6a081c0d90335040608181010d41488e32580b90162187c04a82210c15488615782fe8233011415782bb0231487e02286b50241471637191c4a43b124424b86a0a43715a43338458a43301140ad8086a41716b41eb920aa42f16bc3055115a22a0f041df9116a22b446c1e39114a38706bc113442d885a470c1db83910819470e1e9840c885b10b48e152158e42086c30552138c9e48461f3860aa417015c905520f83ea0c3a906c0ff02b60462905c1df006e0eda250c4a509421a82904c05907ae021a892c6630cce4492903c243240b010c05847a191061e82900c0572401480e0fd80570352077a900c1df0042021a8ffc05703fa0782400c881100147f638f86d323ed47ee38a91f909d60cc441d867d0ed2221439351f98e2a1fac3f987690ece221442184e909d619ec2f38726a3ef19541b7874283271c6c1f1816b03261da43f5883b23b70cd434484ec83271e4440491db032547d61938329010d47ce35587170d92117c8f8d1ef0e4e22143b487eb10d60cbc2f9868aa3df178c2f4868b065e47b6437887d0fdd47ae07e811ea3d31ed440591d30bea0ffa8f3c07b09ad479640785f70ece217a8f1c8950fd547863b28896a3bf11141f083fca3a718648e951dda3aa0cca8edc56f07f947663c588770ef9475e1ec8708a3ab225c3f6c8890fd9474e0528234a3a30aa419751cf87b6177a40bc7791102205a8e6c5f7112e472e4448858a3930ab419a51c78e32118427e84e69127225444951c58ca207642dc51c3872a0eea8e0c6df0e91) (ReplayFast.packedGroup 6 0x4e560a98130a6db117c9b6539383864e46313859ca71f0aa419a538d8cae182a9c5c8390fdd20d615886a088ab20d422a5389813203329c3c09324094e160af8086a6ff1b549bf538387260e8a9c0c6db0c9a1d0240cc6af10dd1ff63fe8818a6ff17149bb537d8ece13a29bbc5b30b6e17e4328926326ee076a9bdc1ad03894de6089847b0e4e2094447522b8daa1714384870b096e0c9c24483a50b6616dc2fc922b26ef06a42cb537587220eca99dc51b26754dce3ff839ca6e308040ed536fa4b2139a9b6c4bb09114dae31186b70e591c4e2eb8712874318941d08594a6d31d9c43053418c464d029b3c09701894d96358930f07ba1c3292fc3e124bd4d8e082936182aa04c29afc03507694d760d191f4a6b709d413b821d03bd4d6623284bb238e4d5e244882d107d4d569a584eaa6a7025c06653518ed61f24142534f8a3615fa9a6c89724b2216a9a5d2330e4d4d2630b8726a68f07e40f58888a68b04a49a1c7870ec54d0635b8594a67f1b5c267933d8d661c3299dc6290e594ce604b9280a66f025c06353358aee1c42999c3e708714cc632a932f8da61d02148c291051a021a996c5bb096e1c42995c65524cd4ca61b793278caa1d1a992c6dd23ed4c8e10a872725060cca990c65324cd4c7e24a84dca63b1194280931b87c6139a988c6530a861d0292fc715042a497a914c1f524514c3e358870aa617118414cc3e509cd0a5e14c8297010d4bf623992f5904220fa973c767238d4b960828130a5af1dac3e48286a58f12b4255846902614a5610a8336a51f082c2ef528d8da6194c3a04813902620b4244527f81d2032a930c21110b910ee301843aa49b0e441db5245907e13a291dd1cb1099216e1f1885a929f4b3c4a752358e3249820c9c503032548c60289310a45f1c6c947485987c22162911c719246947c638a91f0a437014c98751ef85764bd2417c585105d476e1f191daa3934bbc94641778e3605da7ffc043244517962f291ee9c4b1b3493f48a18c8248c2216c059085922561e6921a9113161498548838d2e4b9a1bac71f06e922060c592fc90fb1c6c7ff487b809a389243bc62125c921d615b92c690e71c5c96b48718e364a52434c6372489219e02a922e90c70d6491d485b8e324932090c04302410cce38d8332822b00f408a45a38b0a168a0dec03f037906fe01f81be837700fc0dd439d80820e72055c03b0155029e01d80a6815300ec0544129809a04a2093c04d024d04ae026812a824b013409240bd809602f205fc04b017d073e02781ce822f00f408b484b8e3647221d4c05107510eae02883aa8b4b16142d247b391121eca414c89510b5206e44a88288faf22543eb401b90c6006a3d6c8630f591e9643187a48f8f218c3e3477f90c61dfa402c8631035200e43188048f5721dc3d5478b90ee1e2a3fec87710051f563fe87d48f2f1ff43cb4831909620c2412c84b1049203e425880e8f2b212c3ca485d90d2217242ac86910cd20e643e887a8f9f21f43e7482190fa20823fdc7fb107120763fd881c900f1fec4034849909221523fcc8490ff11f2642487c88f5f21243d747a790921e9a435c84911411ffe44187fe8ec322043b047f791021fda3d4c8810f511a2e43a868a90c321cc345485f90e21a2a42dc86b0d1517de43085f68ee7217c2fb477190b617da034c77300d11dae3b880688ec71dac034401b8ec6006a8eec35d0c821c5c0b5821523b91fd63fa87fd113e1ce241ec897111220f4277432f8e360cba19bc71b066d0cc638d8330866b1c6c19a47278e2a1c9a39cc7170e7113ae38c84ea89df1c6427744e78e32139a274c71909d113b638c84ec872b01641ca429d8c420a7291cc05524714b8e38f92e2a58b1c7c96252b78d6a4ada940c05325014c6630f92dc89b31c7c26c52758e3e49d2933c71f24cd48ae02b922a816303b4058522580b2489209cc05502714836022920ca417080490553178122481a8fbc71f23ed076e02b81da83bb015c0ee41df80ae077a0f1c05703c50ede02c83b6877701641dd43b580b20ed21d9c05907650ee602c83b88e8b1c7c3a247438e3e1d0a3a3c71f0e8d1d0638f87408e931c7c3a451c18e3e47020f0c05703c10d063908340816f010c05b40b3808602ca08fc045023d046e022811a8193014c06440cd80a603328f5c04523d504ce02a8132826b015409a413780aa04da065c0530195031602980c4818f014c06340b5808602d205cc04301710476022811c826301540985315808a04820e2c04703890e8e02483a28e5b1c743964ddf8e2a377a980c71526014ae630d92b8a5a31884968531386d205d23b0c76100354c4607183c125654c3e0628099261b026c305505b876e0e5c3504f0d9e1a3f7c0c1905aa61718e42d24395872a0ed2984c05300ae09ca6efc7190e36377a983cbfd0a76306a982c6b30ba21c22981cc310a5e309a980c7190e2e3a2a97fc0590959475e043920900a6110214ec29d25b91c4e35991d70b291c46388868d0e254ac659485829bff3dbc81d818922252ca626892b0961b2ca45868dff09fe383a97ec17d03123cba97dc15702aa1c3297cc64925ef0f9c21f52f5a5de00cc08281dd06094bce979818b031a3c22979d05503123e0a978cf39200a063c88952ef80aa015c1824f9f9f3e3b9c0c18f88a5db009401381729653)) (q (ReplayFast.packedGroup 6 0x3102a8cc0ff29e5545e00e8025010d5456080811aaa270f0420d8452aa2301ec03f84deaa1f21b442685a6aa1b003c054550b88120e8aa84c6d70daa0edaa83c391249a0ecca82c64f0b6903de0a280f6aa07024c04a860aa9fb1264a7e54b183f652c2a80c41d017d53fe03e8085016a00c41d154fd82ae4ffa990ca85151614e454b4e2781ca48123a4c6530e91381e2a2932089eb17a427a4b0d8c3649ba27ac4f51c0e14242868df68bd3389c27a442f961a099421785170a262c12217c265164214646fb42658a0a13f42808b0284bb10bc21a860a846f0974132860a845b08b42f48236872b0f5c2d68394a9f7055c24c8132a9f3013ca7bc76b0fce0c3a91cc105247153d60f882e3061d0eee1dc83bb00fe00c406454f382ba046aa78c4330765479e03f91e6a9df077401780c4800b200c3b78005075152d606f94b4882b187c20a54ed811a02f2a75ca9715020d7453d54e9827a03d40924015802a06eaa73c0e5011e0312a72c15d09bd538e0a880fd02355386012806b0165533ea67811aa9bf1e3409354dd82b24c52a6dc7950fe5536607f811ea9af1de405e54d58f32534e3c3812488ab106c22a54d1a3c61f2aa67c02d0165533609f8126a997037c96b54c9866a531e2fa84eca98b4bd423b54c38a56119427454c182b64c52a5fc1df04e152d63b694b490cb21943344e218e5e388c7105231883a48c2a5ec845250e0cc2a5dc3e509d5070e35d81c2a9731ff422954b78c4e1652a5ac79d033d52ce0ff81dea96306a40e254af81da4812a56c2b70dc60bfaa55c5b926e216caa54c59d040e1652a53c6d3292152960739366a94719cc1c38710a94304c4256549f8c8a52762e3866aa937191ca4854998db20bfa9dbd31d0a024edaa4bc71109a2134c33ad2970ce719d42fc86729c4b1614712549582a604caa49c661084d52461b48742a91f1b743a2548d86d24f129f0c6d90e424f82a45c1dd05f9029e06d8283014e1dd43e154898dc216caa43c5c30c8a19aaa42c4cb0b01520e3239266a90315049c0547f90ba217aa3ec54327014fa636c93e8a8e7150c9464ac3a8fa51cc561470f8b8a1c3aa3ec6ab157551cea39834f156951ee18384b70e1951e61d3882ea8ef06d42ce547584260cbaa39c6af157551c61098a98a8df1b8c350546d8352076a0e1c627038551a6a358157026648e424982f528d151ae083810928d31c0c37f86a0a8cf042408386a0a8cb023c0729205016650fc062944f87ce195ca274807900e1e02a31c65104e15186019802f01ce054c06281d50261105e2fc86030821103e20b85fd081d1e1620584050c15045608a830f0fce1e12a2fc159023548461d186252421517601d80dd0ec516ae2d5849b076d045e2ff8609082503de07b817d022d516e30d944a88831aec2ce443b8876110284ec051009a4272a2cc64d0e91515e2ef945581021372a29c125002a073aa28c5f90c06104aa27c62d27b551360b084dca8971c1c2ef5449855e50f219ec6df0e890c0e371865103b216d217dc3030d320bea085c10b01220cf40bc544790a2217aa22c10b0d410bce07f811a85df0bcc17786a0908f1dfc4235443812202ca3bdc089017e02a43ba877aa8830e441d1543f811e0394063541fa4d6507aa1ec6d905f949ee024927a802f1dbc034878d100e04a400b83a8a8770f342b580e1256550e623586a09c93119422f8e48a86f0ab48f8543581aa034c87f4849811a02fa22bc0e101ae3eb2228c78b02490196228806508ad17063b588490b8150ce232845f1c9550c66a48d6b0d5e39826a4c6a70d5235229bcc6ad26f150be36091f0a49b0f4c926542d82ba4c52a15c16109ae01fc0d242ab814a065a0dbc2ab036e0b32a14c4b90226509e22f8476a84b03ac05c542382a604daa10c0e70195507e327860aa83b02440b9541b812e05caa0cc6410e71505e3e782caa82b0a9ca09c113059550460f9876ea81f1aac9dc526586e6087c9328699068150363559348a8170adc1b893fb27f9502610f8340a80f0f8c1ff5405822611eaa01c83b0f215006086846b006205ca35ac6d90d694ffe0828132a3df47bc0ee802f02e54ff636f83710e854fee3028340859f06d416753e1856e1a8235ac6b527c14fe60da839b0b394fde0898194a7eb01ec08d53f3814a0ffa9f8c11316a54fbe153886ea7db17d419b53eb8d061ce21bac6df0caa0dd29f4c31f0d621c329f3c6c110dd4f9615c81dca7c717a419a53e186321c329efc21904e94f7635d86a0a7b7086430553d988c213a29ebc7650e4d4f561f2864308554f4e19e86a0a7a349ac30553a182d64e829e7c4c9277d4f3631286bb0b294dfe359937ea79717c427353c98d5a4d229e3c5bb0fd54f163698744a4571acc91553c382d605da9e0c6d527694efe36b93b4a77b1ab439353bb8da64ed29dcc6150e4d4ea615693a8a76f18549a553b58d6a0c9438653b38d9e1b4473853b18e9e30b29d7c1510261070e0e18596a75b1b3c942c1cd0fd64a141744e9b8b0a1b3c4374e958e9e1d6474d4e919d221d643a58e949d233a6c3a78e90a4c3190c9304e598d4a1aac72c53ab905222129d4c2a71a494e9e2f99368a74b11942308e3ca7470ab419853a1a3f20cc29cfc157026d4e763ea868aa73707fc0f0539980fa02040d252ada55a0a1a9cbc33b02e9) (ReplayFast.packedGroup 6 0x215a1cfc037073e576ab25c2bb0071592627685f50665591e2fa833483b3076417e564582d65842a64c83b23c65322b21c02d0235500eb08940303295906ad89610ac7f1e543dc563d873611eab1dc17d21a558e6b1596378fde58d627685f110dd58ce0b58c28ac631b3443747bd84a61ef42d2562f8c9a1b6c2da562d897611da97bc65325ed58ae38d883f108a21bc94385f3066d58a61ec83a2ac2313ecb08562787ca13b2ac6c3e72b1a10fa0bdc03102f50e4e1c983db074558961f3841282f700d40bd5623837a05eab10c68710b94fbe36293eeab471614ad150c5814a18641194f55a03e43140c18f54ac3f186442e561d87ca13bab0dcc39178207345c75619a04e585e86581831eb558561b99408ac27161441455a3839a568ab08c4612c19583e869910d02fe3d9ab06c3e309d9582ea8180b2ac0303b405c55ff8bf2180c20652f1abfe58040c592f0ac131714b03c6d50b694956aed95e50745114e018925480d301a440e8452ac0b1acc2e2937f2c07165c2cd83d3072218941d152f1ac0206148564dff9bfe4bc40c5818d1dfd58067f78181200157fe880902702fa432aafed03321a6060c7b355fb82ba0472afcc1ff03b957de04284daabeb09c41378657266d57ce0ab8132a8c70764a3155f1837a05caaf7c51509fe38429f8d3f11ad14a06138928104f157b601880c6abd70af4ae28340abd3177c2cb54a9a952177c2ca55e789b6055c0b182faabcb576c04283db2bc9498e93181dcabcb07142cb55e38c2608caaf0c71908c221b28e7c597239e1672aefc627047a165c2ce83db251d57763688585074e534c43082e71062123aaedc59d295207122fbc3e30bee2174943884123b54dbe9b78896abb31d9c27555d7812202daaeac29b2ba7188433855d1842a0ab40e687dd85d2094c3df87dca657150499555cf84f619caae6c037072e0ad2ae5cdcd164e05ac72355c98da61d0aae3c3d707655716017803302e54d561f1850126a9570e2fc95c18d1a1d0aadfc62b0c8e0a6c33855a19a820f8c6955475855251d28f7d1ef03c1543e10595a0a9a71614a87523587c648d200bc3c3002d50ee0a094d2800b01440024115828e04520a6c14d28754d663619358a0b7016482d48598c222162911c3e32445521e3129486833b03e40ce54f5827e53d2270c08d09c1515e1ee9456a74314149d055b7855a56da15ac64d0569540606b9500aa9b0804aa6550787a6541aa2dc3dd28b5512e106944a9d2b1d6c74a55bd87b2136a44ac0e31129566e1eb959aaa3f0544a8f5549841a5522aa3c2012a8d542e1ec950aa8930c64a244e258c7638922d5c3dd0b5556ee30d9486a9af145ca06543581ae50d222bc0e308ad4d1e363934691131b1c444487b827a21ea43ac6d910e9218e38d88628243056409047c181aa0a14a6b87c09c4f023c713546d83f651b2adcc15905e5516636d9458a7271aec9c9537587a64dd2952c5fb254948961e99224ab6f084c1ad832e856b1b6ca5542b3856a0aca93ac6d324e90e862e983a0ab6b05ac27555b38a7213aaad8d28b066956be8f08738ab5b1744ad5c6b3257956a637185b8ab4f0f7426f55a584060712ad1c86d0fb20ba2ad0d2970bbd005e0288483002e0014001878d0251567e02681430ed956763598596a61b0884136930cab3716b41da55998bfa10faacbc4c90959565632b843cab2703b481e559181d24d9a40bc81708a5563e0b081a4a9db0934a76558d84d2182a015c02b0745562e3e3879eaa2b0574a8a86bb2859027604f809d0c150ace1598038ab1319241f3861f0c15561ea6882caa5370ab4176929b065d561636e92c4906b1c8441a55838bea17bc40a8851084e19842d155818c3e0f9c97c957f846e55f6074921aaaf71ac499d53aba77a0a9c9d555798d221a5c3864883895a1b5c44184aaaaef30745ff8535185155d638f86550c1509de3bc8787017e003c092426f84ee181413742558c6e0952ab9c5c5060555c62a0854317e15596ab295711809557636c955caae35594ab6d56d0a2e30c2749c7511d2555be2e38710aadb5594546556b8c4a104aab4c2b706ca5572ab2d5650a12142c54a556781ce4cdaab2cc0d0a222a1a949c2932525558e18b9220aac31a4c17f555f81d640f604892049ee33dc40c7903caabb0c7c17f555b9bf22c8c2898b069bf3146428b8df8aab31dbc41b84c4aa0b021404084d6a9a70c44a6987dea88b0ecca8283b6837b0434a224019803206f2aabc38b2a7555560d381ceaaa701041e3876eaaa30f540435501811a5402aa7c56f033d51be01981db03ba0aeca37554d8b52077432585deaa9700b4902554982c61c1c19555478b5a077aaa2c1830115550e1eb83b6a96f52dc0e25541881202caa9fc1630e0e0f7426d54d5a9aa066aa9ec6b328cd4f760759204908f0abc9ee455187220f4c1d1453d87b2135a270c0d7083e154427080bf108e14f2045c08b01511d2636e85450e9154ee1e083a8aa7330cc618874b185d067609f819d024d54de0a081f9024a0c4ca9ac7e70f1d54ce6168c3d0eb230faa98c5470a92194ca97c6df0e851dee06883f5083e1deaa96c08901a202faa95c5d12a53186c3365527a8ce04caa92c2f505f21a82a91c3d50765548604780e50165547e07e8132925b24b44948086aa3b194c3a3551b8e6e))) (q (q (ReplayFast.packedGroup 6 0x1c6cb848a8c98a73a347368c531abd32ae2ca855126ed314e08985852de52afe55f86eb18a61d446d14c53957e2f3c63986a7055a1d441a8834f1956357c5a295b7061a044cac34abf979e1c6c63986eb0c3a0d3cadd8c53157e369c6888da11b324b14360868d2d621cb2678c1132de52afe3538c73179e314cadd834f0e361b141568ba1061a4dacb8984f12e1633e467b8abf2b0a161408996f319e15c2e156835910fa5c543f74d5d8d1a4b12629c6eb18e60d3c5e7871b0d7e314cb858d1098a71afc63983512b7618741a78bcf0d4e0ab41ad8d5d061a49dc6294d5d855a1c6c6ae8d5318c6161423091ed2b6d314eb8a87ef28ea21f462957158f9e1f6c16582e902262d0c0e68abeae27187493b5711839a1fbc3ed82e8ae1f13fcb6e570b9b324dacb58c4f12dba2b9ab3bd4870a3d3996230845f1cc9592644c8738abbb00cc0b853cb86b60ab429c9676a6b3044c414970a98e731cc6edc6eb177136961f2935898e730c46398bcf2bba0d641568da50e361a9c26c8c1f251256142308c311bb6304a98ec88b110a21bc41d93ca9bb714a42a38b8718560a4c74d9319107e4c745f14da58dd6376c6d255dd8eae30b2a63c63b2bb9376e1ad8c329b4b376c6d25195a32a30c2a17c7f5066d46563a58c329dbb145cb3a4ed98c365ac2748c6e90eae3a426f2c3811db1376e3a58da698e7377c6398bcf2ada148476e86eb0d4e376c6d28e7d168e1b14230816b10de58ac3f794c69bb755b437586a70e96376c6d38de51cfd376eab686a72512376c60f8de588c250da6edc6eb0d4e36646d08461285d31ce37586e91bb655b463982ad1bca1d5c3a58de31bce561426a8dd309764652639cda515ce35dc15496491a2222141a694d718e55c360b594c7a98e0cda6edcddb055a3662b85c7cb05955bf638d82132c3f0f84b0f567788c218fc39c96b3112d599e10081e09cdf0734b334d4d904a11da375d677068e2f3c60f87190dd20cb4b7e86eb09aa2a340b584ff1cde0db46a64e6f983e2a3427f816b0dd21bac26a96fd065a1c64b858d4d9cde1afcb6e8d4d097614dc0ba854921d939be27f87191cde358c36196dcae171bacb7155e985264c62375d6fd183e1c6454684ff2bd20db437555e9983e2a3427f96fd0e3257a4375c6eb0d7e5c26b6e8ba08dd713fc38c86eb1ac557a660f8a8d09fe05ac37296fd08c21d1429484e9174213fc0b584610e32044caf4570785364c62b82c86f0ece17c4276570389e24daab80c1590349588610986132c415bfe15482ccadfb0d3cb3b56fb868e2f3aa6dd4db03295be644b8738a4ef0a4c93b56f78d865bcab7ac09d02e15bce353845f097620a494e56f1900a1f92b77c83f09cd4bd623b92f509cd5bb63048274add71c5c2c2863928fd5ba6157831705f95b7e9209626acef30c43a596772dbd5b9e32183e110ad5b7e3a587572dbe30cab72c1990711556eaad940cadbf1b7cb6f567786da30ca376c3e52ced1bae23086a705525b7408986eb0dda11dcb2c82caadc71b7cb70c7430e8a194c2a3568f89fa118438a968723f220fcb478334adbf30cc9628c2cadbb118408986a7055205acaf484ed0bea17c48f68334adb70a4c13751958a4255b48ca56d98c361652b6bc6390b4d5b5629b8c129c6339ec6af8e3119564b7c91993c89cd71a9c6ae8e6b022658b2b69c2a9042a0cd2af4c2a90d4e20fc422876710421f3c943847705960cd437785f310c14d661d39358a8c708641449462abcb0714af295e8ada3039c06356cf8dbe0db4962564b8572592ab66c6b70b2d5b2eb008670ad93187439656c7836a0b22aadd28310e149762c2863b24b93856aad8e150a2a2d1aa55c3b10dc2193ca5547bb8b0a18f40e687baad57161c2c496aaad8b030413756c3839a169ab60c53926155afe92c93caad671c6c3f696b282ef05ac27f8176ad375a6cb1256bd84f64c628f0d1e105315aee6198c1f0a722fd2b5cc3d909bd5ade1eb84acad6b12bc2568467076959362c283e52c995606ac09318a4e71c7c32a9272a7df2e849f78bb8a45f05ac91756b3ad2221b2b58c5c30cdd589630f9624ad5f2fd42a28c12ad5b0f9c2085343a686049ab11c09d2c455a8627996a0a7b719342d9462b8c564f6ab55c01b024d5aa635b96a78c461672b52d21d09a95a8e02480470b395a86296930aad3f0e9ca69562d88be58b2234c5850c760f9442e410f825e11a4087569d8b860c0a9f3c58527cd5a6e713843cad33540c05b5675855a1aacb3a43d187a25562b10d62106695a5e0b584ecad2b1aac38a969388be58c2b48c5f30d0e0cbab47c5f310dd59d622f9674ad1b048c0e38304ad17028c11956898a6a4b7ab43c4fd27b15a1635995daad070f3c3b6568183063d02b3fc113135d59f632b843eacf70f24aac56798daa16ca92fc6150c86497ab3bc64310b959d636891f0ace705acb135649a3c620ec230816b2c9159c602b80590b7159be0e787ad0f1950de3629436acdb02140ee562788c2589ab35c1cd10d159a60d481dcaccf18c42de86c10b49599699b8274acc7189c2cc5661807a010423d565f8f9616143668828ac631614b18565d8d9a51fab2dc101023d4b5601a803725a9596641287d2acaf2144712401b80361e32b2ac82510c1594e2c2863b10b959460b596452c9f4a2c199564d8c76) (ReplayFast.packedGroup 6 0x14e48f04b1d841a516a236d287113e1fcc3b384650a6e1ce42f684ee82471d2c23681231819251e11483548bd716f471241e78c3a4b720a6cca502d62aba091c7510ea611b438d8351069e048c35186790d524dac3958d43267635145678c5d1a56568466082132b6e1864317923e824711b43a98351180a0d3c3a8846d02463514186875108da0ab464a8e47164e56dc3f887ef101a1f3c16486b70c464dac0da933b09e216746fe839b07c618649f941238bd61d44236835b0d8a0ab430e8b1d061a048c6478aa5128a251c0b583310fde4a1c3e787db1072227c16482e91a52079c64392dd24de0dec1c083850b7645ec883814d0df9048e362846d0bd62c74186861d0d0a11741a7871d06b61cbc37482ad065a0b7cadb87ef250e1f3c3ed8839113e0b2417581b502462cfc69486b70b2e167499d85bb0b86174c2a886fd074612dc01a803705821a8437384ad0a5214fc39c86391c392cfeadb87f10c3a2c8435b933b1bee330431786492dfa386a58ec61d069e0d6c5678c5d1a8256dc23292871a7e227c59f92dd0a7e09ec1c2934f282a34aa2f5cb1d0bd60ab43a9846d0e363244adb87ef27ce4dacb3b8e4c8bd717ac58e4b1182d62c4258ec6c5055a0d6c3a8846d0e360cb464a95cb1c8e2d44adb4b118a0658322f5c34f08da0d6c36282ad0e36187458892dd24ee09ec5a6830d163a21bc3f795b70bd62a925a6cacf18ba505435b933b1a552c46156835b0d8a5acc44b834f08da1c6c59f8b4d1a52321c58895b702d62d469b587ef2c5613c4b1a4b4d861a1b14156835b08da1c6c64795b70fde21bc9f38b1d18a6391259fcd351a52350258ec37b1bc92c260b5963488db11b43a987489563192493c4aa38c3a4afa236c6a70e960d6c36282ad0e3611b45518b09069a2ac4230875116a2329c0b584ff2c712c26551846d0e961b1438d8b090ea22d44b878d6696131d2c558c7511d052a8e23686a70e960d6c36282ad0e362a8c5848b3f15621184adb87ef27ce56ec5a64b098536188459f92dd08c22c74b59863f0a725be2551c46d15460d3436286a70e962c24653c35b274656dc0b58ca696130ab438d87ef0fe61d9c5848c26954711b43a5835b065a0d5414d862125ba2a8c9d1816b184d2a8e3f787f30f9e1d9c6ed8d591a7a13fcb39446d86a20d3c2368aa31a6f1d445484d298c7e14e439c4aa38d4e1b14156871b15461fbc3f987cf0ece376c3a88d57161311840b584ff2c692a8e1ad93a32b6e05ac3a88ca488db0d3c1a886a706b61b1430e846d25ba49bc93b8385053e0a842dd8aa314f6190410a923d0fe21fbc94388511072227c3f587390a52160425b86fd2b760c3456b4aa38c3a49bc32486a70bd61fbc3f987cf0ece376c35b96a30ba64cecac38aa30a7e160426591d69547352cb228d2c8bd70d6c9d195b7247a05ac10a8c5088db18741a783510d4e0d6c36282ad0e3617ac6948aa32b6e1fbc3f987cf0fb620e43b38d37061a0b2c16482eb036a048c35b933b0b3a165c2a885bb0b861bf425b846d095a4f9c2948b0910b62ce269bcacd27962b4a694c351069e18741ad936b09e21ca428d8d370d4e1b143f887ef0fe620343db87cf0ece376c69c93cb2c8a34a269ccc611a7234bc10980a50c32474c1f093f907fd34de9d195b7162705ac5b545eb8d4e0d6c36282ad0e3634dc589845f2d66225c55195b70fde21bc2f587390a6e14ec58a4aa395524f2c5514b13965a4f2c5894d378c3a1a9c36295810fde1f3c35b8ddb267634dcac3c35b055a1c6c22f81772c6231846978d550c8a3302ac0c6a706b61b14156871b274656dcb48816b18c232646ed845f273934de69b93cb1a9555b631f853b0e71522619683549bb71a9c1568ddaa82b084ca0a95b6a8b3186c96e541780fa01ec19554158ed243129f7c61f24ed4dde30d9276a507188493b51958b0a511c3f54ed990a21faa73fc60704e9054614094b4826b054409a4cf9842209fc86246eb8dd61d245dc4cf7842a029413f832f0ed2578a660d5b704261fc43db90c504f619c23a4c74919ee33e467b86c50e920d5c3538e7f06de3b641a78cc115193b66ab68bcf183e1d241ab86a708c250dc6184cc1979e0ab438d86c50e920d5c3538b8719820c34089958710f939fe6f38b491cfe1c6c156846102d63a3627f962b2c6e5c32736c6a71cd9399610a8c628c57195c3154cf986d230ca67bccf7068e399467c4d538ca25222660c2ad1aa63304230816b09fe58e44314e6b82d6307a732ccf70c3a1cbc3a486eb24ee0dda718c5171689376e18694129abf117c4374cf18c92560264dc0271c61318e19792830e4d314e3228ed88e931d246ed4abf8d4e58b23a4cabf068e30c455f83431d1a0d1c36287150e9212cca2c956d0eae1d145a28d5f0dba0a9c6294749a6ee2afc74683472ada14a438a834506861bac35387570e923994631888b10422a34735858527dd318e38a86c50d4e1c9c8ca85e318c62aac64d82a719e14dde9448e8c9c6301b408e47498e9256147185195a792535c56a4e9380f60a8a746cabf068e4652736c30d2829369e1d783989b473a447498e969b33057c0d24cf98ea230b267bc74b186131cea0b888a957f1bac6398bcf0e362afc67b8da7251236843608d9915ce13fcb6e834f1a2133de639936b09e20d3c60f8bcf0d8a)) (q (ReplayFast.packedGroup 6 0x497e28c925ead5f0a8c1c456ad8a524b7a0ecc36b0d261a340ec56ab80a2013c6ac55af8a6e56bc4395691971e09fc5ba568f8da60c7c1b6870d0ae24f12b3bc8931bb559ce14d964d8ba219cab1cc647254558de21c963587aa0edab15c6e50961580e1b696e2a46b084491a52a38c364a8aafbc5030c32029491155ef8a0a516aaf5c31f0db21c32a62d6a102261184a6240ad815a03c2af1c2a70d5e21b2a29c1b524951eae0fe81af04b2076a3c5c78b0f56514aae0c23d2961568e09b81310dae519aad0c61d0e5b1ac4396556d8482564aa7cc2bf068153b679b818f200552ee018802f24a947a6052861923d1518e2308de09a9b35343e9523ba4761faa9c6c21f2719516e23285350531512e0b5943789f214b4a5d54078a06501a9dbc535276d4eae30f8670a7170f8c42e52f3a49652c42da52678e3259321cec3cb0739471eab896ae873f18941cf4e8b844657aa726c0d529d9376e364956c9adb0daca314d598d8e5b5a66ec61f2d5932ee1ee944a97cb1ab49d54b51807e53e2551c61f0cd922a63ab8c408e934bcc895900f031e3d0a0b7c2ad2e22350a0b6c7490d4e0ab40b687230eb21d5c21786eb02de22a46118d4117c21854393888b1c9a2a8c36d91f69153578c0b7c16d02de356436286a70eae1d24156871b15222d44745887f06b214a49948cdc82df1b14353874902460ab4afb8e8b17d905b60b7816d184d05be3a4816f114f147c9b5484b88be30420b7c8a908be05bc0b6884b114e376c3e591e31a8630449958b84915305bc0b6884b0d4e1b14156871b1152376c3e591e310521614b48835725123082454c16d114f0d3c5cf44c38a82499a0b7ca8b02db0ab4362816d0d4e3a2c425874917d61d2436286a708c213fc1568b5106b20d5c944816b0e365c3c0b787470a524f6441f93e717c905be32a834f197505b66b691c7152a118427d82ad0c3a0d3c1a888a9114e29f453c82132c8205bc0b6927709860d6453d51c79ada212c54a86a708c213ec38d82ad07c60d441a78a911152229c53c8a7d0c22084cb20816f02da130c1ab9289151e16143188e9b0ee135b63a48a829097048c4258c2890f3199c862484b9ada1a9c09186c5055a212c7458a9689870c3410986a70d8a0ab438d96b310f20cbc3ec84c309761fbc17596ab10dd3a2e230871b02d659149d39640909711843a486a702461b14156871b190a2c3c10995ef02d6212a6b6c1231ada0d447454d6d82461b1438d834d06a22d64b878d6c9c9b2e141ac8e4c9ab31a9c36282ad0e3621fc6ac852906ae1362726cbe11822144cb3a4d598d4e118427e943695473044b4a8c2090f31a9cb59947510f21fbc37e88210b7611cc1cd93408e9356843a487590eae516c375487f88c213f498e87270bc6179c437883f238d1d263a48d59184d1d26ad0938b1c9a0c346ac95c10e92130435386c51516376c3e587d523c621fc6a186fd15462e129c5cd5927161d243ae8c22a7173564b068c269ab35684b01938b2b8235629c5c61f2b42191c38d8e4d0d8a5c3c230830d0d4e1d2426095a32c5629ec1ac95d50cd629e42dd938aac5747dc14986dd2c59568e156871b27024ca426c8a8f2b4629eaae0c61f0c8e4cec338837b2b814e2ea3a938b0df9568e1ab95a2ac071c6c72686c52e1e580c3a4875d1521580ead0960d1ab151c610a9470a7b71b6c9ed55a1ab42578e0918c28ab431c6c72686c52e1e57da726d5a11c9a578cb018b9e9c9b56847268b9eac1b146c9b555e3ab425832726d5a12c1a58ac12495e30e921d745d48ba51c9a4ca4149962da632151aaf1d5a12c5658346ac95e323ed58ae36282ad14fa2d441ac8b78ac1b048c5d555e38d1a4ceaad0d5a10e921d64af1834f184d578eaf195a10e921d64260875d0d8a1ba4156832d09e605d4b06816b16a20d5c1a78521187e43acac284d4ac1b0d3c54a55e3ab421d243ac8123069e311aad0d5a10eae578ca2dd6032c1a145ca2d8c11184659d49f7835917095836b018a8aa95f19c4aea94aeac071d5c35386c5055a580c0b58b512d1e0d5c1ac8529265213645c556038d4e118427e875715224fbc53d8359286d578ead081232bc630a2afbc123152d578e3ab81230d8a0ab454b8c4116a24fbc1ac8b90ab431ae4ad08c271ab31a9c36282ad0e3611846ac8a9502d613fc5a8835706b2306c9448b8f18724ca4b1885292489356623086a71a824cac2a093811ab1568635c8123188d561e1ac9674ab03389c92696aca90720fc422886f250e17cc19a484b90961fbcb8287f2a8b735046114d598d8a0ab438d8d58a82b505427d851515a5505669784ff15954fce56d85151a654fb60b195f706554f462dd92d2a79751b4b0153a3835e078a9a6c6472ba94b4e32392788d731ae499d448d80a20134246523f869e356a8f0c46108be39a28ebc35917153a3631196a29d07170c2cc4e4d8dba0d3c8fb8b78954716ec5514e1b86b233126f2c7ef0669359e0ab94670261356661f8c39171e16f48ca4d43855a4b4a6a0c541290534f610a832e9a7300d408d44ef8fda49642774d358c9210f2695c64927a1113622684269983013c02682ec994f05ac19844efa7da13ba652c62125b9321e9fc91d298bb1c6c109861310b92d460b58b508c571c743154b518e361a9c2308e8c969b4d3439c4b3f9a52) (q (ReplayFast.packedGroup 6 0x26c316861f2142199c4ab400b84da0974114804f2106075c901907b00963e7412f90890492016c02e805f00c6029c0059078814f097404d82451e3608a4027908300963e7412f90890492001c03080a702fe06248348fe92a3242942b590a084db0974114804b1f3a013c841825f2112092402e805f00c209b483c978d033d09b612e8229009e420c0eb920320f6012c7ce825f2112092402d805d00be018c005c34d0706002c84882c529ba3fa212ec04f2106075c901907b00963e7412f908911ae08ac7138f1a83af026c30d909d009e420c2d690a900963e7412f90890cc6245a04dc04b1f3a013c841909d1d7210d4074809b04ce09b4060860b072a42a4337979d122d026e0258f9d086a039478d80e9211201f40279083213a026c0ed81e128da06bc2d785ad20f6091c854866f04565e744ab409b80963e7421a807d00fe013c841909d1d72026c0258f9d086a03a4027908303ae01f484e8605035e07742d690a90cde5e744c5836506da4e244f98a6f076222843648a4283af10d403e804f210642740eb81af212e16c40ee41d780963e7421a807d00fe013c841909d1d72026e12e81d703ba485c04d80cca12f012c7ce843501d2422484b80e51e3601f40279083213a181430481af238207742d690a90cde5e744c58a6f06ba558c4f9921512ae52c4115907a886b012c7ce804f2106427475c930d2cda10d490d43ad810a0eb40ee566d819200c401780990136485cb3683b4a61b012c7ce804f2106427475c8267261a0974063579d8cc24282bcdc665079e4d42a6ac13f29a938ce719819aaf331b7c9885797aec22c8a11cc239270d5e563679194af270db4ba0519faf26468c20e919eaf27109420f919aaf230e2c1d4566facde0492bc7c3c50edd06760bf819c811705fc045578dab160a0a728ce4f0eae3942bc5c6630dee30f2bc4c569185d5e1e0a981a4af0b1bd461e578381121f02710c4190a665aea6f9c45f08f537c67108df30a0a37c2710c5030a3238b2283ce230a0e3882bc0c15327fd5dfe3a58c24aefb03ac0d2577b849e1f02b21c6eb1809517eb2192048f5b0504172977b06261eb43f24e0f805a517a3d2c50f0a22383a188c0e30cce0a120ddc3110f4a06eabbdc1eb05ca073abbcc05300ae09e2a8bd51701615ddeb9089aeac6758cc54b5775861a30f2bb9c2ad2ee3084c631576f8402077a74bc6cf0c7a0d64ae84e639cc62cac5ac85091691398e7318e530a2e3a5a731c5110a16398abb6c2d92981386e70d8d26aed703b4bb4d51724095b7e0b596dea5a34b444b257678402077294cc36b25315d960fe8388aec70dac1c456d7aec630bab3fc6e506e25d029f8d67f119d3a7e9f88e5c9ad72d5c6b581131cc13a7674e856f0ada46c274ed1270ad2448274ac74b2dad368e7488da3185e1d5461e4da38ea6368a748ce952ec63a443ae8e9c9d2b30bc74a8e9eaec71bac72956df8b0a18ecb6f57618dd630ba0ebc03703ae0ed2bafc705243956662fc9598a98b142ca624c7398e61c9a2edc5db0bba021a8d6d1b51fb610748d6575d8c92016402983e708795d6e2e28bd0aeb3193436d9670acf301b403884daa98f19242fe866a9ed70f5421c4f4f8b8e59e2378c6f10de6531a378c63b074e20bc37894c685e33d3c7b58f6305e207fc0ed57578fd62f42baac74b18795d4e37282b90d415d463a98c3ca7971acc9e5574fac12189c2e2946d2b394f2e2e293caae9b08dc90d574b816602e43109502a75f03f49d7555180b25542ba4cbbf06be2e32a65c1f529954abe0fa92aeae8f14ac2744ca78552329a955d2ab248505560aa93fea59718f496552e78fe6179c97353e3a7c64ef2ba2c83b0d0a0a629acc71908c21abc9ac420984120a8aba1c35b2ce95d062a0874489df505c1c4446d8a6e119423684ef066e225c2f7c5ef0e715876232961cacfb0f9cb3e573f8552044ca6dd4db06695b362e196cc9abf1b443578d5eae7b0dbc94c573b85521ab463152438d9a490ab9cd1e31a855cde363873882df1b3c0b75735a8ea5cce8ea8dda9033118440c538f82d64e3a200c6850cf219fc34391f087f710042f383faae634a240ee42538c6e1fac0e6866304a55cbe30b82130fe6223c282816b0e4e19f419a52cb86b2350c0e692cb04a55cb6106832a84470af41118340ae57540c05857299ec205fc88357279082139ab92c83b112613ac27485ed0d021ce2921c63b248556ce1f295b2ae471abc08982cca927146430a93bca52b1a24340835d0fea4a528e5c63b074e16143b891cb248e2044a498e24ae431aec023804505b94f2e36d864d27b64f2c2da571f86da0cf2b8ec36d2ac51ece3d98232ae372f2c0b68bb4ae3305b45e04dab979a05b45db47c59b5605b46f4400b83de0a0c3e287a30eda002c0dd5717ad9e30fab8ac68909d15c4e3ab8c08ae230d5c631570d8356089aa57c6050c3e024ca5756df87ca5b7ab85cfb30aea3f629b6c6c326d95c261b692889baf14c46eb570586ba2e3ab7ccdcb02463632b79c6490871130626086eaa84f0d0c5eb4cd98972509a666cccd06b63362b6ec53917f55a36b46848eaaaf085437653eba5be13f49a551fb8a0a47ea44dc7170c7e0f8442e87f111364fac19747a58f4a1f928f6c717055a47b491e5513aaae1ff4a8956d78e9a30f2b58c75b185d) (ReplayFast.packedGroup 6 0xac40eb8a6d016a288c47e888d10aa018c53b860f014e266431b804700921d5c53989c1142e111c08a86b312ca166c13f89d78b7619a24e0c2b100c629dc0eb8a6d0eae19bc53948fd8562238c0eb8a6d147a0ac40318a770c1e1ab45218726816b23f405a49a78eb626024bcc653146124260eb891491fb075c48a85b111fa51cc3ad890891bb029c46e48fd8b6223f43ad8757262230ba47ec1d7008e012403b80790d1a1b6c2ef859a917f1d6c41cc75918791bf636795d080eb1b4c988807900460ad41da8075003e5e4c2a084c929410ad60538021004601e4b8489a7056912ae36f83712575075e02492b911c6018c15881d7068a12ac37e8a7714e6275c4b288cf286228f430b82a7061a044c28b8c728dfb075ca4d86990d1a0da400f801d008e01240b983410bfe1672255c2b12d9e28f40eb834505625b3c4b288cf14e6018c53b8365056e238c9f8851729ae2234445888510a2208441c883b157e291c25588bf14c912ae37282df148a018c15896cf14ee1ab453980a70042011c02480770b3e18f436081dd05fa186c2cc96a3060e0e042dd86910dfa168c25b83a525ba12ac51196ad14a9075e47180630562075cb678a7714e627ec38a88bf147a29943608a552e1e233a0ebc8e300c6075c15388fd0d5227044bc8a3891fb029c4c689f51a864aa447e49798d5a0a9c18686c51382029c023804913c625e430d88bf0b320d6451685bb2509270636280631bbe029c023804902da25cc4f4861b117e16645e884610b7646520ebc2b103ae273c4eb89b31382186c45f96a30d5a0aa44de89c70d1a13f423086c1258a0d5c8f84a458562029c4cc96cf12dd290e03182b114ee145c46740b5856202d251aca350ad215b48044a35a09215bc8054a318dbe0db43a14a1d831205f47914a1b842a4b2a507c9f1187a27340b68a309417011402191d09413029c10a8213125d27de0e6924293e7467c7e58fcf08363f222fbc7190bed26be30e86470cd926ae30e8670934f4e042a083b293170f9492096a092af0d7410a922e8563018c1588922929705fc7f742b18e9a0ac243bc113157d0ac615888771461251e053897890ef1d2c1588049257228d243ac6451e9d0ac643a82b111ae21da494c6ab0a724faa43bc6ab0086012449480610e9626ac43b8a0f19ba287420b8a512baa14e44ac861727d521de053898d0c821c5c2898615117e29842c2861b10ee2564108940d111a21741f18a5090ef029c4c68043008e0a6c43b824713ea083c1ae973a917f186c45f49298e96273a43ac2b1139a01844d38929110a478c0538989056227344a189f11d2a029c0108047009201dc43a81dd0d6617142cd494386ba21f2494c6ab1252144c9dc492991d23a5247ec0470092186c2cc88bf0b761fac53048bf808e012474142b180921d2c1588a4d25722942158c2b1117e0a9c47148bf8e960ac402488bf134e4ae44d548bf89fa11843a586ab117e4f2447e88d7022a255247ec6cb014e263461e895906be188414d8b3f25ba287245fc0a700420b7c365871711164c7474d85390a6e22fc46b8a1d148a52ac53048bf814e008450d8a412956297a158c6ab056222fc30b88fd02461d0427e8a5091fb0d0c3a589f4917f22fc091834d068624f245fc34d12b10ac636582df0d56029c95b82a505620d3445f88fd125e24f44a592cf042a11842f28c6291fb01dc053802105be076c35587170c2e1c9c3a0888b13d227c423092c31d362f4245fc4fd0a2e22fa477c4fd0d5618549a5885a81370a4c1b5809a91d32824337c6b30f85029e33780a7122919be33788d780924ae2053c5b10e9a029a464c6bb064a1c2a450c461167d1f0e02380490c4a167208ac047009204523a0c35b2ee519be05385b10e962472304c6cb23d916c603189228b5f1be437b91bc8b2701349a2458d8c36167221ad00b1e7e060c85a43d38c2a4d521cec5710e81029e05391fd01690a0ea5e84e884db4034b4090b6822b1acc9c840b580f201dc03a80731259029e08a826d016a029c16183170505029e1368a7300c629dc1ce92d1014d0e7608a8063128d0e5630d80a6850726bc157977680bb0a9402e426d822a23f448e88ef06ea05b4474425d93a605b44fb41d780c6274a08ac92924ca24a408a8373043e195403a807300ee01e4944920104f2007ca0d41158caa4ff205ac9d7147a29cc0b689fa8157185cbb840a78eae29b204dc31f0711018e35b8e8c80c30abc18b972080bf13249f4405d85525dda02dc05700a6182430182788033240c29d88f8801b23e429c890680171d4448f400980320e72003c09b0c4a026c30d90a1000e42a4bce800c800f002c0048f1b000e026c0258f9d009e420c100858b0b1a426c83d83f5128608ac84480e90545003600580091e36255c50580a51191002e313809a8013026c313804b1c4e3e72003c04b1f3a001c78d80e500b5001e003822900160b7c0258f9d009e420c12f908901360034004805f00c60184115907b29620b0c16b82db0b2642447f4909b241e04543f080a526e5016e003822900963e740479204800f026c0258f9d000e3c6c072808f048a016c05a400780963e74027908304be4224124800700ba018414187c30eea02ac84e90a1014e0fc41fa94412135029e1e990a107ea426a02dc04f2106012c7ce825f2112))))) (q (q (q (ReplayFast.packedGroup 6 0x252e36495ae928f1c64aab493d8d564faa467c649119d1bf61ac86fc8cdf142c33749378d365452497c7212719248e36e97928f4b13e43d2491d8e5e388248ac641252905be1ac816e910f1abc4434909877e5e42039c3ef00e523f636e974091ef1b7cb8e446788ce369a087c2bb021d20d635d8834800f013400348e98e365882471c6572b19237638a8be491af07bc5a848d58e324c72467c3e72d35230e36396ea916b140ca01444d8c6a1132443c2a9282521a63579412909f1c64b8746ed8e321bb200bc143002d1f0e28b937881df00741ee820b01dd1e8e16d95c08eff07d4a5a4777827a03d4243801329bd1daeb218c2e8ed317d42f9871908c22064b77466f8d5e50a2321c751185d172648c8755121516c61fa91188b4700a403785d1008e19cc11e81c48b33192c95142f585ea1a82286c4370862182a16ec6bb05b9139624c939e897f12fc2608c2f0972306225fcc05180212fc605447da4fe10dcabe4475803a489c92b44418c3e527a1fcc5cb25b10fce00e91f4876b106471096bb0a5a30a21d4d27109b90e5623086cb0c660d6caf0868b28fe225c943873909ca0cda021c04316aa3a1c2818e188087010c28c85011679004e3bf8803017e004c1d442c7828e0b1418742b583de092caaa42b1807603743b5425d80fe01f42ef42558d8618d41d385bd0b46213c2134221803a1a5c3849579041a4e120ebc01d03424a5a0e5c2fb27ca0bfa0e4c3810e2106fe35286ad110d04565458c030a2e309a064d18d1f8a10748c840c38a763042045c0d9011502d6127824d22a102a67de8fb704963f12053c613042209fc11740a182d60cd203ccc3317720d6c5e74077807e504203ac143024d01ce11080c30141018623e867b08e9017610f827080931944ab9960929625812023c61b0ba25672022c2e329d1010e58585051c19008e30f864500431724335401f8fd64aa46a1401d80ea008c35d80a700e6010c0108047009201dc00e897300c211043e1859b2726186c0ed89b313b624f415189f104fe007c4fa85c5116a2f4405281cd1e95007e03a801d0092008c02384410c3627c43ab85b0803b008c02493930046011c02484410b62007430d8955003e1d5c4ac401f8046018449b82ad008e012435d859b0b7601d42d88715014e17144a7401d803a007c2d880230d76011c024807700f2018402286590eae1d6c617859b0bbe51f415a404580ea186c507401f8b620ac41ca8a72803b045401186bb05624ad4192801d00ba233c97487c30c36285c67b8a6c803b17e4369874306ae008c2d880c9022a01d435d801f003a0c9495b870b054a05c41bd837d1a7a1fc494387b70f7e224402281d70eb6143405a8726808b008c95a8115042a0b0c022804304ba235c474886904fe07240e58255046608bc0df80d101121e8c3bb80a9141628744a5425d80461aec3e189b483af045401192b7054a34f43f888510b761b4c95a81d70b0a18f43f596fd138a4c444dc41d7822a235c2e28a5f19ee230a08ac5b100461aec15880a7008e01244cc806108821f0c9c9896f0bf2183430d897514120ab44c48757131a251cae486ab0a265c42064c023008e01243068440816b011c02480230d76166c2dd84410c3616c433e86a51a7a30f43f892b50b8a21444e687eb14bd01d61a1802280c7084486287691a85008e47e802300c6011c024859b2b861662031c8fd00464a240eb8021009201dc03c85df019257242fc9684804723f4031836d06d2008c03a8a7104ba28e203ac8fd00460da448480750eae27d203ac90900ea008c08a835711fa02d447182f10eb61d5c61782b514c101d60118909014e018c163899280472424053806300ea008c4d38992804701d4484802300c60ed4509875b14090ed603a88e3022a0a9c47e836906ae242403180430092103c278892311c6183c1d9875b13d90ece3568e6480eb045447e836906ae242405a82b500ea237401183b30cde281a1d9c06312460734367863711c60a9c05a87150d5a0bc44ef89e313ca117cb4f42f190fa286c3f886631db1045647e836906da0d5c48480b511c6018c05389d312de26cc154887d0eb61d5c3f789c5139e0ad403a89bd138e5a544df4023804602d447b40c9808e012403b8079022a189c2ef8598804701cc03c81d7016a23f403180a70086008c02380770192264c4c4844705e20a8c497875b0eae26044c68075056a0ecc4be8983074e3ddc89b822b22d10bc60eb80c9014e26240318993022a0b1e3ab898c8193247446a82c700e6075c0538077123a0a8c03c80b511fa00740648023009208449c083b513e60bc41f9891522e210948b443f38086011c7778fb504563eea178c61907c2238c0eb8063088e0fcc5348a5f0e2a1ab492e8726858f0b1c47e88e303ae018c223844514d22964356854114824edc52642c78a5201cc0eb80a700ee2474151864311c601244af82f111aa084448a8ed11d9e587c4469165008e44b4471804520460b1c03183f907ee1c9c491491583ae09fc48a42f1814e01140218021008e3c0c7a38f57058a093c12682f092bf01cc0eb80a700ee2474151864307c202d400e80c911c6018c0228043008e01247e58eef1f6a3e4c4b28fbb08520fe411582c710224f5c4af491d9212018c4918757022a24724b2c04300923f2c1fb8eee91fb) (ReplayFast.packedGroup 6 0xf44d2894d11821ab49e4888d1116223c3db87cf0f2a08d405382cd032a083c4bf82a502ca0d9c1a0467d921a1e4c33e834d1242202c4cd86ad101e4ef444588fb13c1203e307967313dd202e48687930cfa0d34490880f118222bc356880b0f9e222c393860f0e9e2294463480f921a1e4c33e834d124200ec01e88e110161f4c3e78795104a222c0cb93bd0c1e203cb398a56901f010401e874f0ada01844738a2e8f6b19bc357899e8cfb1e4c1aa892111a619f4109821113d625c48fe874f13f119f630b83250d7600ec01f82350f6a1ec43db924723c62234393940d0cee19f4459880f065e0d5c45c91fd0da61d0c385862f0b7616940e39449117a1d6c4bf8359138522f64c38359139522e645c8a5d0eb629aa45cc74f0e9a295a459c8b314761d3c51548b38da62602452d6391199203e4f5875b13dd202e35689a88b433de47a985a11f091e4e1a8834f068e22943c9936b0e5600fc51589fd117625144f0821323a61ee4407892723be28bc48d8a188f270d4401f80410f262764459899b12761abc47d91e88f270d4401d803f008200f447a86af055223ec16687b50fa620940308793117222b430c821304691e4e40587930076010401e81971266253445e8940926700f401d8793032e00fc02091e90ada280a47ac03b007e010401e899d115e24cc4d291e9042620848e980610f721e544078197117b15ac1fd48a586a222f44d189a1115e22944cd48bd807600fc01e88bd11ea252451788bb128a2784309821302d608d4b1f8194929300fc020803d08c21abc23d88270faa0b3415488ec91eb00ec01f894913ce289c525861304261abc11a88fb0f6922f64b6858512d625dc45e89e7144e23d451f871b05521abc35e866f133f117cb2a49778e3225dc45d89e1144a05ac4f182a90a561194b18924492ef00ec01f8041007a1184357847b11f6209c3da883f0faa5a8416682a913ba273449d496d93d6230451588a5149125ae36b896b11eb00fc020803d13ce289c15486af059a1f4c41288f500c125ae01d803d12d622ec4a289e1042605ac15494da92d7010401f803d08c21abc23d88270faa0b3415482a72b5a26c2493c03b008227b248dc5d124dd241636b84c926092406369870c91f700fc01e89d291eb12dc98248e7ac7228ea452c03b007a05ac4f189e5032914ee30c940688f31acc38443ff8c720e9c29d882e84630ffc490891b13be08c44528927121a1c7ca3991fd0da61acc95e87090e1612dc26884c9064a4e6c1dc8101120200f423c8a1912ee26ec1d381cd203511e636687150b0a010401e86ab08be11e4411881f10a220a447389b7054e267a473c03d074e38943309044914b08c449385d70d6624343189473114a0ee44b588f50da647f4359871511f64eec386831f1202239c46d890511c21b341d381cd08ca1ab415394d291f714a42dd84b7120223ec1d3845f105d25ae36994730e3e1acc2dd860f12d625b448083a711e925b6a8a803f008200f480985912081040608095fa92d74f141b683570da647f49dd870d060e0dfc2be84f112d6239c4cb88e092d700f44b6896b0d5a0a9c6394997854e4eb2452c6d328e61c7c4cb4231921a161411889f11149265e26489230a825ad497d95a2914b244c30d86470cd508c638a803b007e229453585d10c3659cc4fd92bf139e258c5108997142a185c10896e70f62573c11849df923627a44ef88f4936b1acc26486d70e121c342eb831f0652280402c89b494031b5c26492c6939f1acc2e886730742266426989ce93bf27ec4ef49b5936a16024fdc5d1161927d638a846126d24b7a4f4c74d123627a44f8c5d1122527a63a6891312361acc95e890d13d2186c95f88db11ce25ce1af897293d3240426486d7260a277e3a6891283af186c29f926f25ba174c0eb9485133126a601f803d2dfd0ffe4ef86b7069e4cec1a889a9141a28cc1ff8a4e93bf00fc020803d06a227a44ef88bd12924dac1a784f1068e268c51391e913ce1abc3e796fe93bf27a41a889df069e00ec01e88af13420d1c45a816b1335277e1ff803b0082251445d8619280e0d1c40489e11076478c10991da87ff0f8c01d804109f61abc4ef8823103e203441d83ff0c3222b41a39645127527a6abd803f007a28049b5834f09e20d1c4ce89fd13b20aa44f449ed889e0fea4f4c4610d5e5984b2c82cc93cb1e4c23088212cc1278e33e867b007600f40b5819529921e424efc4612cc1276e16692e10469274e41087cf2cc21a2416649cf86521c424e6d6bd0459204e0a082e312b254d490745e98d9a0e9c31d853507ca119440984268bb717a43d28e7c803b00742ed49c7803a554233ac01d0ce9271600e8d2a93830074b2542b3803a0aca4dfc01d2a1d26f600e949693730074a0f4291803a0a424dac01d26b90a5e00e82969367007495849a7803a2ca24ccc01d252d264e00e926a931b00749044039803a00e2043c01d010d2626320894a93071a6438649818ba21c2a4b9c1cd12e525f60f481f5229125d6666835f06ba35ea4b9d24324a6376a4b7c1e12736080438849658caa19340ee495f86ea5cc24acc141024925560b591fa90ff1c5443f48198e3220621d4c161075107ce07c94d4801307cc00447418c2e1d021d9c2a907651bae3758e508f5b07ac3d6446d8d9211b24a7c6eb2df1)) (q (ReplayFast.packedGroup 6 0x2b7a3ebc5d12b5a1ac49608ae70a5e2b922fbc8d30fde1f6c374865911660d3cad084f1032a01d4ad6861d0ba24afc4cd87f110a211ec36582a919824a1c44f88af08c62314b2682a1053e0e0498787110dae269c59785311685118e0e6816f14361fac6ac9347061609f4231447b95de2d3c4688ac515b61b3c31e81cd02de286c13e87eb0b4e0c241858463878a1702166c2130c3217da03ac5d112da0d1c1a786b1257a266c03a897f1a4e11ec57f40758c3a4afc35892bd12da0d1c4598bd111a60d3c4b894530d8e568427880751a42118459f8b0d1a3901d631c86c70e2e1614ad084f10dd21abc153899f15f2335408981cd26820b341cd87d10f961f4c42888930fae20a441287eb1ab21ce4176846308be01841e2855700e9267e357871708c22cfc41487cb059a044c4cf49a18ce60e04ad28711006e58a24cfc9fb15e5267613d964c933726bc4c8c37b25c5261e6b782a71a35260627383e3178925fe6bf82a71a4d25de1538c6a92d732e40e68d0491a756b4469896b06b62ecc469896b06b60d742e8834f0c3a22cc1a892bf156e312c6658cb70426161436382a912c633224b5c96b12e30d1c5d6496b92da25c44b58347150125c61a3834f172925b61a38bc892d7234c1af834711662f4431c86c70e2e5684278861d12d6174495f8cd492d7044c35782a70b0a11849ac95e110520c1c170884d103e1694996847691a70d5c9718347069e234c6938aff1afe373c153847b8d5e044cad084f1008e17449a081b507360b343e9882528c611ea469c35725c60d3c30e83510d62234c63c8d1915de3644109811305521abc2e88597036a0b343e591e3066a05ac6cf48d38ba20d64156835725c60d1c1a7861d11660d4495f8cef18ae2b144698cff042616143678cf512c705ac40c8de492bb1abca6249538d9214dc3b4494d903220fa4a4c1a30342252400e84d10ce925260d181a1003a528a4a2c0cd019600bc03e81da92831aec18c870a92770da447e4933806e00cc2354927855e0c6416e491b8c7a5b0a47dc1db03fe080438548f5814a044c28a8f0691cf4a0404b827891c3170cb6c48d39c360d6c1af8cb8875b054ca308087075a032a419c03b01b61dba03ac143098a20cc03a48cd89f256d242cc585074e216212ac44704a9232e35986a0918f0534297937c8f172104422928711d1189e313959c802307dcbcd400f83d21e2c3be80bd001e0044b3748bd82ba14f245dc6f72a6d22be1ae94188bdf0f8c28184e689e71b2c0a687670a5e1c5c279846109ce17b42f887392bc6225a0a6c7550e9e17bc0a68c3e90e31b542e286778d661c2a2f7c14d0bde21c433b8b8f0c8a0a4ca9548718bde0534297889d115a190439c86cb10e256b46d44871a58656b4124880fa8da011a33bc14d0a5e22744568c388bdf1d4c0a6874f18850cde156816b066d05360a6936a866305ac198451d82d621c20a6c51d115e19dc278852f0eaa17bc0a683471b990536297875509e2147445783510bde1fcc198816b069e0534a3a8ad8866322743f983308bdf0d4444e88ad0fe60d3c1a388b317a2203c198c3310d1217ba459c61d117922be33b87531815229698c851e8a3b1d4c28e86770e9e397a28ec6770eaa22bc45988a50daa153c3a788bb0c8a171cb38851d1c7e363c0118aa3063e2664267956e91771d3c72d48a58cee14bc44e8755115a153c3648ddb0e7219043a788a4916719dc297889d0eaa22b436587391a5219043a7854f114b229472d48af8e9e19dc297889d115a395a452c51d0c3e22942e388b31562339233bc54f115e19dc2908755068e2f4a45cc347069e349233bc8af0cee1d543f9816b117222ec15488c1869e2b6245dc32f04260d440a648b98a9e1482457c6770a5e2274456854f115e147c29087f3069e0d44a43880f97a205ac56b9475155919de2a785210a5e11842789725103e203c1a38676915f153c9364677915e1cac44e88ad17a213c43a9854f0eaa22e428f88bb115a2f4445e8cd715fa19041a787391a4a19dc36581131af211dc25b93e8917b1b542e392db07024c3a45cc54f0a3e22e445dd487187922e61a78351009122ce328949c915f153c28e889d115a2f443a9874f1bda1d3c3aa84411bd122b631c9736914b33f428e95e91c69203e27884610a5e22743f985ef85060ccc34185ee9017207c3e586af0226221ca3d84768f73593cb1347938a525c7a33ec1fb2cd115668ec952c87f7029440687b7190e0fea1f4c47727b215640c843998c3619c211ac7192715083e1f483988387070c10784092799083e05b80b9005a4fd20cbc36925c5065648682310f2619f41a28343032a296c46589ad12ba083c4ae819714ce00fc3aa8a7523fa529c4c88653014e084450f87b124ce294a0cbc03b007e00f4b1c85d12b5a186c53a8db1257e274431c899104220d7c11a87b10f72224c3ca87390abe065a107c60d0bc2184c30c8a6714221744b1c95ad15624afc53a8db113a228dc50f89910d5e23ec299835f2c9106560ca860f0c2e25344a996390e9e258a0cac20f101606544d286ad277a222c47d8a2a901722b445793c90d5a222c47d88ba832b06543cb8891277a1c9c35589a0832b238401e803b032a059401f86ad277a222c3e788fb059a0a9c3a78a3b0da6502c1b492c51395083e3ad803b007e) (ReplayFast.packedGroup 6 0xe0c4cf83470596268e2948580933f1abc1a7834706a21ac438e8aff15f22b7438b8461054e1b2c31187130bce17045e888cb0b0a4e0c345859d0faa5b1a4cdc5a313961b5c1a380750d62267c02f84c90e1a0de41c188fd13464dac2c084f1055223f436b84c90e1a0c1c294853f1336221c4f089d90f96478cadb8bb69337084c4f38b3b1682266c5828b150c26111c76d889a93cf2a0c109964110b658cc4228a7f250e56da4d1c213069e0d1c03a86b1282a29f45cb89d71ad2355c4d1965093af084c32d8d0f1ab656dc31187f10f6e21e643c83fa8cb70294309821307c659140b583fd9082211440687b7250e0ff4862865b11d1267e2d188a690ab13fc4ec46fd854e35da2d1c3472af6168c5e785a32af6307c37e85a30c521cb4278957b0dae0d3c35889d917411bf62d1957b1519168e03a85a31522168c1a38a811396184c2d1834f06a21c6c10986fd1c0e2a2c54296a107ca2104b298a8f0c9a141a37ec5a32af601d44d08a968cd3015c10080868b470d3c4e5834700ea168c3348ba5172a0de418f830710aa275c9448b930c6e09fc37e8ba290ab1d545d546698b461ac41a786d70c521cb427889cb068e01d438e930f174a2e7c5ca84610eaa184c2dd816b133e1fc43f988550ece4f64276855b0bda19a413f8bab13af47f45bc499f82d6084c36b870d0a3a0cd41ab82a5175648743a245a38c521cb42d1899f0eaa01d461145f1a7f25c8a165c6b113b2118408986af13c60b2c3e5883b09ce17c49ac86c72eb5267e27886b10dae27641a38075133d168e2d186b113960d1c03a89d693cb1614183831f26b21b3c6bf49e382261abc358930f0e120c1c25b8d4d10d1275e35786d717b22f345e991fd1c0e184c5be8bc70c6e09fc22594c52d4212dc420870910aa275a2d1c6290e5a13c435886d70e3a27642d189e123fa2edc9f4831f06da4a243a2849909220becba9926293c3276461445a38d621b5c314872d09e227642d18c2923fa2e122d1c6d70552044c6a187ef10421f3c2d149cb86a20d1c4e58b6093bf124c18049dd854e5e524e5d36b13960d443588a7909e21b5c5b589d9855211840b594c9101517061859255074617024e5c34f1395274e3aa8d2293a31d545d0477f82961dfa4e6c45f2caa37ca198c16b2bb20cc24e5c35116b9270e5958537163d0c262a78308937718dc31a863119c126deb6a8c1e93632a845598aaf154a2aa454e86330d962d324d7c56f0ada46ca4d6c0c317e526a62278445163526965a28b07088e2c5a4d1cd2506b634524d0ca8d0eaa2a424cfc75517a52676636835b18f9266e5a08af906b62b924b3c07f010a0a8a48ec35f1715234e46986670cc643a2469d0c70cc2433a468c66322e1231e6d0835b1d1d23163aa8dca91670d1c6f5452b916630a42958c1c916714c42978c1091631b5cb5b87088faf17fc2fc97788bef0d741ac8bc28bcf1b54358862310e2171418f8caa85d31b2c17445c1835a16722d3c16b2b65168e4439723060e06d4386859d096e0e6c03045078daa171497944f386a22d8a23dc35116cd118e0b588c687430e842b6856f231d0e868888569221d0c2e01a803705810c2648e852f17e509f65558aa515662a742798a9a845f084ca3a923d1a1d0726283957680eb01d446986e9116656842788195069e187435895ad008e17440da92bf133609f41848213061605ac28e87f10fe61edc3b384632af60e8455885a32c9a266413d81c9045e133c2f38e2309d5118e1a785d126820d442e889a1008d0c2e02381b50616343c15494750fde1f3cb918d8a8617084c02381b50cb21ba4156832f0fe21fbc42887cf061632fc6aa899d14350c2e156972319d2392c7228a2908c50c26ad6807511a60d3c1a8830b08f63184638830910f911ee03a830b042a09f42e8899b2b5a234cad084f1069e22cc1a886b102d60ccc3f9928706121d9c44f8c5918f231d443988ad055216143638c6f0a5e258c9608c90861709f430e85d1257e56b403a88d3069e0d446248c4b18a2329c184c075055a17444cd861d257e0d3c1a887ef061217cc10a8c4918ae1b2c626881918a10c263f888510f7e17444cd861d257e01d446986e9116656842788195069e19641a885c118d232c44b38c570d9e18f40e6816f14361fac12b85a706120c2c23d45c180ea0ab413e861d0ba24afc1a788b306a21b2c2e08c4918aa1614626896318a1170646987ef0fb601d415686cb19824a1c44f87cf0fe209f437488b32b4213c40ca834f0cb20d4445785c118ca17dc1838887192517de2e888b306a24c3c36b8c9d0a6e328a2e0c6410d9621443df81cd02de286c3f5929b04ae35640fc814108f703541e292d684fb17444cd861d257e56b403a88d311660d44a38827d153a2a645598aad0d96350c32081cd02de286c3f8928725360c1c13d87bf10a2227c987952b04ae356445686d70c9210942438c8884fb0d4430e85d1257e01d4a3895ad11a60d3c13e832f28ea0ab4563427d8ba2266c30e92bf2b5a01d446986e9116656842788195069e19643f887ef10a21f6c23d85f7158e2ad456b88b1055a1b2c0e6816f14361fac6ac82ed268e09f41e281410b8117de374865911660d3cad084f1032a01d4ad6861d0ba24afc4cd87f110a211ec943889f11a629ec2fb8ae9115a1f5c5719735161a))) (q (q (ReplayFast.packedGroup 6 0xb241758739036a16741cd8395165e117c2408472872b0ab410986130e36161474d839508be2cb2376c3bb0c2608bc38d838106f20c7c183805f069e47f4ae492890ca627e43768ae3158e2ba455b845f0d5e0aa42c286cd10be251c57246ed8dda29ea415c3a710da20ac91b46ed855a1c6c13f835902de350c7668ad7165e357c3f7422f87760de418f830706a208bc43986ed16562b848fe9289157605bc592487398da325c8fe9289189a05bc64946ed845e0eec9b584f1063e017c1a782130dda39045018e4b286605ac4f883351c021fccabd87672e8e394a376c3bb07020de418f830700be0d3c03a835123fa5724944865310e655ec3768d0b1b1a362c6c282a911d11bb615686ed19d2337c4748cea8ddb084c309827f06b205bc6a18ecd1c8a387437687f090e721cc6c08dfb02de336a439c21310e60aa44b58879176525ae6748a0519cd21e61ac8cf690e7342c65e82ad13d508be1dd936b09e20c7c02f834f068e0d44117835b133a2b846c48d0b04260aa46c5859582d60cd49458872845f017c18f859513fa18cc39783bb069e0d441178acf154a51d4943889f0e72270c590422f8b2a18cc1dd805f069e1ac44b5822f1a7e38eca3a87550b0a1fc471c8c5d267637d41f18e36845f0eec4b5821326d61cac278831f069e01d435893c3045e267c3f8933b0f6e21e46fb496b80be0eec9b584f106a232349e18c8e8bcf3fcc85881891e4d16561a7835100be0c7c9b5872b0a0f1ac428343bba6d61cac1c0837900be0d3c1a3807506a21ac438e83bb15ea31f42f3896b1b9d141e2e2850726fe1654327937492d737346e384f11b921ac4462c809118a36ca404c4650a6e17bc420880d0f6e27923d9d5832395179e18f8d731b8e37348fe86d32b924a24668939b0ca62f440e6827f1b7a1c4c1d3830b227d0eee9b584f12eda0e0c1c08379063e0c1c02f834f068e01d41a885e723fa1b4cae49289273618bc3298bd10f661abc1dd8af7153e2b7457e8a7b15e6117c366827f054e07341d38ecb29a50eee3578bd102260eec6bc8dd52752335c9d98dc1039a117c4b543bb82262f441dd8d7518fe334c0e6827f20290eee08986af17a2117c3668809077609fc635897718f607344b5c3a71d56534a1ddcbd1203e405412881cd1f1a35c41dd83a72041202622f8cc7199e0a9c43489e30fa216ecb2b47b39592316c68f8d25197234744b58613042209fc92190f5202a21340c487b28bcf4dac39584f100be0d3c1a3807506a21ac44c385e71a4e2b2462d8d1f1a4a117c4bf87b1101234844f2c0a50c2614dc91194070cce0e6ca3b822c92ff20ec50a8d208bcf287c510898707e20c7c1a7834712fe179c5e889e51bc1287e510898707e20c7c183805f068e287c6ba86cb054e179c5e8858526b2374250fca212eda0de418f8307068e287c4b8c2a712e12886357898707e20c7c02f834715fe2bdc56e871708be0a9c2f38bd12c62286641f8af913a714dc42d4987868e01d44c38aff15e2286457e498780ea0d1c1a7805f063e274c1838a23130e35e46ea93a91b7221a4abd87d31442378a511cdd912fe36ec434957b0fa6379c510c8250cdd261e02f8347130e36d4abd87551ba5261ebb68379063e0c1c1a78347143e261cabd87550df9287e364845f0e2e044c35788690f96206c41485851d662f4439b922a93a7349c68d8d252af6274a50cd57b142f1d5457d4a158a6e17ba185d05b06160eda504c17d1411284e85c856f21cd28462ad855f2165283e6118a0d82d62f4a505d63317b128262b7904c940f06040be9054940b11944f84a0385520ab468c4859842a2162500c033023927f636586c70d92364a4fccb19157205bc56f49f182d656c458849ef993a05bc62749ed9892319462c816f18b525de154897693d705bc1ac8d6519ee2b5a37ec2a90df927a613f8a1a93cf060c0bf9004936f15242a386532b91266e5468e6b179d25b629589b7186511ee23d910b0ad2442223dc56f0ada460a1fdc8c115b61d5456a42cb85963e0c78481851e610b2e16590ef031e3fea165c183030e415202fc2cb068e2f244f3899b12da0b2c1a7807506a21ac423d82131736302415489e9181e27ac602805f176656dc3f887b71806188c862850307f527ae03a82cb18120d444cd89e7069e2e6c15489e90eaa303a4f4d1fd1c0e23f45f78c0311d230121fdc66707f511ee165847a93cf25b436b86b106f21c3426489e187e2229a4cdc2cb150d25b61658a87133625b41658bdc92db0b2c03a957b12da30143aa8c0893970f9c327843c8583015402b82fa836706cc113802d0581267e72387551c8525b6165896d1c0e303a4b6d57b05963014165807518120d44165896d0552272c8fe899f1805272e64b8e4b1c3e084c0b595b12895267e5f788e982d618d4a2583e51082211494388e9066a0854626496d859625b2462d57b1189266e165834f1735168e10987d10f961f4c3db91e30f2a4314a3a82ab04f60d5cb7242cb8b46266c453834f068e2e54311805f068e1cb427882cb054e2eb2165c6d71396168c02f86b109921c34183837911fa267c1a3807510d21f4440682cb1b6e37749288dbf136b14fc4da42cb8dae1ac4264870d060e168c02f837911fa267c1a382cb13ca179c5e842cb8dae1ac4264870d060e168c02f837911fa) (ReplayFast.packedGroup 6 0x184c109823504c22cb423083e3118621c459742619516096402f80a102a206540ea86af0d624cec38d82a90c26084c11a845f07c6230c5474259814221c211acb0f166e47845a083e3046a21c45a742358b0a18c4b2e41d5869e29f41a88347069e017c0ea82591a1a317c11a8d1e84b30d3c1a38b9506a20d3c0ca81d51756096462c835b02ee318212cc34f03aa2e4c11ac195046a05441a7805f03aa2eac358835b072a4daa11ac151069e27445d541d5832a05441a7834706a21ac40ea823518d2349c56d8d6326764fcc699865b1ab508d60ea834f0d62096411a933b172d09669b584f1032a054402f834f068e0d4412c8ad118be347c32d8d4a84b34dac39584f102a206541a7834706a21ac453e825918b62024690425996ba196c5cf4235869e2e820ead3e901421b649b2805f0a9e135c1a8808100ea479c0ea82a3069e05441a3896d02ea15243aa8c691a4e58cc662827f219907569f480a10db24d9402f84d702ae0584358806d0e3a0dac1c482fb0c464dac12c81d504c211d428f4195869e2e6c0a880a100be0d1c1a886b1032a2bd45528b1f1656184c109936b10e218cc2788b250b0a1d54591933b16062c844e18465046a0f8cb93419582a2017c1a383510d6206546e38c7d1b9e188c9b584f1118a3722117c16b08d906561a88b6702a2303c050805f032a21c471d85851c6e18cc1668df52af61d5471c4195ae060aa410985951805054603a8c0902a201d41a78ba482a3065438d81510142017c03a83510d620aa4357827d2e0608bc63b8cb3193e1b64364845f10e2202cb098cae845f01d413e9703032a0aa40a8805f04260a046d6822f1b290a060ca86b100ea09f4b8181510142017c1a793e90db212dca1689d91cce310400dc21302261abc154871b08be1b24405847723c6206c414882728ea0cd424685870b123ac43ea816902ce1cdcb91848b252200fc00d812484fb1abc0ca82a90e360544050805f069e01d41a886b115d62d4c5578b3127d24af422f86c90c464dac43884b70b7613c45a585852c62217c43087ef10a22094a3a888908e60d5c0e3839b287a0ae4b42419582a202841a38075116635e443893e9096e01d41a3805f1baa1b246e6845f11721abc57e81130e2e2f442c28195054a1ac495e85bb27d212dc36c80a10e3a4dac27884771046214444481c7060251a4a1e41958d5e20a440f936b09e211da0a8c0a100be0d3c1a380750d624ea40a888b315fa373445c8dd50e2e1b2c08986af08be21c45e8858510521f2c40f9723036a188c9b5859d09e258f20a8c34f00ea017c0a88d451ad2353c460835b02ee355a0a8c347069e01d49d480a100be0d4460481511cee0bac36587ef10e239c42c288191ccd054603a8c4106a201d40508c0908be1abc4388c350b0a18241098b708143017c1a7807506a20c1c18f837926d613c439583bb02a2065413e8281014235a46a788c106b64f0c6ab428187760d4403a834f00be0c1c18f936b02a20de4278819504fa0ab45938e3d192a397410985951c8d028635780a116a62abc598821308be18242c285071695028635782ad0e36221c3e587d523c60bac22f86d10d160a042f995b701423a12175cc9f2b6e39da13ec4f11b5a2bac63b8d951a2a084c154822f8b2a36720cad1fd25122ef49d981951696395467d8d65110e53446a14195855a1c6c2c2816f158233b46798cc3110e117c357939c82a30eec38d936b0e5613c4bb68379063e0c1c02f834f00ea0d44358822f02a2065435782a904fa47f4369928905d62a746378c75110e117cb2f42eb93de117c36882eb155a3154b9c880a85d70aa4357871b0b0a05bc414880b153109f615484f105d60f2413e8ca1154e0d6c36581131d664d6213ec46105521abc35886d105021f2c4438ab306b614dc13e933b13610f261548c79153a31bc4a9859485d731c464c82a90d5e117c36882810f96221c55442818e36478c41485f30b0a48f42838cb0832b05441dd936b09e20de418f830700be0d3c1a3835118b2317c54d819518d20d6c9e18c60832b47f494489ec82a308bc1dd871b26d613c4bb6838307020de418f830700be0d3c374861304260bac14091fd2b924a24329819502a20f246898d092dbe343a1e4cb79251205bc5d14151a5121b4c38d84f10d621abc44382a9022627643e887cb0fa621448f1882507f6350c5c1845f0da219bc6f9847710520f2425e85851d5a3aa44c2815087f72ed436984f108be278c2dd8d9b1c4a361a140c2eb0776084c117936b09e25db41c18381063e0c1c02f834f07f61bb444382a90f961f4c3ea91e3104a0cd40b58d9f05521c6c5da81130d5e117c3378df30d92598434584770b0a3ab475483c9097a0a0433194b51d6e17144e446ed89e23464687865b1a0e1d54abd8d1087f74dac395831f00be0d3c1a8850707f60eec15682eb042608bc38d830700be0d3c5d586af110e1f2c3ea91e3066a05ac74091e11cd21614366868a87f70eec175822f26d60c7c183805f069e1ac41ad87552b6e1fbc3e7888717420e56278933b13ae34b49e18d2e85d70eec1098613045e4dac395831f00be0d3c03a83510d621bb453f850705d62b5c56d83fb0b0a18e4adb933b0fe22b2c11a8ad285d70c1c3588a970d5e0ab4278863306b61b2cadb87ef250e20843e787db113e)) (q (ReplayFast.packedGroup 6 0x34c77545f18eae5ac22e0c9fd0e71168e06a8fb08b2b177cbac80868b1303c40434587828a066a29ec04b1f31145606a80db1dcd141e028978e897b092c1278f8a8973199c7bf448d81f2204a1ffc6591d220ffc321448b8cce413a23ac1610a7911ce38f871d0a9e3a443aa975088e31074a808807121111b6236847103ee07a48a6447188da44f40f6915e88db07ac0fc81f5228d11ae87d81eb22190ffe2a787551d210fee0fc968287ef097c1e4c1fd03b500560f882e329ea1f7c3f087870f4200540924045827a0b8c022830faa6a0c3a1ddd7611c9d0e7654980a516e50e5637084b086170294a03400f849a003a17ac49305e90bae2128776859308543dc42819422284a13ec47107ee063c58142618c7651e212cca7b06b229fa11ac6550e850756232935728b506e62a1951c836f132496441b38d5e50120d5c4fd2d0e48cca064169803630ba05fc1ab038900060268277017e00043b1416781ce53c421995ec82a3519ca4a40a182c2135a03ad7751779017e0408e92807f2b3458c8ab915be1abc4ee401ba6d613c405088710c4605a400d816706da0df41ab81510d621b4c38684b723fa017c1a7834700ea0d4438e8175007e55ec1cf81b314f206b41cd81b703722cec59c8ae513d22af20dcc46108e6207c8f1947514f906de3578ac311822b5c4f48ac6835b1674b428033035a50e20d9c6d303662dac42a8b5c83671b4c10981b302d6147442a87b90fe61d9c9ec8529251a284469d41b3836635546878d5713d232fa0d9d47523c6212c4054169a6d6006c0b3836d01421b4c9b286b10e1a47f402f834f068e0d440b4932f0da61ac438e872b073a479c90d85470a3e0f9c30581b30d4206dcae6846b006600b411341b787ce0c2c21e41958d4206cc30541698142006c369816706da054498785bb23fa19345c08bb31a861fc442887eb180d059e050801b0da64d94358870d23fa017c03a83512b921d142fc872d0ae2479c26b808102c25aba0a8c34717920d1c1a78b950d5e0284358801b0da61c3425b9365261e47f402f834700ea0d449b588710bb213c45e8803f2af6479c26b82a302c20e241ab836d1502044c5e5845f08ee208c3df8bd316c22eb4b358b7c807f4dac28f936b0c46028400d86d326ca017c1a7834706a21ac438e968f0b821a849c189332d09006e00d8347179a00fc0b38151032a117c00d8235068e13fc29b8981107e1c5c0ca803f08be006c0ea823502261abc05083470d62208423b84b727d21c3436a8bd112e258c20b3c151032a006c0ea823502260d1c1a88c811b7637840528a0b1169054600d834717b255ec00d81510eaa5bea01fc3470036017c5e5401bae061ac41a780a1032a075411a816702d206e400d86d50db2054422f805f007e4cec0db82130d5e2edc61085850c11006e22f870d101612dca1691e32b6e006a0dcc6b100be05440ca81d5046a00fc99d816702d230440dbc213055213fc4ec865b0b2a1af436a8e050b0a258a0b4c6b1007e4cec0ea82a90e36065411a86af00be0d440b48c830a2a326423089d92c8a27c435e93a682d3059c0ea82a90e36065411a81130d5e02841a886b108be1b24311936b10e213c40b48ca30b0a20a44e687cb0be105a636482a90a6e1da42ca4167807e07541548195046a1abc050805f06a2059c650845f0d624cec642871b10e232c46549631107e59120b3c6b1007e4cec0ea82a9046a06540a880a10426059c311936b10e213c40b48e111c2e1614366896282d30aa438d81130d5e196c2d18e812e46161436681b504c1059e02f8c1c807f017c12c8c1d04b208d40ea819501421ac401f88711d1e1b3413e403f8502084c0ca845f04b20754154871b046a044c35780a100be0d3c28584b919b2207c41391e310361f54a3a8335110e5c8c0db816902ce00fc0dc82c9105212342c285870ec21f7c17586d518750bae35886e90e3a1c349b2965b09ae04ec0ab831305c63a9a164c3570142017c03a83510d621ba435e86d10e1a4d948f384d7010204ec0b0831307121f7c15187f704920d8a140c19508be09640ea82a90e3608d408986af01420d44656850b19b2207c16486cd05010b264148585050321c4658425982a20d443aa8b6d046a09640ca81d501420d3c358828105be4fa436c84b7285a5c0c00d4281814221c4358819503aa08d412c8281118e05dc73c42818d9209f622f82a90e36044c357858510521f2cb91862326d606d427882618b3a0e6c4e6425980be304c3aa8150846b07541a88347069e017c0508151032a08d412c82a90e361abc358862326d621c4278826115662cdc5a48b4f0426117c25c85850c621b34b18886d0d1620a43f7884d0faa207c197847306ae0e6c2ce93412d0a06d4a5881ad0b760b24a1e85a505c22bba130c23500ea268212cca1715fd08d60ea819502a2017c1a386b10e3a08d457f8af70c66117c12c8bd10b0a098415282a715ba4fa436c92bd096e13442dd905b07fe2bcc02f834715ee1b2445b86b126762bc4050936b0bb215c44d38af9087614dc916835716990986364845f0e2e1ac499d8af10d5e21bc50c42358d624cec0ca81d50d5e028402f83510e360aa411a8ab3154e2a8413088711559098622f9631107e274c55442358d624cec541805f014205440ca81d50d5e1ac499d871b0552) (q (ReplayFast.packedGroup 6 0x10c3048135041647f4abd85430ae214a425b893306d20db46ef8a9515162a1c5448a8514f62a0453f860f2d1211941f282150da220fc8e5882d24562a3a499d57b2b9257fc1cd8a02841715c42ba89eb01da134c26886d31266082ca8b4933870219da09ac6090ae215d42a18043096e103c1cd8a2726d6280c32c8933026a4a244e14a278c12010c2b894512b9255ec20785430aea0e6c25b813514072a545458a8715122a14355968908c213f497e4135826a0dec50149a58eae2a4a4afca3b2a064812304c4d5003650ac304953f02c60c9498a83810f4a26ba304ca2f09aa47f48f395050cb2182412082a28c1350ac26a91fd145e539ca82895f00361b4c021871f08ae0e24a8a873f06da151c1f3843d0a4255944d2920b0c121f544f58a26947718b411d860a947344c4330912c945f135400d8a2f0085267e4cf91d0946f0f9caca4a2f8a8e14841f3956a934b148451747a58c86234c3d2817d134928ce29095fe90ff1aac43f4a2faaca07ca516c6310c6e2e224f6ca8114fe29ec53c8a8f28e227b2515ca7d150229fc53d82f1151d28a60c482c51e3d2206440826d0302063477a451581be1452513c56f151928964d4899a8b47412c333902688af115c2d14a11847e598a4afc6d329f64e7c0198107063e0db44af49d793ae146497589d684c7098c93f49eba5e2199c09ac13514211f564f5916e8b3700c4b1a40f78cce1f52021c0f70086057426d83dd07b24c5435d82db0b35288e5fe897f8eae2fea3e9ca2317d112e63e986630971202633190a28f430dd443c404381ee010c2b884d48ddb20243d081830dd9257e4af82fc80874dac07b84d50aea150c4bf8a1d13c609b46f881350086111c511c75717d524ce13681350cc224ca510c4312e9928162ed826c92ff03dc29484d50a8615d49b5897e8c13281489044dd89ba058c1c4448b8c12198c24549e395261d5c54a45e9950a278c5458a890bd22a3a07bc0f7143f1b4c50ac71f2a29284e35d82d90e1507ce0f98a12940b199c88040f7803603da09aca05026a402207bc0f70ae215d450a8529085e28741368a8b150e2a0c4778a94943b0904b00497f885e25fa50ac0f7085e15c42ba85430a5225fe4bf8a1122de2a2c5438a95150a197c49e497f9406278a07bc6d32dc20dec28f80f683e7199c50a40f78da6151cb7083570ca650ac00d9603294e13d49cf897f213e45bc8908a112096439406f80f703e62a2454a9675150125fe501897e9433006c2934a05940a284250bd12120123cf413e9116942b19848bb4a13a2de198c8db48c5a272231482549a58c121994245426d934a09b2508d0e5209605f48904a05831606047fa4a038cce4bc23d2c8d30c8627e40be8663209d02d62e78086815302d405487a522c127e6863902302fa43fa41ad04b1ef6060c8724643a24a190a080c835020127c690d80c50bfa00c4b1b49efa242412c0c48f7a93db09fc96549eba13e46148ab8fd5001f050400749e997fa2fbc5f89675178d279631886351631275e5f5850517c1231e46389d7031a062c77d499f933e28740bf8efa93c72a142238a8293b305f40c48f2a91d323a47cb49d79eb6062481347a584a2450a2edc7a51bf2176a4e8c71f2be104d60c290b281fb03f409a48c38f72230c2238bf4801f0b94007453d809a14f24d8c0851361272603f807b09b5208e23688230ed9270e1ee85df1363020426d4777a33642644f991a31f9646941e2877692cb40bc0c48f62835306a44b249af951a26a63ad8a94934b22047fc817f1e0d26860b1832a92d7055c4b5499f943a3fba4cecf2503123fc24c3c08528a9096612c8a80930b05f40bf8f0a93033cf40c79120816b02d4054497f9506113c54649779e06063482549718312062c7bc48c7a202231c80045558aaa2a324b5c71f02664e7c36f94668d172a3c2de8a92827b1a2c09e49638e3e588a4a9c659134a26a42258b00926724cc8088f45030642ea1dcc3d5077125060c18f3c9267220482b818b031a3c2a474c18903163bca463c18f1e691e0e32a935a872f0e5c96a458787960f148cd40f78b0e1e0c07b48c5858a4612437d1231f62109488d47cba6820f7443745658f96159229ec0510a7904f609e8fdf0282400a461c7b917c51f2e06f87ca8acb1f2c07180db1e7915562b291b90aaa46da2b2c55d0aca46fa42fc43b07aa217a460c3d5263d22de45b917b21260b948a748b7916e4234170907e916f0b8c173914891670b8c173914a913f0b8c17390f690f31b7c0e54873877e46a2437c5df040e5a9a42fc653087e10ec1f683b690470134411484b81be03848b9445781be115a414c2e120d5168e2d184568d17051434545a381c6168a413d4b7006e06a4a22480b90160f1c1e7916690470144027907c903f015c0fe80869037012c7cd48138abe26ba3fbc5f10fed04f60a38145027a41ba405d17307964592404cf3d0cc23d12403cff50cc23ff23fbcc430eba30c23f0c0d101ba3eea3eac66121151f4e7af86611ead1f2e3e580d901c23d5a3e5cf3501ba43fa069c0d31f5a034479a47b9889e112c5ed47a1a17619848594507a2e6141c8b447618db22502376d0090cc24042345c14b027e3f8a337c05301ca021a22bd43508ae3eea321d0ff0cc24412304d02b0cc2408a2f9d0291f1a109481040d381b2) (ReplayFast.packedGroup 6 0x4c541a7842e82f727bc8d34117943e024e04980430eed024e12d81ad02f6196402193811386024c08b840b080a08f420480ed13622844151427d87ba4a3a12dc093143a045a11ed32704b655d20d6c23d008615fc26a817b80864f141bd81178126010c9c0871f022e519442f4117835a05ec11e809300864e0432c81171386135428d89c913c61e942c5903c822f05ec0498117047a05ec32c8043270212dc4e187a50bd106b60bd823d00864e0432c857f28ae190c24581f303161a2c2aa417b80864a3404986d3287e4e041dc853d278a0d5c998823d0e3e09f42788457035a02441758643091600f40a2801b06d20db40bd81712a1600cc0de81e30d761c142368a2b13d227cc28a854f033e1e743cf88232aa6161c43945159406044c606875b18090bae04887032be106b6021933127024a344dd93c500360da41b681ad151e2a245438a8514f62a545408a7f0d9a0e9c22f86ab0e2a0ab40e694d2835b010c9e2836d06d2006c9c086e90a2a08c426884d30a9e4a3404986d3287e08f413e84f107720d5c998871f0f4a1c1c38189e9027a1e9422b853d0a4a102417589f30b36067c33387990f3a1de40d6866912fa1db41df8fd121be39348aa41ad8fc61ba403e80af03c206b44be82c30eda0c541df917e8b3727e42f9817d219a107c7d1451584fa138600d852087532fcc5fa8bc702d60a0213ec043047a4cbc2fc872d278a0da40ba827c822b045427f8505181909f62bf89eb144a0a04546423d870a024c11e858b2abd08f632c87d300864e044e183a90aee07cc99485150772024ca73872f11a608f42708a8f15122a1434583a7235108f624581f3030a234a049c27d0126010c9c09329139208f406580c50ca6166c999423d8c1209f404984d50a3615dc4e489b1008619649c089c325ee0ee44f193290cb2289c151834502ea0e041a6823d0ced1826021809304fa13542bf81610c1109f6021827d0eef5c7c9cf427d80864e04049932904fa194c38f885f139227c228ac65310be039c062803107de58da13ec09304fa196402184e3a65226c44e482a3270219641bd87450d1a577a13ec0432702024c25b8659138609f451385e884fb010c99480931392032c26a86592702270c4d89679077205842bb80870972122c0f983d909c6063c13e85150eed1dee4d083888a2b1984333917908ea1dec7e044e18cc2199c8bc84e11f81034e069874489c7036c3f04475a2ce199c8d240d38e8e1a649fd40938da6010c9e2932f01264e0499880d308ea105c271834306f60d340ba8515021a27b228ac17513b227b2271c3190a2a249a069c043278a0dec04986bb00864e0494693c526621b4c38f801b064a0d0c1b6837d069a1c2c4b583dd100e4d4c0de817b02e258a4017802503c6138c2a784d30afe13c4078808703ca27b404986bb008625ac9c0928d07720b0c9e283570dd214f4069813d13d227cc175819f0f3a1e7c3f19553062a2592271c52709c5201e02193c506fa006c9c0928d096e2502049c04301260dec9e24677821a1bb44c2899d100e06245148f311e523b942128b988127010c9978093082e4f141bc836900364cbc30285f90da60d5412385158b2219da069c51501a51f56a9e813288eb180c2fc87d508ea10423eac57728a10bae88a886f0cce0baa049c043278a4c4c04944e38aca254c50b87d50ace138a175d10321fa3eb480082eb20d92506292842f128127be2128fd493d327a45d849d18cce40024c2c661130926764ce817f02fa3bf2049c09313a215dc0219381278a0d5c998836906da0dec515810d13b3199c4cf49d180864cbc2fc872d085e4a349c084b70fa6250613685e88fa7010c2c7c37d2789024e50c8092821b04347fa89d92165043608689d902fe3c0a086c9412011024e021932f0bf24a349e29381096e1cb41be8a050bd1010e0499519008502fe05f860a8127043404980430b1e272481e458f8086162e1a28174822f2724a21410d80864e5c0218117021a150c0ba95c51429077e0ef837503b9045e3e9809300861c7c32c810d0ae2514420781171386163c2c589d0822f04342a1804308a6548c9ed87d30ae2103c1ec945102ea4ff408b95c5012627bc4d884db03be058c1b489c91362196413c8389068a0a8a4e8c6db013a2742513ca270c85202640490848fa71f4c0ba8042944f12e40c4848a93df15d41d447d3812604342ba83690a864a241a38571096e17a451187d313ae111c4f74a15a5124cdc99c935300fa0dd432a821f297d043626a80938086024c04886d30e3e042c0b9810d1195024e02181750086024c50a85710bf251441a283432b8a114cb149684942b010ca53817494072ea43ad8ba092a7254c33388c693cb55b41c4493392161d6c49244e39c2a3012049c0430da64c4cb7040438126010c39e8a148087024c0218a1f09c51826ade840e89c7196494489c302ba136c98a83d92799082e8748fab083a438a049c20b0c1215c42ba809306d20db41bd84e28f072e9c3ab8ba889c727ac09aca93150e29fc0b68a808127082c30485430aea15c409a89c9136250fc29484b70cb24a244e184e30162024c01694fa81274a240588381048200bc04987a10546077c32a827889c727ac0f988d315162a2454289e50d162a3c2719478873f4a241ba8782835b18941cf81ac8417)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42cad340778216002403b95a702c64e5c1c441458762272a03bc2c900ee042ca88814501720d442934145821601dc16495110cb200241ee95a70102177c3b5840b080a1964239875d0eaa257c3268c4480ef0b2428f800907ba042ca7295a702ae04ec1f8847f0ed6051403b856f0219022e2ae8a09050101de2b2814503361e6c3ba89530cce01dc82f808b1e2105162b2814520e642cc4b59008828b199c4e8906d215a259479a410b89c20b22048c499012103de19c837681230bd43a2408f8eba00ae3aa8c44801300ac047877900121264048408f8056002424c94e30be65444ac7808f0c85033e3ae87551ad500ae16480cf00561de424b80092a2203dc3f1852081ef03dc321813f08fe122c43d87870f321fdc3948515037a115c3d2819a8207060c46940cf805600243bc80918ed617cc2af864280570024015408f944e157cbcb402b897203dc23f95112b1e190c2b2819d2a32122c513844e8013002436b86b307061c2a004c64305921b5c3e98009093217cc24e8493099e133423f80cf005628642f9855f07e210240479173109645b40488474811f0fc42f9855f0cc23b4c8b491650716023ca328456811f122c0a2808f033d00ae2af87d30916051401e80df0cc6199c0cf8ee123521e643ce8801020611d420495210a4e1acc465930f0e560b44015410380a224241df84250eda3f5c0f2866e819f17cc2af8a271519024620d951280130024321408f87964dcc3cd4077827e066c3cc88090f0e21ec77d400985921b5c3e9848b01ee04fc026808f08fe21ec3c787890f1a1e1c3d387ff0216040c0488077019e0384425903d28864c5caa0800880ef1f4c245803d0f3201dcaa7917280ef198403b8067101625c428340778cc21d8c03b81ed03f228e48a0915b05ae090ca58410381ee11fc36b87d3091621ec3c387990205042e07b847f05921b5c3e9848b10f61e1c3cc813f011e037c08186670cc6067c770855f0be6148408586b1243925c62048550820704fc25c8a270205023e32186d70fa6023a404c7990f361e1c3ba950d024d023e164847f01ee1e94245887b0f1e1e243d387ff1012033c06f80e11096159422b95211c4e023caa0920700130fc41149165001228e2404c0f708fe113a3e9ca13285903de07b8808889f03d40a2844e833b190c23f88d302fe0674404813f01f2113e7198126833b03dc09f819d01f2049c22787d292d73cf44b2c87b253e55124a9c7990f361e1c3ba89530116418c43d8ff492a73cac78a894f81f25332487c92b2d56243a299cbb10a662f0a164c2c926d61fda3bcc0eb2b1d1bae3758c2e8b370414a0e42c98dae006c164859b0e0e0e24ab284cf034a03ac3bc9515129e1c0c39684910e8a17a24a7c62b135d166e0f9801b2ac90b2636b859b0e3e54541be836902ea27ac00d956523fa381c1ab8a7b15022a1c5458a85144a0b222cdc37d00361b5cab287792a2a4e5c4f5859a9283270417f42f58dba1c7c0ab82f48807540cb05895f240e100c2ce4827904e5e5a1daca93152e2a040918a7e85eb519c17a813086130ed4b5d830917fd0bc61ac82f088d31c64234419d81b20672061c53901850b1e0f882c68aab02642aa493782b25df2468c61d2d992206324933288cf1a5c49b41a983f606a21f6c3ed08cd00460718010837707c40dd48738d5a31ca437ce070bd1217e19d838888db3ad42368ec88e5b1cb40ba48278eaa2a5a411d4172079201e028804b1fa500ae38e86a10b2e00aca7f937a8fc70574a16835328bd1de63bc8ede8fc31acc2ec870a896b411c25a90e08fa74a7c04544b583063de2090d3830aa212d2015d341005604823cfcc2f129e5b5a2accfb3201a41dc7a0855910f51de63338ed68eef13e4287850b1bed1cb639093d28d733b9c0c78f888d170b8c17090808cef09347a641bd8e3a06f4048903d069605e2332c3dd0dfe136a315c5a3106a199cb0b46278ea22a4a304c2fb0cd24af22f9d17911a246e22f4c5e90eb61d5462345e9986216c63a68c328b1316240f9459b8b361d6c3aa8b588b372d243a68b468b17195cb7695948b13122c0c784b88b0f106c20f8f908aab099c8e1453d92ea14f46f783591b5d14f64ba8d02838725c40e14515a87e539ca908e2707ce18aa136c26d21c9138e2fc85ff04e111b60c5817d1d850ee61dc846d03020634798446da172061c7a1414b829604fc84743ef87de11b485c8185201d11b6503818b1ff50fbe877905502fa44aa1dccf8321de05fc89542eb868a4e1c1a0426da1961994878425ba962541c413423d8b623d020e1cf01031a411a0e0c26d1102070478e818f1fd507060c381851ded06b60d68981201106b64bb818903163dea090c6270382090c2c4411782320bfa049cf971de6060c7d4404380864e04049815d022e4a3432989c909b6217c7b583ef26520312053c1b5014d045e02181210cb2045c2714121822e010c9c0809302ba196426a89c3047a04842bf81c32629048608b80930cb2010c9c089c3047a06b426a8577024207cc35c811513c508f60d681170126057426d83d909aa19640219381138612e420795190aee146c469864302fe278a0d6c1171392024c0ae94cf022e024c32c80432702270c25b84b9035a190ca8c88d302fe17a20d6c117012619640219381138613542bb81f302ba) (ReplayFast.packedGroup 6 0xc3448544698d7e365a128c25127a91136342867f0d0e25d42764449acee2212215c2a913a1109e043899907f1100628c8400842f1414a2d81cd255502f61d3863b0d9a1614232853507ca25c4420883f102a2144416842b084e11347128489091e197422485bf2b3e251c234877d042e02f24b8c53512e1278e442883b11161c54232850516112766232816b0a6a25dc4b849d182265bda4e5ce850eae3a22440ccdd249a22024e1c505138311943618535074e0a640ea884110a21bd471249bbad1a490a0d4c1a905b926be23289dc93030a9c4c0499d8c9e581a46ec6d111b92616232858511b920262e8804710121c4240bc0d7102e21224c0c73912fb226444b96bf10310c16afc830492ef0aa435489758e36520a4b8c16b2c3925ae2328b1092cb187c97c95811101257e1568d108b4b18e42d2845f288d2226a2388888e1f1b54359870e92172674485450f83864472200c40124bd137613e84dc83930724287495da24243940bf8f7a82031c84080495982d6252a0fcc35d03f221f24a9c60f0e4f1aac39347018e020e22486d75d29c1179e2f389e71e7205f477f490ba0063cdc0c190ae91d3044c2454643836223ea11fc0ed047e5da225cc8d30c8605fc25c40a184fa0282007c0d5001d230e12782512289226e8668f5d030640a243dcf5d031e45d2301c5fd0c0619aa437d1930cce458a425c3471b450f561ea84d6907b1a643854827a98e34d2081c48b020612e2409ce7b0a06384a221c4431ea9202e28280a8901308140e247b983960782045c7b90115156e2ae8b8c8aaf156c40985568ab7204c894855b223d20062ea85d3010d1ffe046977a8fc71b64386869306011f861ed86688fa710dcabf47a7852656422abc5690aae448a3cec2e312b11e6e61887998a0a307a3b1cc2f2dae1d441dd45a38c1e2372228c1130b4509de36c9568800702049ff400184ee00043b1877d0006114234ac6950d3a0bfa3c8ca7b152e0d7c53f478998822ef41ad8bd28ef30ce462045f7972217dc5ec47759eca3c5c1728f508edb3004b8d8c188b4300ec2d0890c8ddb0c7c38846e1843e0d9c94946b18c16540cb86466f863a0c6c0434563ae0a2f5a293c5271885157e2b18e9c8aa7154c2af45678426226a2afc6b10aae157c89345638ac6159c2b0911e81ff03fcb7a45538aa619ba358d1bb0ada44aa33bc3e5107a34a2337c5610ace44a2330c753152517a66228bd9178605b4607455d97022dec0b68b7c8a4f2f5c0918bc0875f19241d79318812b389c05b8095087d143e3a4903d07dd141e764817f1d4512f61318670892737fc24e8251092512764748fb289273d4c80e818921f511d681d90d903063dba239c36d25121e84bb282fa88af0c34153835f275910f621e900f1e86060c85c444f89f2143c70544459efa41340c190e68887110c222824b049e3ba2222c6771dd9110e2218183088a092c1278fa0888b3e9412690be888712f480c824d1f1d10f621e8ffb02fe3c2221ec18902fa3cc2205c6252bb5100e20187590ea62d62201cb550e9e2d5a1ffc6472ba50f2e1e083c723390efe324844281bf037c88080db1e81037e06f80d91eb50ea60ae96b884fb0f7433941bd861a05ba0c8c61f037902460488191099e13341d4827c875f55fc21e43a99216266213ec091001230b2121c05300b210ea048c01b0a42024439086d72a2a090c0c884cf099a0e1414d82a113320a7cbb492ed04f90cbe23092f486071d3c496424380360c0c0488009096e0d0c7038242852b34f4197821316b5024614a86d701224b141bd81908123024414ac01b0752064426784cd052a26643a78924852b0ea40c884cf099a0a8414f892c851f0a3c14a80868753006c181c00906050ce65e9835d17150c0e61f874f1881090e1218c0885eb17f4301867085a30a9c43f41bd882e19c20c8c191037a191ca9542c987c625520dece07001212dc0488343037a3022048c01b001230fc0488c0884fb070445541bd848630b2048c009037a30b470391fd00361b5c25b8091069a090e5488ba517f22574611409186aa1aec04888f7177a2f4c5488b711716308c1ac816b2ab508de127978283f3475445741ed805e57720c8c1910ce617440c841bd8a1238c20c8c00903224ec4004819b803630fa0c8c0091881042e15481910f221e5c8f1889127c5022e5f3844517f10026045810b001219641a8801b03364dac32b801b2a221c7439581bd092a288451b851e837b147c1f382372cf9022e085808b092e06f4004865906a2006c8fb819a837b152c045c10b26d6147c085872b0e520d3ca16800906f6523c1a3801b06a20e141c08659037a05d40f687cb24961024b5c94b102ae0bec045879e83db042c1a7942d0cb2002400d835103360deca478347070a1c7418186510f3e5cac045c8270dda022c08641bd82161cac394834f285a006ca88865900120d440cd837b291e0d1c1c2871d04fa1b8432884032c46209c3b583a9089604320cec3af0071042e437810a8337259c02f84de821700240cd8a1d06f60e1408584970bd2149c38f9515118606b44d7419b80120dec0cd83d9033a1b745198742833b066c26683fe833700241bd83810336125c2f487430fee24cc26782970a4251443f0976a833700241bd810ba91e17a203bc4610f850026004807702c2)) (q (ReplayFast.packedGroup 6 0x63403a439d873a2fa21cfcb8b186a05bc5e940cfa8b2152a03ac08b07fe033c03a939924e2563c37a80cf030e191c1cf47a1a04a43240c18f588deb0df494485df08d915563ae876a88db05d4081846c80eb061c1aa83ff02ea022c067838906da242c2aa859d031213540048c3d00ea2ef445c816d1a89167637c8c2f0ad204322aac0cf07121cfc0c3839f93560d52067c3ff030e1674ac78355073e229c045818724e24e642a583550c521c742a481750ec6033c37a85df242649a42aa81448deb040c37a479f8a7a113e3a9844e8b3b0ffc045823b82ea242c2b0802b8a9205d43b1802b04760622015c6f9005630f22b0c54b02ea022c45281c0889f30a45ec8bed03262dda1ffd701030e0d541c483ff0e7a1c7435b965a87ff061c1cf854923d61a6c2a58355285a0e5408f93150066020c04085df038a492a1ddc79f11621d542f4439f8a96061c0f38354853b2d845bb8b5f02462dca122c1750a4207020c6c07b2629061e14e835107fd06060c086f90ac230ba0c0c1811e5a063485a41818302061c79f40b38cae040c3bc408b82ea14a405180b3048a21e471383550b3a0e0c1bc92890f4201f4a0b839f2d9e5b8c36f825d1c0e1d0c3d285f90c5e0eec2278be7185a2e2c5b88c230c32022c91a43bb82ea0e0c1bc928904ba01fca8883bb0e521024a5447a190f2481405c802f06aa1e849b543bb8abe1e941dd47a186aa1ca4204840a8b3b21e41aa8e27048a02cc38f81750b3a4e6493880eb06fa563cbc3942527ba0e7c944848b0c521e840f085df2a06194c23688d313361d7450986b182d630922cec87906aa02cc38f83890e7e167405b86232a05167643c835526d621e41aa80b30c520e241b7873f0e3e1ca420484050d62167243cc35110f111b661e8ba51812044c236487981660ffe1ff86ea8b5f16bc0f98c3c8dd71fdca99424591660d44a60824489175614b164245926e02cc1c4873f048a19c4290942d126e157c37540b38a9602cc9cc9271126e03ac6cc958f053a50949c393191b461c7431492130bbe1d8c067848b0deb30f4236c6f50df228da14ec3510a9632946d140b38a9602cc1aa81e70a9222cc3b180cf146a08ee0048c3d0ea63102059c54b02ea0d44122823b053a368c98c890d0166148c2ed802f005a11b44e2429d86a2152c6d180b3005a047a059c29d263202ca08bc8790102045a1d8c133026e00cc083948a872b0ec41ca426984d21432512cbed17d22f140918bae916330f45de8c4102462f4a3cdc075174912be3cd84f90a22309a110c6d7095a2894257805911620882142d58b0509116e1e6845b0f09033e0678c3d0ea63a7a500d02d1ec2060c86846f5a0621bd481b4941a5165b4a441c6e51281131637c84c4886b220c4c687108313062421a477783c2078c0408a008d371a4434d86972cb515663bb849d0a1e15bc20e855894731b5cabc84b0832318840c84a378dee414a1fcd13522c208ac7b741db87f2076a310c5ff2599091e00d879e832319cc31081910b22091a1fcc3f903c528ce0bf8f80945f16b4bb348b3a62a047c03d954a8d1722cc345908e846f07d411b418b831a062c771400f801e434a515d0771e3205fc8334a299fc6405c173902c83971b940e5415b82b65cb250aca151d8d012e025824f26a1285e50b8f32944b1a3434884ae9093035c20f8848944346c4825846f2341003e8338fa92196003c8614185abfa28840c381851df92886792818f1fe1287e8b08fc522fa425400791508df70f341e091aa8003012c000417b8df605ea50ccfb321f641dc886800f22011bee20d841f1fa50f4637d83d083130624782817f1fed06260c4817d1e59285e50b8ef902fe3fb250bc18902fa3c8250acebb02fa3aba509ca13116e35ea2e6c4cf099a021a05ac5cd01691dd63ba817f21ae43041739064905320a48374a13987a112c6e148138d9e25323e2c7c51cb51e161e684c4889f113c409423981da08e43c240bf8c4a02fa508c18320a126ee27c850b1c95117634f845d074e1b34416924713752826360884e92af414489381891f0125364a6930a8327084c05286190325245648a8956933b071c4ce49eb93d632a2503d4bb016d28167b89196940740d47b4818f231121ee43d902893f327e4501818d03023c8a501d0cb02fe3d6a4fcd0ad2202061c79a49efac1e27bc0c681811e4927be4f790ae93e727cc4fc818b03023fc24fcd63b206527ce857910d030a400a4f8c9f1206644340c48f6693e353b40c5818d1df927be0c38f3689db13b42f349ed83820cec6ff40958c92389c97c809493d7029470843b7806e0eda176c1cd06be18e42c282a70d9227ac43694d30fb2121c17644698d9211a23d9c3a70f6519fe1af867e8d0b0c1c438467f84220f9438c867f0d021a148e68d288cff0f9438c8299167e210433f926093d719041af82a71d365922430c61724c1178e44786ad277a178c43044138c3e104a234c6cb08d127a640e845893cf044c19747b1842643143d8883b23c6476a1fec613042605ac4b5850307c602941fe49d987c61134166465b89fe196a167c6b7059e16324e8ce2b02da361a4bac6ef110d25c615486af12e9251e2c2842a8d0f33e492d92508cf31b0c4ec444d8cf2113232ec6c90a6e2d322dfc2af05b913b639b843c83a7074c2e79606891f) (ReplayFast.packedGroup 6 0x70407fc02b068605d204ec02b069e027404486050c0e17fcb4c81ad0112027430286070bfe5a64015834f295e368a04ec60700560d0c1a786bb048e027416c82d529c623dc0c080ff035e09ec3d592892d4a0ebc0598279031a0c6c2b68bcf18563a5c3758293170d089e4f780b3075d06be015809d03020b641c440ff8c0a181c2ff80fe8303091c0158607013a538c47b82d90c0a17fc1a1834f0d761cf41bd836f12c6545429089ef03021bac30385ff035e089c04c83a0844f28ac4f783af1432003c17281ed82fe3d4a0edcbbd23ae2f4a04ec02b068602241a78521013906be2ff81af03b5027630286070bfe070404e81ed044e49dc375424780560d3c03a40cf9f0228448754089869a00ae044834700550226015872101120d1403a8369019e502c08781ad8dd6056e323861f2e5619c2087d4250172580427740cf8056022406783452abd033e01583470dd6022401580cf06760d1441189e4819f0d14b6795d72b264c642a540b381660b8c1708f0f20ba05fc83540b3863a0b947a690f902fe42fa044c1ad01661964067802b0e42526c1b486990dba49941a28223068217fc11283a1021e49c49cc8385070651340e282470111043e01580b3019e49941b4949b0d320d042ff96cf0db61b741a38647021e0eec1c0815b0cd90eee8f580cf0056088c0f183af285a0eec25f818c877750b406791eb097e1dd483a82e32221043e01580b3019e49941b4949b2d9e1b6c11181e30dba0d1c50b85e7021e0e0448582e1075f2efc5dc875917810e86066847d25b90e5630d95da863b41c4789817f20c10c6e44f906e860b0c1436286cb18890c165df86bf17850b063a78bc084f35ca4868424782b2047415f86210681091618282fe813f027c0b941ef9aba5b22047c61f25125614045808e82070beca5681dc819f00ac1a38521048a040c1c18385273249c4015833b068e091c94485df019e55942d7915d230e07bc8c54247848a212c015424582060e140c380b380560d1c03ad53900ea1d4c059424192fe2fe2081c103035b00ac1a386ea820700ac1a395650a42536419d833f0e42023cac481ad04820e04149959113e2040c4ab94fd09aa125423f85590ed509061c48673030e54e42af81632b4d08ee3fe84588317093c24e818b0d71087688382e521f107be33197848397020c042832a83872e3c5c8874b1719043e26e810e833b054c1d841959466449a0c3c6470731022625f87a1030e065404481f503de44ca044d77b0ffe02247964195a1ae3db40c19038830f3e9c77881831f29040e37c9788819f5444ac740bf8a1e070c803818f1e7502ce3ac8c4680eb310c3a78c44805701d41c0802a8163077c13c402b80560e1403a40798d622f52015c0b3020605d4058890b0056033c0c484992a621392015c103005602cc0ba80b10bce242c03c84730f3602fc0c481458012010a05fc1750df230bc2b68f0d05c62efa015c0b3016201e401540b180ea09041aa936b00ea09041aa8a1d0c5202c401787290812576a059c18706aa4dac0a281032512061c1aa807500f21ca439580b3264a195414685470a3e1c741f380bf239d06363ba910a828b15242a5810300ea051403c8175031a01cc8f5811f193600d444183ba831b061c03a80790165061e03c83510dd5051612088b282070dec03a40b380be4c5203cc075070a01e2047c5472b0a152a03cc17500ea01e4047837b05260a6c48585e706aa1c7430e80b32d9e4a24ac291ff0a8e285c04582e1175a2ebc5db8b5f03262ee2059c08f00f205d403a890b05360d5406781890e3a0a4c30e847d03821ca41bd85e70166152c2a48497092a124408182c1244e5d4c4c98d348207187438e81950a7a091c1f3844e819f05d42ce408f80ea0a8414d80b90c3e481405983550e3a540a03cc07505260a7c8f5837b00f25b3ca98854b0d36072ca16839480f301d414d83550c3a1c741bd88b300f24a2496295850d1a151cb64808b0a3d018e5e78b6d17c6018c5dc408b99ba0f9c92683ae80f301d414d835506f60a84b808293048e0d5430e871d0a9250b42a5855f0e5201e43cf83a080f30f9c1d784a52cb501d60ba808b00ea040c0678379070607044cf8079011e0c6ca9886e506ea381c3a1824506a21ca42fc928902ea04340a280cd005e57920a2c6670bce2e2c616824f0ade3e7a047c0790116040c0ba80750706267c1bc80cf011e0432087c4bf0311023e1838667177a023c08781890ad230b2087c9871341023e9449325073d01e6045810302ea01d41c181c106f2179c067854b0a92368c3948079063a179c03c810f1b461c744cf810d0cce1de4039808f031215a43b1408f91821244b5c858b2ea60fb4029803880f31e240478078819f040c03a808b02ea02cc06781c106f2051424589ab0a45051608180750ac2033e9cc815f019e5b3c1954103a98201d2059c6470c92152a03ac08b02ea01d40c683ff0166040c1be928904ba544423641038712242c1b6899f021a199c3cd40b3830e022c03a818d07fe0d5403581750a96152411d80e706fa02cc12e8145114d02ce08180b3187a280437b903f1ee6060c86d40b3820602cc3bc878900e609d42c5821d021e067211dc08b031a08ea015c1750056242a1ffc075030e022c1aa861d25ba151c2a595850c8e12f41be80f0831b))) (q (q (ReplayFast.packedGroup 6 0x22749a48b732baa191461b86c7115e19261a28bd48c7f01dc04586d7260213c49e78581036e14a448286b9082118a65f78b6717662e0431f86170cfd189618f82b709cf55e4465441188221d3461144118e9a2fe45de8c09174a4b7c3658461054e1d9c2f1440b8dde0cba045cc47185201dc2c0853f0a52149404581d909e2303c5ff930b108a1d9c943888f26922ddc2278407a7de2e441a28a0b17b25b4c1a68baa8117022c03b409f813e5074208408b8b0206dc6148529181e2ffc49e860f120a310203bc52500ee1604203840b184e1604203840b0a9a14a42788239188630fc30f93190c924fbc273816b17ae1c840c095bb0115139e5c78c1b181a4f644c4883f0ac620841a188771751102e2a685292efe08ce3a684632eaa4c64b8393ef04661d2c60c423384f61924278874b18162dcc5c686ab29ae185c10881ab23ba22344458bd50f6e208439082330302060c66e839b1be5101e6238c290b02153429484f1047231146208c1d181e4c64b8393ef04f62ddc5c894d70c2e08440d5888d111605943db88212d16062211cc659089d076635286ab1cc101de29285810a9a01dc30f92a526321924a4f8239011501de29285810a9a13c403b8407184e139c623840b0db20c7c386868f0c4a18a432086330c7234040ec8e988c532f5c4ac8c1a8c4b158ca2783548817102c3198c3e89cf4f0435a8c27188e102c31986391d31102e5eb8c1b178205ac1ad894a880f16042a6852909e215841a18c3f184e311c60d863307ce39243648c0d17822ea4153897d0e720d7c5c78625125d01de29285810a9a0f9c278862908160e6c203892f06861584273852909e201dc3a693a517162ef46048ba50c820d7c365898080ef01dc3078c4080ef1ac403b46b9863e4cf2358c46517561f0c60746298c521a6e611874d185118a6294869b0c52310460b86c9181221fc5e982a9174918a635a84d489d313a43a68c1c89d3183c232874d141613a43b3888f0c511a6e3a685290d621a6c8f08e408d6311943a6869b941613a43b3888f0676303a205c6b30815139e34d8c2288171494273840b2af11a6e307869a88170d0c1bc840a89cf14942c083430a5213c49f084e7177a2e946048c1718461b4416844e7a7c20d0c30784e70d371d347258d5b1cd2367c08993bd054e222c4399695060e1c3c74040779c8201dc6a84629a77a2eaa273c74d183a1d3430784e7111a4ef46078bab29ae0d245bb44e789ce0d0c205ce8b0815183643f8c0e88170d1420544e78e9a4f8430684e71785183636a83790e19139e1b383570e9a50cc2c0852909ce1d9c447860f0e9a1c9c60744e790a21efc27385f51722094c61d460995162a4c4e08a8e8bcf1d2c549454b8a962a5a2efcc230eae30922e5c5cb0eae288c5ea8231184a306405e8c368bb70da49448655043e02c605892488b97308c61e8c1717f2270461a45af8a8655c45f98bf717321b344c2459d82d6276229dcbe917aa30944b58c1888fb029429d43a388fa5d2208fc11f262a00d41d1458b8f8a30f22b6c3af068113be99c84ef266d0e8e04183a28ad309240084561863e1b6499e4559855a0d649d042cd97ee2f1c5bf8bf316ca161431e82cc8a972a2429b8a8a8a8f0e2418b8354831312ec55f8111031114f60c486f9121511f63a5847c88933114ba48c4518862e9c5b98c1917f611249e4452392e630da287cc1b0a6e309a26ec2af06010eb61d68c46888f38442238e2e885310a41b78655051202ec9ef44d78d9a1eca1cecba718160e749fb44d58f1212fa227c44f1d2a30fc3a88c42897f305c5de8c3f18123b745e944bd97b23b745e144a5975631141868bc2893b2f541ad8bbe8917380470f9251192d11f65e0835f171d11ee5bc8b8310ee2e02236cdc5088e36ea231c6bf0d923062227cc451152311a16ec67d05b90ffe3a68a9087db2a441ddc74d15290ebe3498982875b2ff460d8b8f178225cc61c43a195221d3454b4015827e005218dc0e706350cee28b895283a719440e9431d863e182218dc05707590b5635589f485931adc3e541d58a6a075213cc4f908c5091e036806b0349089e2bb958e8123132404841af932a298c50d89d4831b024426b40ff804e03fa0c0c0ed04725d2a0adcbfb031a2ec207fc06d02350276372884709464882031c063048e0e14015834f030e1baa047d5430b962632044c4310c9255fc338406380c600ac1a7818080c700ac1a7852100560d3c375802b069e027404780ff00c606bc16c80890712056c11341af8a9656246d14089835e0dec031809d2b12187c2a5873f0ce1018e07f802b069e022403185fb0c021c7c29185db1d923b0c0bf8da32d963a8a031c08900560d3c1a1808f05b20b5407f827906f6287401586bb29c65a9403a928911ee1bac13d829323fe0ebc059847b00c5089ea71802b00ea4a2447b8227254e1baa13cc02b011e0b6404e8343069e14a41c4835700ea1cf439f95150a421bac17a860b0c1a157c60f8be3179e0b24618406380c62e1a0d6c527188d023e123871f011e06b40ad81af80560d3c37541ad848e023c015834f0dd628740c3418d978e048c5ff40b1851a02c2047c02b069e1bac015834f011e060638f8074811f06340158181069e091c0478522831b00ac1a786eb06f600ac0c0834f00ea1cfc9d585228303) (ReplayFast.packedGroup 6 0x2a0453e81351526268c230885b0d5e0aa435f883f27ce07e4547969d14f5047e1168c2906a2146c2788be116d618640528bcd04261c5c60181750c3a1c741a7801b173e309411281130d5e0aa435f89db036a1adc46896a90b2e281c610839b0aa2047c1c98585139a14f4177962b182108b628d84f106160d441a7801b066211841168bc5172e268c5f4816b27b21afc4bb422d869e006c1988461045a05acb228841108a20343cb82ab12e21afc1ce42ab859e2d72116c54f11da2d845ca89a30d5e044c05283e308c217bcafb832f108220fc42283cd101a1edc42887cf0f2e11f4155839b04590cc65e48bdd16ce268c1f1859d0e6a0cc2185c4f106a2303c5058bed2c2220fc4108461069e006ca18830b022611dc245883f0f9e320465a897512e10c2e1a796111082203463482cf814a18642ed830a845b1adcb5488e1059e06d4487877f0459176e30e86b70a3a281c796846f1169172e1a3803e8b5f161431e87728a3b114cae292548917029445a440b881600fa223cbd3109e2e92205c40b152e111c548446d80362a4a223c01b0c4d102e00d851b09e20d1c0ba840b088e11b470687511c1511b600d846d187a37f46dc86bf109e0d3c698446d80361d445f44447881616042238c230ea2006c61244478a52111c2ed8845250e2f4c1a88b710b3a1cd428e4447803618cc3a884470b3a0d445b9444780362f52205cbed188216042ef86110816392c6f0871b2c66172c1a8853f1952111c71782131d7a493c31a83e123c9102e29485df14160f8c2758841107e203441087cf06a2122c353846d0cb60d3c634884f110e044c205446d88c214a42d78dd9190214fc23695f68917373c2458c970a7e0ff472045df803630f47448e611bde196c1a88cb48bb70f8c42d95cb09d5172e38d8e6909763b04215923e8b5f21dc1a78d268ab32694548453b86d2034a277cbd718865c64606444d8d662402224cc370a762e345ea858510820854516885c874707d4956831287431d2c2244395aefe30a219bcb3716562bbcb3a8afe85ff3a544e54283820a4b949b0933e84b3302460b8c3d10ee2e92120c585042a48ea0dfc53917f9065e0b58bd6825f43b437c90d4825b1b5c99e409f8e962f52045c74b17d101de232874b17f65d2459f4049856e0d9433786e507120bf417f812d103d00fe0248a8b00922a5404f85810a82150c024852509e200fc03b8a89150a04d4b84860880ef027c2c085430a5201249dd91fd025e2a1c54292df108a4a1c5408a7d14f6096443e403f8b0215042a185290e320da404592891d16065c03b8a8708c2269454892d3269a16ec53c8617068624f401f419786d24a24294871909e24eec0cb8a910c1e2a1c5448a8514fe2a3c53e86cd07ca472c1538768813f012454a8049013e06062f38a96813f14944e783a10093060404f8049184e16042a0854309e2300c0df82252d9e5c242e542259b5630920dfcc030b02150427891fd025e2edc5e68c112b0e2e120c0c09f184e01240c0809f009214942c085410a8614a42788369251230446018bb717e6308422f86d1074e161431d81bf184a177c25d92d30b7620ba0dfd3bb032e2e7c2d18c2283130c344cb418186e2022a04fc04909e2160429485430a82027c5fe8c0d1242306c9858841107e2114428882d250e06045e0970906da5c5c61c808b017a2f5a0c0c18118721b6c326928923ee52441ab8b8f17ae085419b4181874e27dc9b68b8f23fa310a04fc0490b0215042a184f1013e5b3cb84836d0116172c097c6b32d1d027e02485810a82150c294871f0a4a13c404f8175025e1db411282410c8e4fbc9a693ab037e060496f893d107e185c410818916e50906120836f2512172a120c76d044a06dc307893d037d0896232871917de302c5e48bb307ca0a6435286c302d60ab42269368825f47f409781bf127a183cb1c81b6837f2fc45e38bb12b0e2dfa0dbc1db097d04be5e48bb30ab22e0204fc5810a82150c29484f106d23a2c944809f00ee04bc969934d293616ec35e8343037e06dc43f820f25be24f4420861710a22d7c5ad87eb16dd083e5d882a7173106de38c8c011766301c5c089af173504be097824125be21043b38851111e06dc5c58bbd186a27dc60b41b78c1e4ef40d9c3430f0504beb898c0a813f0da494485410a524eec0cb809f025e4b7c3b38345111e535c49e860f16e104be2a18bb117f2183c2d7409f980230245cd8bb3180e1194307858511b9022e74582b706e21b7cb3f837528164a24001d1c9048a000c0ee407786d249942ed834309dd012631f8c27009218fc04580770a4a13c404f85810a7e310c606844f17fa1afc23093ef0ac62cfa04fc0490c7e022c03b852509e2160429f8c43181a06dc2278bfd0d7e118441f861f27de2cfc410835707460d1474586e506860adc5d481b3073656ec1ca82450d22129c097820f013e00e4112927c836f3034b608bfc809318fc61380770c7e022c98085810a5206dc9e784f1009230345d48bd717fa118498582a902d625c439982828093160429481b7279e1b5c2788c0d17fa1184985883f0ece22743128bc10d96012469446258e421892024cc0d17521abc153835f1d362e3c61c8345009118fe31f808b00ee14942788e950e9616049f785290a7e2e346058c2517f61aac96f8767111e)) (q (ReplayFast.packedGroup 6 0x74c01181d908c61d2c0e18c2523ba2f520e9c7230a4a101408f857100ca272406592f9027a01dc278866f03ba0a6caea83890c020d5c11981d283bb4fbc30f89c9270e481401781dd0c8a4eac305837b0d2907764d881dd2bce0d5c0ec82338e9630945ea93c3183107665ff8c1d188a30ec4e08c28827b27240ab813309b606ac016827d05364812065d3ef29ce032cadd888080ef019408f857100ee04f44e489b1036e14ec1a19329068a2684151885e836f1c8c227413d80ee047c0328e950ae21c8c2f4813500864ca40db4077823e019403b81d90ae212cc390872309e2149467889b1027a1c8c1a28343074107662b884b30e42074e0ec85710e4613c42928cf101860e744228767250e223c203934916ed06aeade84db082e0f7493c410d86860d9caa4838880ef019408f8571021a019403b874b181501de03281ab0e5e11a439184f10a4a0ed43b6822500ee14dc11941ab8e464fbc292413d85260d0c1b3877a821b17a4323874706f6061a053c1ab182d0196197811f09a2134c03285712e3e132425b84f1021a310454b8c0f23c21aac19d888d11161edc41084770222044c18f80e517222eac1a68927014e2dda086c74d065e047c26884d300ca0c7c07285712e3e1b6426484f1021a04f439087d504ed04f63bc8c17152214dc506894b131217842f6895519ad04361978c2281cb0a44bb14065823e13240728065021a04f40218c0f008612dc38a84f10d56478460e8a970da20d0c5d58113054e11dc41285e2827b0434072811f0992010c5e1410d8e9a0396197811f0ae20194a4684d309a213242788bbd027a043439184f10a4a310460487150d56305c365872108be06ac07286d52a2a308c59f8a9117162fe44c483e70c9e059421f94e7087906ae29b8c22827b52341b38345043e0a4438083890e0a0cc41a082a51846302460b8c4116e24e94355940d0d9214dc46a410d923a3102072c45f171630d4176834317490196197811f0ae201949c084d309a2132427880e5021a06ac1ab879105220e24bb6813c81cb047c2b8806527021c8c19b83f306ae0fb426984d10522074c32883890892269c38393df01ca0f8a1f9c337023e13242b8806527021d3460e84bd181d0cde197811f0ae201949c084c90e461352032c32f023e13242b8872309e201949e2804306ae12fc1f94065865e047c26984d100ca0a4426484f1066e1e441fe43f3977a2bf45989675164d0cde197811f09a61344032829109921c8c26a833707db1d342fb43378e460cbc08f84c900ca134c26884d5052e13c43a6831594162ddc607955b17b106ae3a68336821b2bac2458b5280cb0cbc08f84c90ae20194021847b1521019623e832f023e134c26884c90ae2153c2788065069a18b4a16810d027b05d41ab878907121c1c2f987a50a950436264872307da05d42648723021a12fc3d2870707120ddc4718a150e9a199c5058ebe821b1c5439180c3097e10442748c2880cb05d49cf83f10dd21c8c278844909720d5c1bb81ab08320f9cb3e86570182389c21c808707e658d40f2803506aa53cc161813d133e0434485866700ca5bc418a41ab8186102c307874d1852282c60781ab127a322a25cc72308920d5c1fe448b95fa2cc4ba18b2688fb1c8c292447ba78a0d5c205444987120c941aa440b8e4612fa1fec72307db0fb419b43e389725464513439d97fe30a496f8c0e87271a4c17e41d5874e0752198d4010e59030eabb80c313590cbe08f84d309a22664b2643018cfa0c02061d577018614dc5f842ef8e960d745d3894325ce0eca12cc61b161a170c96e85d3137d09063dd86630481047e12c803f023e172c12a8c032d9e006c1124259807e047c2e5825504b20aae00d96cf0269096601f811f0b96095412c851b178a2f74b67801b05dd096601f811f0b96095412c825506625914420880d02d6146c278834f2d9e56fc167832f05550cc60b58d4118020d3cb67801b08ca25ac5cd8bb318161b444bb4259ad9e2f2438c861d0c8e350428d871d09e22f2c5d6834f2b7e006c5ca8b612d322f5408982a7014a12ec75096f684ab146c12c825515f22cec5828b210e36006c59e816d15ca5e641ba971f2e12248c58a8a7b0a522ce442c8b2c84ab096428d84f104aa36dc6fb871b003638340b68d83069e5c244918d2f1c12251c701425584b2308c601801b184a0894bcc971f2e12248c5f9852918420954608432f814a0b36109973e84ab0f8412a42598a36096454183e304b22a4400d813515265e64b8f970912462a142948a8f04aa2a2212cc51b09e20d3c12c82cd178a2e5c5ee816b0426006c9c78be90fe605b43b38baf0f264f62166c25909e20d3c052801b059a05ac2ce8213065e196cb9f8ba4865f30241fe863718024c945c042cd84522e545e98bc917aa0cbc5d6979906ea5c24166868716f90cbe15386c5061a21a49ac87d10b0a20345e8925128fa2f1a12cc2590a3613ca12cc34f065e0dd4bcc83e30e32146c278971f00365c2449185290662216c41f88450ece208494382590c22112423d8393042a4e3c2d78ba287272e5443b8bca86632e6c6058bef179219e4600432f86a20b3a185cbc505df2ebc0b68be8859f2d845b38b5f02da08b600d8b72823f00fc20585cb023e2a2c01f840b0b96047c28d8719069e006c54b8a871506) (q (ReplayFast.packedGroup 6 0x16e1b9805a88271b64209438782820e1a231c06d00d601bc038892d0e9a2492224c01b123d10fe2a288f8884f016402a85412b2d0dc636f8371084d016e02d87d724e5090e2a18242885314d423284888827015c02a841280ef192c03b4427856e4bba212c05700a65b6a211c05900a646bc7ee841d2371105e02c8053235210947eb441386321372208c05900ae1914ad4440bad9e191cbac805300de0a4c1b7935a88131b3c48d440797422e7c5d5871f14fa101c5bc944f06962e645ca863508960f94a25852d108220542144407973e2eac20383471729101e53e81d902d62e8427c8b9310c61fcc3b394c3286e2e747038b9882f705ec8d64405ad2230fa159c6bb05661a821f9c6af2d25077610a81dc827b15cc09e43b7893654520c9c19316e50cbe6b3849f273d06c63b5832f0e3e06c44cd8bcf183e05a41f98529151a006c18f91fd06da30c42579603170e02748fc8215271e2e82197c32f076e30ca0d8c169056e1c841f98a8d06ca54c43728343005609dc25188ca82d30cbc0d88c330e9a1d440b48c30836306c41f38c3083632ee419785f1036210145e741b1865e183c5468343174206c442687650f324ef20d8c369251230ac2c294a70ca62fd48fe8b870da60fcc3f589f70b76304c359870b03621c22202c32f0be247f45c38bb9151a350c9438891067630121f9c32f07ce30c42028bcf080e2e1c10a840917720d646a187f10f7e21443a68c3304a60fca204c3e718620cbc3a6971f1865101e1f38c31065e16c48fe87f6880b0f9c618832f080a30cc1b493c50eae30ba202c3e718621d3419743fd8a0616721f9d38118550cbe05d8c33185a2a341f98bcf065e2e1c8fe806326510fce32394a709660d0c01543bf8526061a197cc2d017630ccb678bb904920efc2dd83f304f60dec944832e87e702ec6198c2d0c8e54a21dfcc2d017630ccb678bb91a861fc442887eb18564a241bd8c52817730b405d96730ed502ee3b5801b185a16646188b870c822db41088617151a0fcc38b8c0529ae22343df88512b5a2ee41af880f258630ac2c281cd1ab2217412b83a508460f7c05d83bf17e90fce2948b6d151a006c61895ad0b322ee45c386cb06be190439c88970eca535c60243ed924e4ed4952951487cf006c3b543b780361d3461843a9820a4e521cec3cd28b90e1e0f582e50b2509e61d48091117904ae240812a831b063426f423f87ae28bc2d683b6829b05ac13c814d0d021a243b388cd0bea17b4a1742038346068404341c58a26503a0d7c6cf073900fe01f85828053174401440ed863e015402b87e2805303b44a486730c0600a4209861f2b3a01b40378071047d03b633986030052104c2c184d309a203b4037823f008d03b633980290b06180c209861f01da269c101959c805300a4339829b070d00a6278861f0cd6192c339827b15624b4c220957b0992134c268829b054219d414f80292b5a011c0e2834311e206bc0618903125a241c314974311d50e1e33983872af61c4401f8029064a20221c3c38726690f8e32b865124490ed62a082aa87432fec0b68bee873b18f40e687bc866f30dc0b68c06865f2e1c50d8c2a862b381c2a1804305550bbe2a1857e85d7132402142d7931e05b44bd42d3a5f6549a155c11f0af50a961e083f529722422151c71510c109ce2b98571007d095602a92fe84a3010c9dd41dd8d9a07720d8cc1f063e0c9470381b10dae12443828251003614a460282551ac2344469d86cf05a9095600d95651c0e06c436b8325063e124438282510a522fd44098bb883630c9418f954918561c1424a86d70b6e354c2d988fb0c0206c4baf4251854a1a8439086fd12be348a119c6b30dae17149bf84950e1106a647b86df06da28c4b7482af062e547c0d44225a3f2084cb9783350ece5c520ecc01b069e00acb8f4021869e187438c81d300362a044558a7d150e2a4c5418a970d520aa427d846100422a3c9f3883f13a64c6c54481d7264100860d181a10c8a008421341d383a6076454841dd874e161438d846507ca21b4a69947f102209442f241d988da074c1a3801b0eba5e5c12a936a83a70d1c1554181849e07d43e040ad814e3102009c0d7083a004a01cc0230072047c024c4c70996266201cc11f0c4219cc01184c70302074c37280650e4613c4a2c85252756191401c86e509964eac30095150c8a01240c880af10010126391854706ae012418b83150e9630946058bfb171a2f5429c82ee80931b940ec835505a619f44ef884680730adc1b280491d1649f4122845326a60414056803883b316fc1aa41d3a5320a4c93b969d0ce62c7408f41ab844a300a0c0c11f0046132c26389990cea019418285710e4613c429293ef26324eac32281ab030230946228c0b17f65d2445041818b761d2c3528715178606046078b91187611844ee81b786862eaa0d5c3b50bd205d41bb83892eda552416b84ed0d7610242c641818d4a367c7258b411d0233d43f5884d0eca1f349a48e6d19520d346ad40778c4209ca011c07700465c7c09ec571023d008e03281b7023e01944d889c900ee1c8c29293ef027a008c15b8365068a3a2c08181630356032e81e82ea8047019408f87230a4a032c0118180819727240ae942d03560d34a2f402382ea047c2b887230a4a01944e480cb25f2030c9f784f1087a) (ReplayFast.packedGroup 6 0xc7c36c82b70e42139a0e2c55f036104d6150801c813709dc36c86b325f501862ab81b08053145c08980608043003454b8029152200841dd4029801a2a5c0e28a8f0d8e026c53d8021152a00a44468851048604d40f3891b14fd090e006809b03ce1e4209ac3a500422a540148885001a2a5c04d8a7b0c8204d453c861704221c5c0e28a8f0b0a215c1ef8893115a14a421096f31509079e0108a95001a2a5c3a595ad15250716322800d152e008454a874b25462a4a04dc00d152e008454a832b00422a540068a970bce0a4c09a8a7900422a54014888523c6003454b8123013629fcadb8a8106ce0e243398707007d04d60108a95001a2a5c3a5874d152659cc5484021801a2a5c01081b100361982010c01b1526003454b8d370c3a49dc9b58a8b0a3604d408f8347004104d609a800d152e006c54986bf26d62a1c545846109e201240f38a85068e53ac59f4135801a2a5c53d864126d62a2c543851b15062a241a394eb0cb900a60068a9707fe00a454181c5150d00a60068a970e961d3c5498029036100360e98a95026a2a4412185290019090e09a8a9103a62a54123800d801a090c5449381151e1b3409a8a910c622a1c22f81d3152a1aac38a93292e3e29ec53f81cd04aa5e54a6985bd074e2a4ca398a8484ab5c7c53f82a7055a29f41a18a80848f04d454881d3152a183c54382470362150c542893d1515091e09a8a9103a626a2121c24303a62a5409a8a91264a29ec1238529291a5c7c9c08a8114fe2a3c1788a7d279e0032123c2431c0e2a140e98a95150e091ca46971f27022a0453f8a8f055a161436782d51515091e0e98a95026a2a442a0800c8487074c54a8559026b074c54a8135151235040d89639048504d612381b1150e074c54a96cf2c722a4c09a949b06d212cc36d81b90a522a3c5428da51515091eb1c81d3152a090e3ac8a928017002c159413d801604f2112c00b055500fe005803e8407002c101421d80160c5210cc00b04e5085e00583b48073002c01c420b80160962072c00b01c90126005804880cb002c032411f8016047a011c00b004502d600580b483af002c2e64179801620020b9c00b051d048e005894881ff002c0eb40ef801603ba00ec00b003903b60058674810f002c4de4071801649ea037c00b137101b6005829080d7002c14b405b801626ca02cc00b134d015e005899880ab002c4c9405380164862013c00b010d0096012889f043900964149070801b1d6c0d8400b80a60164013843b11f20094bac80550016003445589191146240c4888907017a0d1c478402580da01ac0378071004a24b2013c8ab004e015400d806280ab003448c8933004f002c00688ab00da01ac0378071004a24644518903125a5d641218911120e23e405e88f100b60dc410b8122804b003448c874d004e2492005c00d00da01ac02c805500de01c402b8919004a24b400584ad0432009e3a88448801701b4037806b00e20094496800d1232015c264800a804b003448c8057115601b40358059004e0094029806f00e25d642a084270b2a090c488825502e6241c48f88f90b7a03fc47f84ff0416108c20b817b0b0e107c20d857702fa3eba02bc179115603fc123800d00da01ac02b8027004a01bc0388919036223fc2858173120e1184076975900b60dc448888df11d6161436781cd142e5da41a58349124a168c47240ed8362003448c806d00d601bc03880ec82f301b4035806f00e208940138025115605e4bac872f01fe091c00689190362244448388f111fe18c427c816b08c20a04294843f0532112c1f2878b1fea439446c81130a42147c1a98406844b24b400685c88433150423140ed8eaa24b200cc16b0449003602c805304320c0c00680190aea15dc855817b11f1006614580ed0606153c16b806d00d601bc038801912590d6637c8fc286571d3c0d8400d851622ac00685190a2e0c0c01489fe86070c0c006874f0606196405d430385ae01b4035806f00e224b210cc2d700da01ac0378071125a0cac181801882d30d141bb4019801a016447581690e96247c43a8029120a244447989fb001a18542c2890300a623e400c897311be0864370842511b223c41ab85668607003416b806d00d601bc038830286570a2c195805504ed0cae20882d700da01ac02c805300de01c4496891111e20a2c363841311ca026c07688df012207e400c852921550a2e16b800d00da01ac0378071051624b216bd63906560b5c03188aa86570b5c2948647001a22ac19588f1120e14140b582252baa2362195c2d70a861504bac800d06e2016c10bc8ab11d6244448188f911be085c48342d7896622ac02c8053215613641ab92750c8e003447c891f11e2102c1bd86a511be4eac20088f282e3191c305400d801a048e1a38924801b11a44928373069e048cb6788f111be239448f806d00d601bc038800d125905be3a983e6801b016402986bf03f214a4855800c82470d441a7837302e224c4091893f1272256c49a9759061a05bc4a8417191d622ac1a7806b004a08a490288f100de01b4195802702e2047402b805308da11ec1c2835908860b5a1acc35911bd11ee455805700aa02cc485446d86f6061c1bb412392d2258449c801b024511a600d892486e7014c149805700ed0a2e3a5891e824724fc091895a84330864145864b2611))))) (q (q (q (ReplayFast.packedGroup 6 0x2600290b721ca0024875856b0083160c0d84009a85a0112002c08306f200140f681c5008a07b4283951502ba001400480f709360f52004c1ed008a119c04185072a2a1a341a9815f000a27bc004847f090e0ee439e85488013257413c8183078e103c020814101f201342839515009e3d0411e80dd17be0e1c0048497010a0ee40b38454809f0f1c020814101f20134070894f070e1e3404281672aa500160f689ef0a0e020c02294e302be03e40a0804f04c627e406f81f512ba02242c1951500d211fc24b849b077203dc20d8127078200143c64069818615341dc404f83da0114283804f0bfa17e4034853f0af60edc21c406983da01a4219857e80d307b402789ef008a141ca71815f028225740f58419009a17f42fc854f010610e407b852907820974241819504ce01a40bf8f7500821dfc1bd89f880d327bc7a0803b01ba08f4034816708d5099e0ae85ff0bf20f6469c921084bb07b402294e302be050407c808306ae0f0460e8c11024e1e34401953b07560e341c7936f115907ae0f685070106022402240f7a23a05fc7bc404f83da141c0418045009e02262bf873d2a2a160a027c1ed0afe07b4027858303da01142839515092e1532027c1ed13de141c041804f05de099c13480f70a19013e0f685830832153c0f6850701060114a8a82f70db21b8c37282f9010a057c02781eb028208dc4ae8267086210cc21b826901121f4c1e5921b13f2037c12e86670b424aca133c1ed0afd08de0ae95bc83f7383cb6841ed86fa020a0b3c1f103ea059c3d189f8834b0f343c687870ede0e740708f40832f4544345909505ca45f2041c04501063dbc0bf911329ba020c0228f6f02fe444c16d80a3070a0d341fc8b1316c102160f690fa8107020c02280852eda27ba0c1d11902fe3dd2042c083008a02148f5815f01f20c1c17181410f3a1e3c3f3819703060c4c0f581f513f21e8c0f6846a8307020c02280850305065e0418045010a47ac0af80f90f3a1e3c3f3814105c6059c0f8831303071be4a168194810b020c02282c305b60b644f7816703e20214a71815e82cf43cc0bf8f4882bf3c640bf907682230444505413b8dae0244386413381224efa08cc3dd0cd1021607c82e302820c3c3ce4083808a056407397010106028c0638a0b010a0464aae81110d765372063c0e72e0206e470780c6822301e43a8874b02222834b6481968223309cb648c22810b1cbc042849d0036048c3c4874d020f065c61340a381ce05641a1811d005a0afca0480c4810b1ba43a58527069e5372041d4e3008b07040738045070a0e0c1be9619030a11d4051808302a6069408882df05c204c4a118085005a041c47e80c52da2099c29f834105961cdc50541118382011407383852c320e0c0c2837d08ea028c0418153034a153c0fa8111019e1be40a783130fca1fa440287c70ff620d444a83110f0a1064124847f10cd04a639b83608223070402280e7070a58641c1818506fa11d4051808302a606942ba88350596199c39b811114162f0c62082b7026504460dc932911fa219a051c1f5038203e40a082e3091a1e74161878f0f921f9c43587f906261be4067958f0a9e15d441a82cb01c6199c39b82870ebe0d841148723291102167a981832039020e7f381831e3101160418ff91e5e028c0e080e7070a0e0c1be9619030a11d4088804521e20f741ed80cf2086103c41a846f07ea2f72022c1c101ce3cbc7fc80a301060e14b0c8383030a0df423a8111077a02140229067028e036c01d86630dee4abc914824904960144861831b096904460a381f501b6009c08890bd058e08ac3ef87e50f521f1c15a82872186198c1da411183f6081c86190f10496198c37b92ae808b3fe40e08f2f070606140a383852c3207d404180a301ce013407a8045058a42f445d94e921e21e341038833077a009a022cff903820e0c0c283852c3207d41be804508e9020e7fc8f2f0146070409d815302be419c0c2804d01ea020c094878d02220e1418a9618822307040b080cf079a4392041c1c102c2033c0a99067010611fc240848321de059c25a40a38222028c0e0818307a211d411b906705c60e0c0c242378222028c0c182370776033c1e884750382039c16f815302620694a11802d070a11fc47e96d12c3214fc06d82cb06e61cdc49543bb87a211d40e082df1d860eec83384e5065e508c16586bb0706523c0488737094a06121ddc3d108ea0eec171818487a30df40e043bb8706070211bc0a30222024c0888183046d0ed633490f0846f028c0e0838507060df4b0c818508ea08dc33390e486e705242a78111014607040c1803d070a0e0c1be81a3034258640c2847503ea1be41e882e12cf643c486187e12085004e1e0801286e304540104353aa4a4eba1a4c01b278a25b427a9196863307d4aac431583ea20ca04ec31901390c0e2958549077106360b085750319016e02c811f00b50bc638c898a856320ec8f1964708c213fcb4b41cf839e1ebc15842d780362fa2159d42d29ba047a155c52f03610a6629a8bc6852f13241124291855212ec147c45f0b0a1b34415428b8d1a5582139c0230b05096618b96e905f61b94a8f4255824619cc2c182a1053e0162123c2930ce5090e49181a883cf1d6c623413386820e14310409bab56026c13b872103ce0244a35813283cf) (ReplayFast.packedGroup 6 0xa6c13d81750389066e1a3837b00c20e1402d8197034a0a6c13d934f033658040e2c4ed039101861c2805b032e0714a16811f00c107266148bd917da1ec45bb419397d202240c98c24838b016c0cb81a5069e04460888074834b0dec26c4111870a047c02480230221066e1a38174832f04f4031419580b60e220c5c50f188d060e09180dc809b013440d417f8246241412a953f01b9059e02d964c82bf1d2c5d341598da611e2088c05b18860e1401f804918361b0c25b829b2b7630e4613837103aa2ff4088857f12ca1492088c385007e01240ac8c470a1e0a4c5c795bb187218f4613805b1886306c3618c0d08be12dc14d8b750042153409e8111161a05742dd882f074a47744678bd706862facb0088f5175105661c2803f06e256ec61c861b00920a4c5c7829b16ea084432c827b0c8e5c5c1bd866b178247fc9cf84d90b7654fc0d7813d0d150316b268c43030e311c35f861b25ba2ff493b8021029e00fc25b80c5037e0f941b88c0d0d4e11840ac8b3f17520d0c2b1415989fe279a0a7c1a103460e140bc8672818b309c614834f0c3a0d1c00d95bb26d61c5c6018b9f24ee00845e68c25184213c428d8351170a08541ae85850c722f845b5887d018a1fc4608961f01fe2fca0a6cc452dba309209ac5b92b8e16d2020c55f008104ae1a7942d0b0502ee02d867302660d0cb1c82490b8e04d405d85c7029a2f0a05dc3430b8e0924099813500b60c94b1c83770712048c00d80bb06562f5a05dc3430b8e0924099813500b60c94b1c83770712048c32c801b06ba056405d812b029d056632c874f017504ae2e389fd0c8216ec0ac87eb025639cc6a185310fe90566320884d248e1fb444c8d431bae17020a7c133003609241608135864a1aec95286d9055e04d41698300829b16ec0a6884d0fd630ea0a6c7ed1a862f620a1c9ed0316231a09fd15322c609347e341358db20fb2095c5bb0b8e5d5a02dc99100b502d6349883c80b702d41c282a1053e016c27041278d26190a092c16b056104760a784c48127002404941178a5e053200cc505003104464fd820a8203119c08040fd827a1482077c6df022d03a60eb843481c31c542f140df8e2e0bb206dc69708b9031638d842a816b037c05a8157018a015a05ac0e107020e1407480ef06f60a8414f95ad00b60a4c00d80b5101e03f205ac0e901de03841bd82a1053e0e14ad6805b01b60a4c9b381c10f2202d207ec4f501ef0114010849316f503a607780e106f60a8414f80df070a56b41c0805b01b60a4c22080e923fe055cb1284410036152401081b1075a37fc3a485110d1614ca079c1c1004103be070837b070a0a8414f805b01b64a9414d9387143a56244db81c9004103a630f805707b257fc95040e186f6037c1c282a1053e56b41c0805b01b60a4c14d801b01fa057445e8135138e180c43a945f082a47fc27a80452a3206c41818a7e81bf0e142af82a1053e016c0d840dd823e160a06dc29f05421b5c0eb930481b3187c20640c7919617ec38940c587b24ae2042c083010902d64db8348814735140b68d24813302d4388408997aa006c5eb408583ce3102041c7530e9e1d540cd8c3c80e700ac0104069945201a480c82e51fc901a617182e11fc101163458196807703bc2bc40178d1a0e4a00ac4d10bae1c42008c71d0d1e1c8438f8ec31416041c3a68111254a283a004c009000a5484a3294e70a2a50fc390871f1416041caf4874d141d00260028ec328c90016004837d000a011400480152186005c865815929c6419c86c80a305ce092c008802d0132047412c803b284209c46a386550f12013e8728667219500ee0398b7a8023001400b90cb008a002400a90c321b2092ca71906705ce028c0f48f2f01ce0564b8096d1018a06e427190e524ee004408e82590cce1e22008d4e320ce00440a0838321a500460798035009a00ec761804f00220f341e090f121d643842d59514809f0134419878d0249005e1c28008802b0e1407381592e02153ca719067009a3cbc01d90cb01b6439400b90eb0aea04640f9867321de43c41e780150282434c1bf90d9018e546a00bc03b29c6419c07381592e02432c06d90e50a9e01340a183cd002a19a43f083d721ba438424182a5083207ea00ad0e5219643c413681f700224acc124841928410026002804529c6419c79790b700120b0c16d82d9217a434c027801700d227e4115801521b209ac4a282df21ca07c406c813f009a00ec76194f7079a43ac041951480d3097c93f4017809e0014022800905b2434c16d90bd03e20b0c85b8ec329c6419c79790e500d2005c87595150106432c07481fd04be0314a77802f0dc60fda041c1f101b204fc026803b045653dc00a83c1079e436487090f104d6126c11f4069800a013c022800905b2434c16d90bd216e538c833813f009a0b7c17190d904d601a4017803327ea0312034c00521ca42dc797803b07ee4dc44fc90f104da08ac1e794ca809f0014022800905b2434c16d90bd05863cbc85b8ec329c6419c09f804d21860b9402790eb2a2a439403483bd07820f1c87090dd09360e44a84823680d307c406c803b29ed013e83390c305ca07c479790b701b204fc026801721ca069c0f883cd039e235c124927f2195005e79790b701b2419c09f804d0076106400b90e10866439487781a50255)) (q (ReplayFast.packedGroup 6 0x1c7c1b6971f013a06a2030c0cd00c21d6c6114061819a1d6c3a7806101e225e462040f18eb62fe2030c4f70a5a0f94030816b00410336b67854f0e4656b403a40b98b0a18ec1784061928213aa00dc10f0036018205bc0ed1879028e1c5813e81134e7c36c9526807715fc17a803b0c0501861a780b901460d1c030802101121afc60484471845018601086b726d6188c28d811b056604f41a8814f24ee01842c092dd0ce60f742ea94bb016e033421e80f1004e132c0614197984e06fc62340378ce60f5cacd8399006e55320c9c19317a5006e397801a82df061c65d40ed82de30940b781b3032e03b430781c517f60f9429a81c9186e1b6c326928929220d5c5ea89550041072629a83e50c1e1c5426b88412bde00820e2c1b30be2065c0dc837d043903b60cb816f01da4c9460c40ed82de2e340cb816f01da2fec7038c1881db065c0b781c906da2efc0d985f1032e07140e481cf29020d5c31b860f0e2a05bc5ea8c2501da30da0e7c16f183107260d985f1032e05bc47e8c18838b06cc2f8819702de24ec60c41bd92760da400141b382de06ae0448c4283374d4c004419782de022411c416f8ea21d5c0518c470ea2028c3ab816f065a13bc0b7871b0aaa1d4405187572e12248c12197991872306c3c18bfd184e161436085eb0d520aa4232944682df15543a880a30eae065c0cd816f17ae2f041ba800283371d5c3a880a30aaa065c3628bd718360da40dc928917fa30e42c283a70bd621344298831184e1c6421484650de621b415381b2832f24ec5eb40038dbe4a24001416f86da0da46be4003856e502c745800281db0f9410a824080ef03b41008076827f08eca9d412f875248e41124081a7fe02048f7412b825e04fa092c0091f6503e607c879c82431484087c08902de028a05cc0890ea2028e01083510146049400d834717b230a45bb865b181d028e05c8351014502e600d81968147006c620812526d6006c27883f1068e02241a7861d003219c431786451416028c6548c031ab627ac16640a387fa31a46588a09192d006e00d89e10249006e1a7812507e2043c9b5813d0172028c36e938106da006c38e872906fa047c263832f02420b2205cc37b0c3a191c33840a386a204941f8810f03a64dac159834702ea0db4044801b06fa047c02189c913622ef405180b91342123a087c12503560fc41a3801b11fa06e40e9936b03360d4409e82b3021e4ca43a384d90c5e06f40e28577070604ac167876d07fa0a620e2c11f27da0e220dec38512ce017c26d811e83570d1c044936b1806074c0cd8daa824b0d1c092834f038a06ac0de81d32c1a07645d641abac1a06f40e9801b00564e045e88b950b0a022436282df00360c3415381ab26b22f220dec1d30112006c0e482df02da4dac28d802b27024ca45cd8057037a15720e4c1d30112006c35b936b2676066c0159381172606ac5d98a09177507160e9801b17ba4dac185819b83b204f4b8f412597da58340cb8c29069e006c3b58089004226ec6a48c0f1756118426082a90226049494e4197868e2f620c9c16d181102260108197068e006c1a7872300f24dac278851b185e064c0448213184a2e9c15483350fe61e543b387ef1042302c357811308c20fa20cbc1970e460d1c04441978326008416b801b014a4dac1a78c0b174e13c4109832d00f25cfa0c9c351045905c63008e7e82bb00e4062414d86460c84013412f91863ee41258fbe803b00743394117825e4dac08b8ba7029a05d403c812f17aa146c09e82b318162fa423081132c223fec3988970825f04bc5d3414d868e04be621872f089e0064a2c814d025e05743418733068a4e845ea415d98861414397844f003251645fd812f02ba2214a498be927de2e340fc864882bb20ec2d38648825f2fec6218b730c2e24a46054117974e1cbc0d882ab005601d427c871d0e460d1c0ba807901123b14154811706a2064c041873319e2302c4a68bfa81fb05d41a380fc82570d1c0ba889b088a199c61e8a0f025d046e0ba834b0a3904467758fbd031e3e32081d185031e40ba07bc14f089d02ce853915905ca462204ac2c50456319a02bc33717a10126010801985260a6c14f805b070a0184088837b070202540b8852900c6012402b815d08ce08dc095951f05e6046ca16840f13de1aec1a189d7002251bc17d80b3035613bc5af80191759015e02b838500b605c40318111012a065c024838106f60184149829f038253f40e0854d2b8a5b3c0f7928903be045407b4057832e04441c2809507020dec0308293053e589402b815d02ae07040ba95c5068e040c21783c901ed015e0cb8111053e0a8402b89c707ba209a0cbc38500b605c4031809500c20a4c3d3927f00120704b12812b085d05c60b881a500c2016c9b5807482e301841c2857e812b0a8414d93872c0248141f5861f02e2018408881972b260e140cd809507de15fc184419b85420a6c9c39601240a0fac30f817100c2044402d8063009256ec21688cf0a9905c638f8170832f0574a2f411180c2016c1c281110b06018a088c06100b60e142be85530ed50186030805b032e06940884061870a016c0cb81a506f60e041a3819b036201844f2828100f21d4c505406183360d1c38e8061070a016c0cb81a5038a33c40ba8309087907161a3837b00c20e1402d8197034a) (q (ReplayFast.packedGroup 6 0x12c26485608097006c227814f0095014600d8a0b020e1d2c03c404b8036113c01780510072012c0838c27188e310c60693ef0d7e11842b1867680a300dc2bf404b80361492017c93b005e00dc02584c9052e06840d183830131012e00d844f0032314a017c01b127600dc017821f06ce3a2c0288053089e132414b804b070604bc2b6405386ce087c00c8d472ede19ca028c01b01364ddc227402f803624ec20c8037005e0d9404d8e8b089e070c00c805102ba15fa028c019284202fcbb38672805f006c01b802f00a2014c9e780f680a7006ca108037017e070c5c28b8f120a014a05fc38506fa04aa028c01b006e0a5c22781c300320d0c2bf80390ce6311c61c8bc118862ea42dd8456805f078c0f0802f2b8a3a2c03e837d06860d143bb9205087900f600d961a8023210c00840378a8214fc07d8013007a2414028801b0032086429481c3072a14140cd80a9017e31145fd8117006e0d0c064835d17a902fe282819b00321d2c5ff80d702ea282c05f90cb049e3ea206bc505068a2ddc0db80d187ca4f2444688852e8a0a8a028c03d120a03ec2a0853f00a2033e5fd874b17fd014600d80fb0a8200f448283950026070c1ab852907ca01443a580bf06ca0d0c1828bc317560a9c30640bf8a0a282c5ec8071842a47e41994051988a045c1a18079122a2f5201ec0fb0a8214fc2948051007a132436b93b50ac2014a028c0fb0a821a6a01fd4210b05004e00d80fb0a7e086401f8013014601c2009c0bf007e15d407d80130a8206841c281a300a20bfc1c18a390e220f5c334837d04dd014607d8013007e02fc2ba85410a7e14a402786d7276a014402940bf829e00fa038d567001100fe0098541007e013c26480510dae4ed407d85410a7e14a403840a38a0a145c60140718d36014e029874d177a2e9460486cb05a1014e5ff8c41181e183c49e403f803603ec2a0853f043214a448293ef007e014c0ad8a2507c218541ca8071188a282c35283d280e31d2c24e895517a9014e00c86e124ee0d0c1b3943f0712138ca0b81cb03fe4cdc02981c0807f006c94c803f0c96132c263849502e647143388b1d0ce5014618f95eb06d60a2a027c01b089d012e1b3821f04ee0e140d1838314721c441d795472bea0d0201ec01b0a82113a009d4e30126006c2538499043211fc2a7804f02ca002440380131fa63e5c7ec803d02fa05241e181251faa0e147de838301c606147e140138036013c0098071094e126410c847f02ca0024403854f0b060e1402891ab208e469c8b5803d02921bec06b866707060df48c0918d03ea012a028c41d036646c2027c01b094e126410c804f21c246ac823859b020a00f40a480bf272a506c1c182df100e3f4c8c091a7070a035c37c86fb245245aa027c01b093214fc10c8051009e028c2c190e52362412c2cd83a9078600f40a483851ef60b7c8b7838301a2040c37c92288147006c10c858321ca559c7ea404f8036004c03884990a7e086420e8583070a028c02786670b36559c08840a38026150405180cd0e9630a2066c01b184d028e0098c25120a308a038c01b0a8214fc7168e2f0e9a1d2c71489051c55004e00d84a7093214fc10c854f002650fc2cd8093023a054c0758385014603348758fa921c23fe487290cb009e00f40a4923103ca07dc03890f0819b006c08e8013070a024c29f943f094e126410c852908fe153c066813f234e46ac7e9904722d6035c0a48667019e23bc1c1810f08b504fe00d811d00260e1410c853f287e129c0498807093211fc2a7813f23623f540d9d04b22de0f0c06a803d02920e0c8c281858df20c6209fc01b023a033400983850332024c29f943f094e12642a082190a5211fc2a786fb027e3ef47cb970b0cce038c0a480cf11de0e0c1ac845a827f035c20e950117fe1e043a689e88147006c08e83850126004c2cd853f287e129c24c82190a5211fc2a780a3019a06cc37d813f1f9a467420e881711de2fba09fc01b0366153c23f82190932129c29f8013287e166c049811d070a028c0c28471235604fc82341b38036086424c80931442033a0c2c01b023a0664049853f002650fc10c8f972e1604fe23780ce814743ac7d490e121ca013c86e83c301ae1074051411d8036126401f40cf803612642548541181a303c067874b276a302a045c08b17d9033e00d8541181a303c3a6874b1812241408b409380360dc2009c01b093200fc1c1801b027e08640c2801b027e129c24c821908fe153c0668505106a024c25a80cf00261bec41b811c827f006c2a081750752026c07b410f8df2460207dc01b01f615042278019018b006c06240fb8036132401f80cd803615d410c83850342053c61f80ed279e1b5c1c18ba90e1a487c1b88451181902260ab808880c3043c0308759177e008408780cd01f6191c3ac8d430fe2214400c861b18a619b49e38c36823709ec1bd8a1b251230da07dc0fb021f059c06640fb8a9e1c8c03a40cd8eb61d3c620801f80c21d6c5de875b117e033407d86d3119216ec00f8c3481f71b4c2e288c8819b22fc0308249279601843ad80cd0c7a0854124832d0e2a2ef40ed8913122e2e9415681cd0d9e1ab443e929b073e286c3f887ef028207d43df88511d36095c3f5840901f6035424283c5268503363ad8c3480c3033445f875b0e9e018404ecc41174a) (ReplayFast.packedGroup 6 0x4b8c94488fd0372025c5be8b8317122e145bf8b7b171a119415686a527ce1bc43f7829b0529025e02292890c8e54bc8ff84d9027a06e493f808d0019011603a800303724a2447e8045177a54bc19e862f0a522f4c5c580cf184630d45fc8c1700be090c5d2405f8d5a0aa40ee404580ea000c944827b17a62e2c50d8c34800701349628745027a4a2447e8003177a033c8ff802107020d1402f8137008a1414611407591fa010c07693c5027a01d41c2858280eb01d41a280ed11fa010c3699289267a0c7c4b788fd00864f1409e86d3037201f4944800d012e024c05483812679005e18f86ed2bd60ebca4c80170402067204bcb7d17062e245c288db017a2dfa040c8fd02aa1b7c9448081095501f601f9421023d01d603a88fd008603b436993b5017d01d647e8043251206e40268745037a04f474581e3068600fc04980a917062d6c5c4810316f62e145bc86cd0c262612039d36329f24d82033c37d042d01361b480238dbe1b7401180d3009a508c1c18096809b01bc36f802301a604f436d80730d320d049d1807d0d32008c1a0821b01a601cc36f86dd009a0e2402f8137012d0136011806f0db61b7c0dc86d301da01cc06780d3027a1a641a093a300ce0e040068b8b1016308a011c6d301da008c067806f0dbe136409e86db00e601349cd807c804701bc3698075068a1b7436f806f00e61b6c026939b0da6008c1a19417241a40f4058807d80de191c34c81b900e6019c006808d00f902c634c806f037201cc03386d301da082400681431715013636e86df02721b4c076806f0372013436d86bd0686003403e809709b21d1c61e8bbd186a033c5fc8ba50c5e0a9c0e683a70e2a1a94a69845f1811025e037800d00fa1a640dc807300ce1b4c07686df0db61cec09e8e8b03c602345de8c23019e1414022408d80324eac09580a880fb01cc369806f0372013436d810317122dfc5c689c3170901ce03781b90db61a6432a821f2c2a01cc04b9337250201f474581de80e73a2c10f86550db602c2037c6d301da0da40d8806f09b222fc067406f8da60d0c039404d809a1b741a28b6880cf05f49a98340809b1b6c34c836900de195410f9615009a06e4ae2806703be239a033c07d051a5992026c06f009a1b4c033932880df01340d886dd011a2f7c1b481b90db61b4c03781071706305460c8bf118221c5430b82110b0a18f41f28771248e39bc3f593d1182d023602686dd011a12cc1a18529238e2e740838b8318221404068408d8da61b740768c1680df1b7c36e8bb480cf018cbcb404d809a1b4c45f86d30686153c259802b009a1b743ac8b32809b153c36986dd0686013406484b3005603ea026c6d301d9003e04281b0800300040d191e68003000401040098876566403796348003547c04982272b1e15d4adc837d070a0e0c004800123123f6c8ba90ef236a003c8cb4001844e56e4004837d009a0e141c18001143e458484a8fc5232245f486c80570cce035442481410ce646643be891307f5000611395b900120e141c180011f36419c847909f210e003e046866703010006113958f0aea56e4004837d0a9e0e141c180671f52434c00790e521960354171814100ae107c0fa8001079e43c2033c0ef230a3f0c8ae80e3083e212404686670f025dec40e806708b103be39b82e301f21e3c3fc812906c658cc0b58249270203bc5db418586fa23f20bec21f271105ce017802082db2f0c07f874b177d05961ee8163004d006e00d818a82bb006c983415b8036070a0a9c01b0805052600d858a810b006c042413f80361012098c01b09dd04be00d86ea8257006c4eb411580360452092c01b1cc5047600d94268237006cab2411780364c0a088c01b1bbd043e00d8d16820f006c60d410580362ff2081c01b171d03fe00d8bc081f7006c59a40f780363032075c01b188d03a600d8bd681af006c61c40cf803630fa064c01b1ce902fe00d83548157006c5d4407980362dd203ac38500a5015e0b081188097015c0258c2e80af015c0768c3d177e01d408d805280eb156c14980528097015c0768c3d0a12018403a835725121aac22f8715177e156c02582ad250658c45b9888b269101d6030850901da30f43558bbf055a02ac2ad928316e5015e02b82ad177d01c600d807480af015c355845f188a1b2424e807115da145c8f84071988a127476e802080af05b40768bbd00e21d643b5816d09761b0c02b40718e9617a202bc6ab08be1c5432380570a52150c43f89d1051e366c944835706f647c49d585131b05015e32386ab09b206941ab93ab23e2144c27e8d8280a7006c0c380ed187e30f46048e5900a224ec1b48c17251206e40108c3517f2145c4e08c2280a3006c61f871518122f4c0c98bbd2f32248cb84971f03522fe460b8c350a520a445d2404b80ae2eea017c01b0096113c00c802f0ce5012e26489b50d6657ac029402f8036045401b89050ba603fc2ea802f0406065c01c857e805f006c025802f17f9012e01780cf005e35047038bf901da381c038402f883200bc0258d4111fa4cac1ab805101da01c6491805280a3006c6118c3f141e2f4c0388b8a8097006c0178175083200dc0258053089e0144877814f00f1026600d81ac80f3006c01c84ee80a700dc26486d7052e06840d18383258e0884074871107ae04c42e7935e8097)))) (q (q (ReplayFast.packedGroup 6 0x1d54067805b01420652013c0e9001603fc00a8091004e040c00b80eb06b6134c268800d00da048c0c680cf003621ba013c107002e03ac1ad82151a86017c3f880230f7e214443889fb01ae094c067400b802a005c075831f0db2024408386c900161a4c34e82af05720aec03e80b5011202ac17d8201004e040c3dc8a2f03f216a4294815d00aa10e2013c015063e56b4067801701d61d540d884d304060032005c015063e024436c943d2932055caf98109006a00cc016802701561aec3b0800b07ba04642fd86010c0e21c4931806d245a09d2013c01701d6005418f8091293257cc084801b02ae50f408386c90db207e408181d1018e232c006806d004e039c0b84015802a1b5c99e831f0086005c07580ff06b603a4025835f020600541ab806500823a2ca594041843e1b5c02e838106820e0c13795f5018201fc02080fd2d69017619493bf0dae1a4c34f82bd0e1212c41eb806d09c601741a283e32d09005600a81b1002e03ac03595ad010d01ae03c80ab020e005c07580150362019406b86c70b0a1c5c07f82a700421ed407b4015820e01ac03c80ab002a037203cc043002e03ac35a834301fe0d6c07440158e2216ec1d7804306ae005c075806501ae1b1c2c28717002a03fc04d95eb287a03a407b86a3038e0aa42d240158342068c1c28711075e010c1ab801701d60d6c1af80e90206087c1a095f5002a19a2035c38301b9010e03280d7002e03ac38b80430e221bb419280ff01560a9c1c18079020e01ac2948531044a06c203cc0430dae11e2021c5d7008501d60e388888087010c2b080fe8087005c075806501ae010c0968075115a225c3f680b101560474adb834d00f102c6021812d020e005c0758717054e019406b807500d701ac45640878eaa033a03ac0170035010e00b80eb00ca035c3638585064a02ac1538043113203dc40c80cc80870c9c00b80eb00ca035c31c86c700861ce40678183022d01ae44c83f301ed019636a85c508f1012e07f801701d60d5c1af8073043e040a021c6330eaa1ce40d885290406089200bc065019e01d4076806b027e005c04380d6802f0194067806b0cc601d408180ed04f6012c021859f002e03fc3f5884d0fda04fc6a1834501d1005e369836d063e005c1c4404b80ca01d403580cf0cbe03b408180b901ae1614025809b01d203dc10a80b0809702e406b8e070046019406780ed009606c403a806b0cc6040c07f87eb109a496407b96a1019902e603280cf01da01d4035813f010f1934518974e80d7019406780ed010e01ac3269381146208ca035c065019e03b40438e070046012c07b81b100ea040c03580790422184c06b80b90199021e03280cf008602f40118065019e01ac03c861301da01d408186370d6605642e295eb0b76035c07f80870fd606c4923844b10c902f603280cf01da01d4081865312f2529c07f80e91436035c2e2815880d7019406780ed0d6601aa058c065019e03b403a81030c6e012c70381b100460bc4066406b80ca033c07686d300ea02c4384870b257a010c17584cf099a0c9c70381b100d6008c22580bd007a07848a040bd8da61c7cb1793db2702049c25040b180ca033c2dd8087028a0d1403280cf01da57ac480830701fe01d408180e91d2e171406b408780ca033c07686d300ea040c31b871f0006023498882eb00960d5c1b680e92776240408380ff021e0854183837f035e1b443ee822501ae071c39f85b9072e04d203ac065019e0dbc00181b123fa1d740d54065809a5b3cb1c8130804704140118bff0e9e06c43a58bfb0e9a2fe4091806502fe1744043402380ea06c4001836d004501d6082875b0eb22fe4b1c8bfa8047008c03a8bf917620da4b1c83a1178d01d65d8807509862fc4368810501da4cbc128852917e6083c43f8bee80eb008c08286470e7e2fe43ad80ed03620bac03a4023820a000c01181b10c8e03c204bc36f0caa008a046c36900050206264804e80fb0ebc1ee80b480eb163c112404d809a526a037c31f017e1ad43b084d109a6176410180e480bf0d6cb99923c8097000c2648066808b1aec36c92bd0b8a0c5c15795632dd2538c16e403f86f6000a011c0030e8601bc36986dd03621db409887591816012c5ea4003800608d401186552b920dd4076803f187a052472c8050807f0efc001400d80da0e22001c075001a1b7c96280cf000600fc00686df25123a2c15b8081048900fe0ba8003837223f49448075001a54bc19e86df258a04f401f940b000618bc38f804518462e2c05481c7186a305c5fc92ab28b50116294872518462f4c38a8b8b186a2fe460b82150b0a0f9402f8771174a036c423403f801a1b7c19e813d03721c7ca1f9353284201f4a8a80f2801b01d40dc800d019e01149e295c9027a308c01f943f28a20084132819a807f06e447e928900ea00345de804518464f1409e93b3019e000c01f83431d1600840f185050152338c6798cc32bde1194153876701c100fe06781db184600840ba8505007d01160018052807f283c86c400d808a136409e88fd251206e4001864725c60e249cd800d007e05bc3394045a512000c26c86732cce06e4a10813d0c8e4b8c47e800d801a0234010400d97062e240818b8516fe2e344e085050019000e02286472a5e4b8c03a8003026201d4001804509b2044429486472a5e) (ReplayFast.packedGroup 6 0x15c01384d1003615d41c1816101662ef41be831c800300a4013801d0dd2006c0498577001200540108011000215d41c1802d0d1a1b4c36c86d5011202b43c48231000e429c8da9189237e465c0a0856906ed00b637488c9004602b48da918920aa038c0a3837d017e465c114878905be0e8a014c027003a006c0048015012615d42bb8385070645d401480ad2e3e1b4ca1183850e160df4001828b0f124582014c3850aee024c00a8001204e0e0c8ae81a3003a01640f286e9004200440b080570cca1c0c103914302a244bc0149086804f068c00e805903ca1ba40498577002a00840088001070a0e0c0b081f300ae1994381820702a2009c8ae9027210e450c897802985ca03d4162943a804f199c84f913922ae4614462814105ca069c3d6827f037500762bb800907060e1404980150042006c0b084db07ba07cc00e402386fa000a00ec175141e432c869978b21e1006e00a838502c2048c13e84da802b00540c28080802b00846a0802e8013001400484c900270234027400980420df41a281a300120adc065800901360df41c1800106860e141a2808d034615d42bb8161002a5e0417d8119296219cc2c4801b187a21ec50186f72276416404a8f8680130df400085750aee0e141c194230012004c5028a03003a19cc2f98bbd05c6429c78d818f1fd100762bb8575000200240b083850346005400e87030dfe0cc200ec3dd02c2136a009c5750aee05841c281a300020df4004801508a60cfc046801b07ba19a410195f5294a030c009843b0b9e550a00dc6730b1202b2009c5750aee05841c281a30002002400a8453011a030c00980ed0159004e0d1803b00265bca00ac08d0596005407680050159005600d801d014618ac056400986fa0d1439081a30aea15dc81e93dd28ca4e1c1118031005a0024a918023022a05ea009c0190342023c339400d802e03aa002c021000a00643394005800a01242e88052800b00140138015017d001601385d1001a004c02485bb18a6186c2ea85d325ba080c011803900424ddc0ad82f5000a160c2bf8317096e14a401b838906ae00a4200808b01b2164411b85be805319ec3528c3704c23062013c5d100920134014814f001a1744026804900420d9401c85830afe0e241ee8163004d005600a96392b5a048c0198195068a4a0c1bb40338e0e060a00ac345002900a60a78005800a037200ac0150342068c0bc4015a50600841a68049194a008c00680330026056c01c80150d5a00a401a808b0a32100492f819b1daa093c7524035841a064405781650b0500a6006834d002a056c0248ca5004600e401085bb07120d5c01a808b275615fcaff86450b0600dc1cd84b710fa1fc43f78821005221446038e25180100d630a851908020ecc3528ba680670124029401582be2eaa006c04900290016002803306865524006802110be0d0c390800502b605b401c857f006e314c30d86e725ba545401189f3094a1d2c2918c1880670f74002837701320e2401c81630afe0084013c03709b5004e04f8bd8800b166400282930ce6043404c80390afe09f4013807b0042004c26d4005852609f433993ef24ee4a0c0d081a3284a080c1138057004201dc09584e3000a0d9c0ba40278526037413e8673004e5cf401985dd00b100ce149867301ba09f4013810d0a9e49dc30f85fb250619641248099053a289401c857f09ca00847ff8519014a15947a08f5b1ece052c0cf81f50509009e0a69548802b005c0058071018a013a006c1030016005c07f8099001a00541a180ab002e002c075835f0356314c06b81890b7619ca00ac049001b005c027800b802e002c0b3800e8017002c006836b01fe0d9c07482ad002a13240838357004203a400b80eb045e0332006c00d004e0d34055809b01d2040c00a84c9020e005c07586c9003607e2013c00d002e05a4005400d80160d5c00b80eb002a03dc26481070042003407481770199003600583670206026c00a84c909a2003401383430155009e07f810701ee117c00b80eb05861abc06f80d70d664dfcb0286d510e2081412d400d80160d9c081809b01fe0054264810701ee117c00b80eb0e0e0d0c05586af01be21c406b400b802a002c04d80ff004e4e7c1a180ab00661bfc381870707ba0084080803509a603dc0898069040221c4101800d2ccd00d60058343015600cc2e88017001d00ce019805b0ce500ce01981030016026c07f801701d6005407b86af004e041c22f80df01ae00d4067803d070221c201ec2c3007900ce01a800b002a0d0c055803309a6134412380f700da033c01ec021285a044c80f8663207d00d6005809b01fe005c075835f02061664005832d013603fc00b80eb06be04740558103002a033c00784d309a203dc0368021285a23a2013c0910029002e00a8091008206c401a8103004e0c1c074800b01fe0ab400b80eb06b61b2c0838531115e22643ed82e9038e00f49618082808300d40818027064a02ac00a8707060e03a400580ff002e03ac264810701ee117c35780df01ae0ab41ad86cb2d6607e43ec815d133a0ba201ac027064a02ac1948327060e03a400580ff055a005c075835b0d96005401984c909a2016408380f700da117c35796b30fb2225c1748ddb038e5b1401140338362005c07587550b32033a013c01701d6005404880270362)) (q (ReplayFast.packedGroup 5 0xd5c991400d800a002c000874d01da303c614809b17b21b6435988550041002e00281b1001600343ad801f00e1002e007800b03620054010802b00264ca400b4015801e06c4002875b0039003e007800b1786005400c834517b1005603881b1000a1d6c0078bab054e2ddc6078125281a222c3e780212e4606d400a4019801e06c4002875b00e2018400c400b801e002c00680710036006600c8b90802f00143ac8bd500c22e32006c00b003a004c0d880050eb22f5403080231719002e0d8875b000900260028715187630741f98c0e800b005c006800b0012003a000c0050001008e1df800080231964008401fab5a000200ed6390001006e05d8000803316640004015808e0002009c04d0002006407640118d360332003c067000500066048007010a0002003c011019e000404b8b8b002630f400383690029004e0008759019d004600080cf003620e2000c0010022033a000c0210362033c3558013000230f4028804e8003033c5e986ab003e2e941548113003a2ef40118c1708be006c62086c923e603841ab8339104a11dc25b86ed0b7601bc18f86d9019e1c546b68289186a00042c2807505f9008e01180ce803b007c5d28113019e2f4c00e8c170047132401b8225141e0664085401d819e5d0c00e401f869a4f3c60b82c3019e2f4c5b894d7110a224c00f8bbd013a01bc3648b8b014e22ba00fc0cf0d561d0400ed67518820d5c001401380260d0c04d8bbd174a0a9c08980cf068a2dc430b94d710e6222c18386b310e204ec61a9695182d004e00981b080370db4003401986d2001a00ac01f17a5004628b8020800f001c36980032dc1001e00a80172512001c00d8bd10b0a00449e286d30e86194c29492e30eb637746e0813300322ef49d486cf05aa373200dc6d3046a4b8c001872f003600340d8801f1715006e00a872f0eb6003200cd55d063e1a4c09d4015800606c2008d3c50932000c0d881210022157a003c09b278a001c24c86d30e86181414180730ad9001e001928901223a2c36987430ca618142fc82350686026c003834503c600641a0869f0029006600181b125c64d4c08d81210152040c3ad8b8a802b12c4912968480230e0c359813a801f1cbc0d880710e9e002a004c005009d00063498389075e04ec00040078092003c00480110dd2001a008c011009206c405b837b25120e041c2844d0122051400a847323fe2ef4012856f116d0056369928902ae54141d84011852647f405b400986f600240d293c5025d002600781b100b600640a9400780c60082000d42b002a006c0138001004602b2000c015003a024c2bb80210022000438180890346) (q (ReplayFast.packedGroup 2 0x1400580010e9a00345e1800f17560a9c076860f181e13f401093bd0226222c43986850011004e0b9800a801f002c00080ed004200143a693cf183a00345e18c0f001e0d0c5ec400f8d561b4415689e306750036005800101da00143a6860f0136303c5ec86ab185213f40068bab069a01bcb198b91008a) (ReplayFast.packedGroup 1 0x5800900060004003800506fa09ca000c0010016002401f82eb00a50006000800a8013002c00080110026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32787 : (runProg 6 (evenMask 217) (s32787,get4 s32787 0) p32787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h94 h96 h104 h106 h109 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s32787 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,Z7070,(R u1 Z4 1)⟩,⟨(R u68 Z1006 68),(R Z4481 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1950,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1950,Z1950⟩,⟨(R u117 Z2743 117),(R Z5671 u106 106),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3866,Z7223,(R u68 Z171 68)⟩,⟨Z1195,(R (R (R Z4737 u15 15) u78 78) u79 79),Z1195,Z1195⟩,⟨Z2196,Z5114,Z2196,Z2196⟩,⟨(R u57 Z2921 57),(R Z5831 u109 109),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4085 u15 15) u79 79),Z7430,(R u65 Z421 65)⟩,⟨Z1391,(R Z4838 u78 78),Z1391,Z1391⟩,⟨Z2356,Z5308,Z2356,Z2356⟩,⟨Z3088,Z6741,Z3088,Z3088⟩⟩,⟨⟨Z656,Z4226,Z7714,Z656⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z5444 u106 106),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3390,Z6874,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3710,Z7111,(R u65 Z22 65)⟩,⟨(R u117 Z1065 117),Z4549,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1988,(R (R (R Z5031 u15 15) u79 79) u109 109),Z1988,Z1988⟩,⟨(R u117 Z2783 117),(R Z5717 u109 109),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z225,Z3891,(R Z7280 u104 104),Z225⟩,⟨(R u96 Z1228 96),(R Z4756 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2226,Z5164,Z2226,Z2226⟩,⟨(R u121 (R Z2945 u113 113) 121),Z6009,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4113 u15 15) u79 79),(R Z7475 u104 104),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1431 96),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5332 u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6766,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4273 u106 106),(R Z7804 u104 104),(R u96 Z803 96)⟩,⟨(R u114 Z1750 114),(R (R Z4945 u15 15) u79 79),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2623,Z5489,Z2623,Z2623⟩,⟨Z3489,Z6919,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3738,Z7145,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u94 Z1116 94),Z4606,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2028 u104 104),(R (R Z5053 u15 15) u79 79),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u53 Z2821 53),(R Z5760 u106 106),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z317,(R Z4021 u78 78),Z7327,Z317⟩,⟨Z1282,(R Z4780 u78 78),Z1282,Z1282⟩,⟨Z2254,Z5201,Z2254,Z2254⟩,⟨(R u57 Z3001 57),Z6273,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4141,(R Z7572 u104 104),(R u4 Z554 4)⟩,⟨Z1499,(R (R Z4882 u78 78) u109 109),Z1499,Z1499⟩,⟨Z2433,(R (R Z5374 u106 106) u109 109),Z2433,Z2433⟩,⟨(R Z3258 u128 128),Z6789,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u114 Z903 114),(R Z4338 u109 109),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u4 Z1825 4),(R (R Z4964 u15 15) u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2692 u50 50),Z5538,(R Z2692 u50 50),(R Z2692 u50 50)⟩,⟨Z3545,Z6980,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3809,Z7179,(R u4 Z146 4)⟩,⟨Z1162,Z4698,Z1162,Z1162⟩,⟨(R u57 Z2089 57),(R Z5080 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2876 64),(R Z5787 u106 106),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4057 u15 15) u79 79),Z7379,(R u4 Z352 4)⟩,⟨Z1346,(R (R Z4803 u78 78) u106 106),Z1346,Z1346⟩,⟨Z2299,Z5263,Z2299,Z2299⟩,⟨(R u121 Z3039 121),(R Z6668 u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4184,Z7656,(R u68 Z590 68)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z4907 u15 15) u79 79),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u64 Z2466 64),Z5401,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3317,Z6830,Z3317,Z3317⟩⟩,⟨⟨Z968,(R Z4381 u106 106),Z968,Z968⟩,⟨(R u53 Z1874 53),(R (R (R Z4994 u15 15) u79 79) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),(R Z5565 u109 109),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3582,Z7040,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3671,(R Z7076 u104 104),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),Z4498,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1968,Z1968⟩,⟨(R u117 Z2751 117),(R Z5682 u109 109),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3875,Z7235,(R u1 Z176 1)⟩,⟨(R u96 Z1210 96),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2210,Z5139,Z2210,Z2210⟩,⟨(R u57 Z2928 57),(R Z5836 u109 109),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4094 u15 15) u79 79),(R Z7438 u104 104),(R u65 Z428 65)⟩,⟨Z1396,(R Z4844 u78 78),Z1396,Z1396⟩,⟨Z2360,Z5316,Z2360,Z2360⟩,⟨(R Z3099 u128 128),Z6745,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z663,Z4238,Z7727,Z663⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z4932 u15 15) u79 79),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5464 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3424,Z6886,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,Z7115,(R u65 Z26 65)⟩,⟨Z1076,(R (R Z4559 u106 106) u109 109),Z1076,Z1076⟩,⟨Z2001,(R (R (R Z5035 u15 15) u79 79) u109 109),Z2001,Z2001⟩,⟨(R u117 Z2787 117),(R Z5728 u109 109),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z250,(R (R (R Z3975 u15 15) u78 78) u79 79),Z7290,Z250⟩,⟨(R u57 Z1242 57),(R (R Z4760 u78 78) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2234,(R Z5171 u109 109),Z2234,Z2234⟩,⟨(R u57 Z2950 57),Z6109,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z517,(R (R Z4118 u15 15) u79 79),Z7480,Z517⟩,⟨(R u96 Z1439 96),(R (R Z4866 u78 78) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2401,Z5352,Z2401,Z2401⟩,⟨(R u94 Z3203 94),Z6772,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u65 Z840 65),Z4301,(R Z7821 u104 104),(R u65 Z840 65)⟩,⟨Z1787,(R (R Z4950 u15 15) u79 79),Z1787,Z1787⟩,⟨Z2646,Z5501,Z2646,Z2646⟩,⟨Z3498,Z6928,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,(R Z7158 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1129,(R Z4621 u109 109),Z1129,Z1129⟩,⟨Z2036,Z5057,Z2036,Z2036⟩,⟨(R u117 Z2835 117),(R (R Z5766 u106 106) u109 109),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z330,(R Z4035 u78 78),Z7338,Z330⟩,⟨(R Z1310 u30 30),(R Z4785 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2274,(R Z5214 u109 109),Z2274,Z2274⟩,⟨(R u57 Z3011 57),Z6336,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4157 u109 109),(R Z7582 u104 104),(R u4 Z561 4)⟩,⟨(R u94 Z1531 94),(R Z4888 u78 78),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z5381 u106 106),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3263,Z6802,Z3263,Z3263⟩⟩,⟨⟨Z922,Z4351,Z922,Z922⟩,⟨(R u4 Z1833 4),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2698,(R (R Z5543 u106 106) u109 109),Z2698,Z2698⟩,⟨Z3550,Z7009,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3830,Z7185,(R u4 Z158 4)⟩,⟨Z1169,Z4714,Z1169,Z1169⟩,⟨(R u121 Z2125 121),Z5087,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2882,(R Z5795 u109 109),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4062 u15 15) u79 79),(R Z7386 u104 104),(R u68 Z366 68)⟩,⟨Z1363,(R Z4808 u78 78),Z1363,Z1363⟩,⟨Z2318,(R (R Z5269 u106 106) u109 109),Z2318,Z2318⟩,⟨Z3052,Z6718,Z3052,Z3052⟩⟩,⟨⟨Z607,Z4188,(R Z7667 u104 104),Z607⟩,⟨(R u96 Z1583 96),(R (R Z4912 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u64 Z2471 64),Z5414,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3341,Z6836,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z976 4),(R Z4390 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),(R (R Z4999 u15 15) u79 79),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2725 53),Z5582,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3587,Z7050,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3682,Z7080,(R u1 Z13 1)⟩,⟨(R u53 Z1027 53),Z4505,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1973 u104 104),(R (R (R Z5021 u15 15) u79 79) u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2756 53),(R Z5686 u109 109),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3879,Z7245,(R u65 Z206 65)⟩,⟨(R u96 Z1216 96),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2216,(R Z5150 u106 106),Z2216,Z2216⟩,⟨(R u121 Z2933 121),Z5847,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z440,(R (R Z4104 u15 15) u79 79),Z7456,Z440⟩,⟨Z1418,(R (R Z4849 u78 78) u106 106),Z1418,Z1418⟩,⟨Z2364,Z5320,Z2364,Z2364⟩,⟨(R Z3103 u128 128),Z6752,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z675 u30 30),Z4245,(R Z7783 u104 104),(R Z675 u30 30)⟩,⟨(R u65 Z1689 65),(R (R Z4936 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2602 114),(R Z5472 u106 106),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3451,Z6894,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,Z7123,(R u65 Z30 65)⟩,⟨Z1099,(R Z4574 u106 106),Z1099,Z1099⟩,⟨Z2018,(R (R Z5040 u15 15) u79 79),Z2018,Z2018⟩,⟨(R u53 Z2807 53),Z5734,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z3987 u78 78),Z7298,(R Z275 u78 78)⟩,⟨(R u121 Z1268 121),(R Z4766 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,Z5186,Z2239,Z2239⟩,⟨(R u121 Z2973 121),Z6125,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4124,Z7510,(R Z540 u79 79)⟩,⟨(R Z1470 u30 30),(R Z4872 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2407,Z5359,Z2407,Z2407⟩,⟨(R u64 Z3217 64),Z6776,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4313,(R Z7833 u104 104),(R u65 Z851 65)⟩,⟨Z1808,(R (R Z4955 u15 15) u79 79),Z1808,Z1808⟩,⟨Z2659,Z5508,Z2659,Z2659⟩,⟨Z3527,(R Z6940 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3789,Z7163,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1146,(R Z4638 u109 109),Z1146,Z1146⟩,⟨Z2051,(R Z5065 u109 109),Z2051,Z2051⟩,⟨(R u117 Z2845 117),(R Z5772 u106 106),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4047 u78 78),Z7344,(R u4 Z335 4)⟩,⟨(R u94 Z1315 94),(R Z4790 u78 78),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2285,(R Z5225 u106 106),Z2285,Z2285⟩,⟨(R u57 Z3015 57),(R Z6471 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4172,Z7601,(R u68 Z574 68)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z4899 u78 78),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2456,Z5389,Z2456,Z2456⟩,⟨(R u64 Z3269 64),Z6813,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z948,Z4361,Z948,Z948⟩,⟨(R u4 Z1838 4),(R (R Z4974 u15 15) u79 79),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u114 Z2703 114),(R Z5551 u109 109),(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3568,(R Z7016 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3839,Z7193,(R u68 Z163 68)⟩,⟨Z1177,Z4722,Z1177,Z1177⟩,⟨Z2154,(R Z5094 u109 109),Z2154,Z2154⟩,⟨(R (R Z2909 u104 104) u128 128),Z5807,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4068 u15 15) u79 79),Z7393,(R Z384 u104 104)⟩,⟨Z1372,(R Z4814 u78 78),Z1372,Z1372⟩,⟨Z2348,Z5278,Z2348,Z2348⟩,⟨(R u64 Z3063 64),Z6726,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4197,(R Z7675 u104 104),(R (R Z646 u78 78) u79 79)⟩,⟨Z1592,(R (R Z4917 u15 15) u79 79),Z1592,Z1592⟩,⟨Z2481,Z5420,Z2481,Z2481⟩,⟨Z3357,Z6853,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z984 4),Z4406,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,(R (R Z5003 u15 15) u79 79),Z1924,Z1924⟩,⟨(R u53 Z2731 53),(R Z5655 u109 109),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3594,Z7057,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,Z7098,(R u1 Z17 1)⟩,⟨(R u117 Z1053 117),(R Z4513 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,(R (R Z5026 u15 15) u79 79),Z1977,Z1977⟩,⟨(R u53 Z2763 53),Z5705,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3883,(R Z7266 u104 104),(R u65 Z213 65)⟩,⟨(R u96 Z1222 96),(R Z4751 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2222,(R Z5157 u109 109),Z2222,Z2222⟩,⟨(R u121 Z2938 121),Z5864,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4108 u15 15) u79 79),Z7464,(R Z487 u78 78)⟩,⟨Z1424,(R Z4854 u78 78),Z1424,Z1424⟩,⟨Z2368,Z5326,Z2368,Z2368⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6760,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z758,Z4250,Z7792,Z758⟩,⟨(R Z1706 u113 113),(R (R Z4941 u15 15) u79 79),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z5481 u109 109),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,⟨Z3469,Z6910,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,Z7140,(R u65 Z34 65)⟩,⟨Z1105,(R Z4582 u106 106),Z1105,Z1105⟩,⟨(R Z2024 u104 104),(R (R Z5049 u15 15) u79 79),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u53 Z2817 53),(R Z5754 u106 106),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4001 u78 78),Z7304,(R Z280 u78 78)⟩,⟨(R u121 Z1276 121),(R Z4773 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z5194,Z2243,Z2243⟩,⟨(R u121 Z2979 121),Z6224,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4132,(R Z7553 u104 104),(R Z545 u79 79)⟩,⟨(R u94 Z1475 94),(R (R Z4878 u78 78) u109 109),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2415,(R Z5365 u109 109),Z2415,Z2415⟩,⟨Z3237,Z6784,Z3237,Z3237⟩⟩,⟨⟨Z875,Z4326,(R Z7840 u104 104),Z875⟩,⟨Z1816,(R (R Z4959 u15 15) u79 79),Z1816,Z1816⟩,⟨(R Z2665 u113 113),Z5528,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3533,Z6968,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3803,Z7170,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1156,Z4658,Z1156,Z1156⟩,⟨Z2055,Z5073,Z2055,Z2055⟩,⟨Z2859,(R Z5783 u106 106),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4052 u15 15) u79 79),Z7366,(R u4 Z345 4)⟩,⟨(R u94 Z1326 94),(R Z4795 u78 78),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2291 u106 106),Z5232,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3029 121),Z6497,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4178,Z7627,(R u68 Z583 68)⟩,⟨Z1564,(R Z4903 u78 78),Z1564,Z1564⟩,⟨Z2461,(R Z5395 u109 109),Z2461,Z2461⟩,⟨(R u64 Z3276 64),Z6824,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z961,Z4373,Z961,Z961⟩,⟨(R u68 Z1859 68),(R (R Z4978 u15 15) u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u114 Z2707 114),Z5558,(R u114 Z2707 114),(R u114 Z2707 114)⟩,⟨Z3574,Z7027,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3859,Z7199,(R u68 Z167 68)⟩,⟨Z1181,(R (R (R Z4733 u15 15) u78 78) u79 79),Z1181,Z1181⟩,⟨Z2160,Z5101,Z2160,Z2160⟩,⟨(R u57 Z2916 57),(R Z5818 u109 109),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4080 u15 15) u79 79),Z7414,(R u1 Z398 1)⟩,⟨Z1386,(R (R Z4818 u78 78) u109 109),Z1386,Z1386⟩,⟨Z2352,Z5297,Z2352,Z2352⟩,⟨(R u64 Z3071 64),Z6735,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4214 u106 106),Z7685,(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z4921 u15 15) u79 79),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5427,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3382,Z6865,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z990 4),Z4417,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1943,(R (R Z5008 u15 15) u79 79),Z1943,Z1943⟩,⟨(R u117 Z2737 117),(R Z5665 u106 106),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3611,Z7064,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7071,(R u1 Z5 1)⟩,⟨(R u68 Z1008 68),Z4485,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1957,(R (R (R (R Z5013 u15 15) u79 79) u106 106) u109 109),Z1957,Z1957⟩,⟨(R u117 Z2744 117),(R Z5672 u109 109),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3868,Z7224,(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z4739 u15 15) u78 78) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,Z5129,Z2198,Z2198⟩,⟨(R u57 Z2922 57),(R Z5833 u109 109),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4088 u15 15) u79 79),Z7431,(R u65 Z422 65)⟩,⟨Z1392,(R (R Z4839 u78 78) u106 106),Z1392,Z1392⟩,⟨Z2357,Z5311,Z2357,Z2357⟩,⟨Z3092,(R Z6742 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z657,Z4234,(R Z7718 u104 104),Z657⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z4928 u15 15) u79 79),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z5446 u109 109),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3413,Z6878,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3712,(R Z7112 u104 104),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),Z4550,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1990,(R (R (R Z5032 u15 15) u79 79) u109 109),Z1990,Z1990⟩,⟨(R u117 (R u114 Z2784 114) 117),Z5718,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z228,(R (R Z3898 u15 15) u79 79),(R Z7281 u104 104),Z228⟩,⟨Z1231,(R Z4757 u78 78),Z1231,Z1231⟩,⟨Z2228,(R Z5167 u109 109),Z2228,Z2228⟩,⟨Z2946,Z6016,Z2946,Z2946⟩⟩,⟨⟨Z493,(R (R Z4114 u15 15) u79 79),(R Z7476 u104 104),Z493⟩,⟨(R u96 Z1432 96),(R (R Z4861 u78 78) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5333,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3158,Z6767,Z3158,Z3158⟩⟩,⟨⟨(R u96 Z804 96),(R Z4281 u109 109),(R Z7805 u104 104),(R u96 Z804 96)⟩,⟨(R Z1760 u106 106),(R (R Z4947 u15 15) u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2634,Z5490,Z2634,Z2634⟩,⟨Z3491,Z6920,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,Z7148,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u94 Z1119 94),Z4607,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2029,(R (R Z5054 u15 15) u79 79),Z2029,Z2029⟩,⟨(R u53 Z2822 53),(R (R Z5761 u106 106) u109 109),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z323,(R Z4030 u78 78),Z7328,Z323⟩,⟨Z1288,(R Z4782 u78 78),Z1288,Z1288⟩,⟨Z2258,Z5204,Z2258,Z2258⟩,⟨(R u57 Z3002 57),Z6280,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4143,Z7574,(R u4 Z555 4)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z4884 u78 78),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2435,(R Z5375 u106 106),Z2435,Z2435⟩,⟨(R Z3259 u128 128),Z6790,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u114 Z908 114),Z4341,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u4 Z1827 4),(R (R Z4965 u15 15) u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2693 114),Z5539,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3546,Z6988,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3823,(R Z7182 u104 104),(R u4 Z147 4)⟩,⟨Z1163,Z4704,Z1163,Z1163⟩,⟨(R u57 Z2093 57),Z5081,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u64 Z2877 64),(R Z5788 u106 106),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4058 u15 15) u79 79),Z7381,(R u4 Z353 4)⟩,⟨Z1347,(R Z4804 u78 78),Z1347,Z1347⟩,⟨Z2302,Z5264,Z2302,Z2302⟩,⟨(R u121 Z3040 121),Z6713,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4185,Z7657,(R u68 Z592 68)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z4909 u15 15) u79 79),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u64 Z2468 64),Z5402,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3323,(R Z6833 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z969,(R Z4382 u106 106),Z969,Z969⟩,⟨(R u53 Z1879 53),(R (R Z4995 u15 15) u79 79),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2722 53),Z5568,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3583,Z7042,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3674,Z7077,(R u1 Z10 1)⟩,⟨(R u68 Z1015 68),Z4499,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1970,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1970,Z1970⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z5683 u109 109),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3876,Z7236,(R u1 Z180 1)⟩,⟨Z1212,(R (R (R (R Z4743 u15 15) u78 78) u79 79) u109 109),Z1212,Z1212⟩,⟨Z2212,Z5147,Z2212,Z2212⟩,⟨(R u57 Z2929 57),(R Z5837 u109 109),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4096 u15 15) u79 79),Z7439,(R u65 Z430 65)⟩,⟨Z1397,(R Z4846 u78 78),Z1397,Z1397⟩,⟨Z2361,(R Z5317 u106 106),Z2361,Z2361⟩,⟨(R Z3100 u128 128),Z6746,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z665,Z4239,Z7728,Z665⟩,⟨(R u1 Z1663 1),(R (R Z4933 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 Z2598 114),(R (R Z5465 u106 106) u109 109),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3425,Z6888,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,Z7116,(R u65 Z27 65)⟩,⟨Z1088,(R Z4561 u106 106),Z1088,Z1088⟩,⟨Z2003,(R (R Z5037 u15 15) u79 79),Z2003,Z2003⟩,⟨(R u117 Z2788 117),(R Z5729 u109 109),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z251,(R (R (R Z3976 u15 15) u78 78) u79 79),Z7294,Z251⟩,⟨(R u57 Z1244 57),(R Z4761 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2236,Z5174,Z2236,Z2236⟩,⟨(R u57 Z2952 57),Z6119,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4119 u15 15) u79 79),Z7483,(R Z518 u15 15)⟩,⟨Z1444,(R (R Z4867 u78 78) u106 106),Z1444,Z1444⟩,⟨Z2402,(R Z5353 u106 106),Z2402,Z2402⟩,⟨(R u94 Z3204 94),(R Z6773 u104 104),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u65 Z843 65),Z4302,Z7823,(R u65 Z843 65)⟩,⟨Z1790,(R (R Z4951 u15 15) u79 79),Z1790,Z1790⟩,⟨Z2647,Z5504,Z2647,Z2647⟩,⟨Z3501,Z6930,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,(R Z7159 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1134,(R Z4633 u109 109),Z1134,Z1134⟩,⟨Z2038,Z5058,Z2038,Z2038⟩,⟨(R u117 Z2836 117),(R (R Z5767 u106 106) u109 109),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4041 u78 78),Z7339,(R Z332 u79 79)⟩,⟨(R Z1311 u30 30),(R Z4787 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2275,Z5217,Z2275,Z2275⟩,⟨(R u57 Z3012 57),Z6403,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4158 u109 109),Z7584,(R u4 Z563 4)⟩,⟨(R u94 Z1535 94),(R Z4894 u78 78),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z5382 u109 109),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R u64 Z3265 64),Z6806,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z928,Z4353,Z928,Z928⟩,⟨(R u4 Z1834 4),(R (R Z4970 u15 15) u79 79),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2699,(R Z5544 u106 106),Z2699,Z2699⟩,⟨Z3563,(R Z7010 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3833,Z7189,(R u68 Z160 68)⟩,⟨Z1172,Z4717,Z1172,Z1172⟩,⟨(R (R Z2131 u106 106) u109 109),Z5088,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R (R Z2906 u104 104) u128 128),Z5797,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4064 u15 15) u79 79),Z7388,(R u68 Z371 68)⟩,⟨Z1364,(R Z4809 u78 78),Z1364,Z1364⟩,⟨Z2319,(R Z5270 u106 106),Z2319,Z2319⟩,⟨(R u64 Z3058 64),Z6719,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z609,Z4189,Z7669,Z609⟩,⟨(R u96 Z1584 96),(R (R (R Z4913 u15 15) u79 79) u109 109),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2472,Z5416,Z2472,Z2472⟩,⟨Z3351,(R Z6850 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z978 4),Z4393,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),(R (R Z5000 u15 15) u79 79),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),Z5583,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3589,Z7053,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3683,Z7088,(R u1 Z14 1)⟩,⟨(R u53 Z1032 53),Z4506,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1974 u104 104),(R (R Z5022 u15 15) u79 79),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2757 53),Z5689,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3880,(R Z7259 u104 104),(R u65 Z207 65)⟩,⟨(R u96 Z1217 96),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2219,(R Z5152 u106 106),Z2219,Z2219⟩,⟨(R u121 Z2934 121),Z5848,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z459,(R (R Z4105 u15 15) u79 79),Z7457,Z459⟩,⟨(R Z1419 u32 32),(R Z4850 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2365,Z5322,Z2365,Z2365⟩,⟨(R Z3104 u128 128),Z6755,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z676 u30 30),Z4246,(R Z7784 u104 104),(R Z676 u30 30)⟩,⟨(R u65 Z1694 65),(R (R Z4937 u15 15) u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2605 114),Z5476,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3454,(R Z6895 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,Z7124,(R u65 Z31 65)⟩,⟨(R Z1100 u30 30),(R Z4577 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2021,(R (R Z5041 u15 15) u79 79),Z2021,Z2021⟩,⟨(R u53 Z2808 53),Z5737,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3993 u78 78),(R Z7301 u104 104),(R Z276 u78 78)⟩,⟨(R u121 Z1270 121),(R Z4767 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,Z5189,Z2240,Z2240⟩,⟨(R u121 (R u114 Z2974 114) 121),Z6133,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4125,Z7517,(R Z541 u79 79)⟩,⟨(R Z1471 u30 30),(R Z4873 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2409,Z5362,Z2409,Z2409⟩,⟨(R u64 Z3218 64),Z6780,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4314,(R Z7834 u104 104),(R u65 Z854 65)⟩,⟨Z1813,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1813,Z1813⟩,⟨(R Z2660 u113 113),(R Z5522 u106 106),(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3528,Z6942,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3791,Z7165,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1151,(R Z4641 u109 109),Z1151,Z1151⟩,⟨Z2052,Z5066,Z2052,Z2052⟩,⟨(R u117 Z2846 117),(R Z5773 u106 106),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4049 u15 15) u79 79),Z7349,(R u4 Z339 4)⟩,⟨(R u94 Z1319 94),(R (R Z4791 u78 78) u109 109),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2287,Z5226,Z2287,Z2287⟩,⟨(R u121 Z3026 121),(R Z6472 u104 104),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4173,Z7602,(R u68 Z577 68)⟩,⟨(R u94 Z1544 94),(R Z4900 u78 78),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u64 Z2457 64),(R Z5390 u109 109),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨(R u64 Z3270 64),Z6814,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z950,Z4362,Z950,Z950⟩,⟨(R u68 Z1848 68),(R (R Z4975 u15 15) u79 79),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u114 Z2704 114),Z5552,(R u114 Z2704 114),(R u114 Z2704 114)⟩,⟨Z3569,Z7018,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3840,(R Z7196 u104 104),(R u68 Z164 68)⟩,⟨Z1178,Z4726,Z1178,Z1178⟩,⟨Z2157,Z5095,Z2157,Z2157⟩,⟨(R (R Z2910 u104 104) u128 128),Z5809,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4076 u15 15) u79 79),Z7407,Z387⟩,⟨Z1377,(R Z4815 u78 78),Z1377,Z1377⟩,⟨Z2349,Z5281,Z2349,Z2349⟩,⟨(R u64 Z3064 64),Z6727,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4198,(R Z7676 u104 104),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1594,(R (R Z4918 u15 15) u79 79),Z1594,Z1594⟩,⟨Z2484,(R Z5421 u106 106),Z2484,Z2484⟩,⟨Z3359,Z6854,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z986 4),Z4407,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1935,(R (R (R Z5004 u15 15) u79 79) u109 109),Z1935,Z1935⟩,⟨(R u53 Z2732 53),Z5661,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3595,Z7059,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,Z7100,(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),Z4538,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1982,(R (R Z5027 u15 15) u79 79),Z1982,Z1982⟩,⟨(R u117 (R u114 Z2780 114) 117),(R (R Z5709 u106 106) u109 109),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3884,Z7269,(R u65 Z214 65)⟩,⟨(R u96 Z1223 96),(R Z4752 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2223,Z5158,Z2223,Z2223⟩,⟨(R u121 Z2940 121),Z5870,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4109 u15 15) u79 79),(R Z7468 u104 104),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1425 96),(R Z4855 u78 78),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2388,Z5328,Z2388,Z2388⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6761,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4257,(R Z7797 u104 104),(R (R Z779 u15 15) u32 32)⟩,⟨Z1712,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1712,Z1712⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z5483 u109 109),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,⟨Z3470,Z6913,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,Z7141,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u94 Z1110 94),(R Z4585 u106 106),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2025 u104 104),(R (R Z5050 u15 15) u79 79),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u53 Z2818 53),(R Z5756 u106 106),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z281,(R (R Z4009 u78 78) u106 106),Z7305,Z281⟩,⟨(R u121 Z1277 121),(R (R Z4774 u78 78) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,Z5196,Z2245,Z2245⟩,⟨(R u121 (R u114 Z2981 114) 121),Z6248,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨Z546,Z4133,Z7564,Z546⟩,⟨(R u94 Z1476 94),(R (R Z4879 u78 78) u109 109),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2418,Z5366,Z2418,Z2418⟩,⟨Z3254,Z6786,Z3254,Z3254⟩⟩,⟨⟨Z885,(R Z4329 u106 106),Z7843,Z885⟩,⟨Z1817,(R (R Z4961 u15 15) u79 79),Z1817,Z1817⟩,⟨Z2666,Z5531,Z2666,Z2666⟩,⟨Z3538,(R Z6976 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3805,Z7173,(R u4 Z143 4)⟩,⟨Z1157,Z4665,Z1157,Z1157⟩,⟨Z2056,Z5074,Z2056,Z2056⟩,⟨Z2869,(R Z5784 u106 106),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4053 u15 15) u79 79),Z7368,(R u4 Z346 4)⟩,⟨(R u94 Z1331 94),(R Z4798 u78 78),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2292 u106 106),(R Z5248 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3036 121),(R Z6577 u104 104),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4180,(R Z7637 u104 104),(R u68 Z586 68)⟩,⟨Z1566,(R (R Z4904 u15 15) u79 79),Z1566,Z1566⟩,⟨(R u64 Z2462 64),(R Z5396 u109 109),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨(R u64 Z3278 64),Z6825,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z964,Z4374,Z964,Z964⟩,⟨(R u68 Z1860 68),(R (R Z4991 u15 15) u79 79),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2709,(R Z5559 u109 109),Z2709,Z2709⟩,⟨Z3575,Z7031,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3860,Z7212,(R u68 Z168 68)⟩,⟨Z1182,(R (R (R Z4734 u15 15) u78 78) u79 79),Z1182,Z1182⟩,⟨Z2161,Z5104,Z2161,Z2161⟩,⟨(R u57 Z2917 57),(R Z5819 u109 109),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4081 u15 15) u79 79) u106 106),Z7419,(R u1 Z402 1)⟩,⟨Z1388,(R Z4819 u78 78),Z1388,Z1388⟩,⟨Z2353,Z5303,Z2353,Z2353⟩,⟨Z3072,Z6736,Z3072,Z3072⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4216 u106 106),(R Z7699 u104 104),(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z4922 u15 15) u79 79),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R Z2502 u104 104),Z5428,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3384,(R Z6870 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z999 68),Z4418,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1946,(R (R Z5009 u15 15) u79 79),Z1946,Z1946⟩,⟨(R u117 Z2739 117),(R Z5667 u106 106),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3613,Z7065,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,Z7073,(R u1 Z7 1)⟩,⟨(R u68 Z1010 68),Z4486,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1959,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1959,Z1959⟩,⟨(R u117 Z2745 117),Z5675,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3873,(R Z7232 u104 104),(R u68 Z173 68)⟩,⟨(R Z1207 u32 32),(R (R (R Z4740 u15 15) u78 78) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2204,Z5137,Z2204,Z2204⟩,⟨(R u57 Z2926 57),(R Z5834 u109 109),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4089 u15 15) u79 79) u109 109),Z7432,(R u65 Z424 65)⟩,⟨Z1393,(R (R Z4841 u78 78) u109 109),Z1393,Z1393⟩,⟨Z2358,Z5313,Z2358,Z2358⟩,⟨Z3094,Z6743,Z3094,Z3094⟩⟩,⟨⟨Z659,Z4235,(R Z7719 u104 104),Z659⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R (R Z4929 u15 15) u79 79) u109 109),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5454 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,Z6879,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3713,Z7113,(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R Z4553 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,(R (R (R Z5033 u15 15) u79 79) u109 109),Z1995,Z1995⟩,⟨(R u117 (R u114 Z2785 114) 117),Z5724,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z248,Z3970,Z7284,Z248⟩,⟨Z1235,(R (R Z4758 u78 78) u106 106),Z1235,Z1235⟩,⟨Z2232,(R Z5168 u109 109),Z2232,Z2232⟩,⟨(R u57 Z2947 57),Z6085,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4116 u15 15) u79 79),(R Z7477 u104 104),(R Z514 u15 15)⟩,⟨(R u96 Z1433 96),(R (R Z4863 u78 78) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5336,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R u64 Z3172 64),Z6768,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4285,(R Z7806 u104 104),(R (R Z806 u78 78) u79 79)⟩,⟨Z1765,(R (R Z4948 u15 15) u79 79),Z1765,Z1765⟩,⟨Z2635,Z5492,Z2635,Z2635⟩,⟨Z3493,Z6923,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3741,(R Z7152 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u94 Z1122 94),Z4610,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2032,(R (R Z5055 u15 15) u79 79),Z2032,Z2032⟩,⟨(R u117 Z2833 117),(R (R Z5763 u106 106) u109 109),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4032 u78 78),Z7334,(R Z328 u79 79)⟩,⟨Z1302,(R Z4783 u78 78),Z1302,Z1302⟩,⟨Z2267,Z5207,Z2267,Z2267⟩,⟨(R u57 Z3003 57),Z6281,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4149 u106 106),Z7575,(R u4 Z557 4)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z4885 u78 78),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2444,(R Z5378 u106 106),Z2444,Z2444⟩,⟨(R Z3260 u128 128),Z6791,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z911,Z4342,Z911,Z911⟩,⟨(R u4 Z1828 4),(R (R Z4967 u15 15) u79 79),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 Z2694 114),Z5541,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3547,Z7005,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3828,Z7183,(R u4 Z154 4)⟩,⟨Z1165,Z4706,Z1165,Z1165⟩,⟨(R u57 Z2095 57),Z5083,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,(R Z5789 u109 109),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4060 u15 15) u79 79),(R Z7384 u104 104),(R u68 Z361 68)⟩,⟨Z1349,(R (R Z4805 u78 78) u109 109),Z1349,Z1349⟩,⟨Z2310,Z5266,Z2310,Z2310⟩,⟨(R u121 Z3041 121),Z6715,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z599,Z4186,(R Z7661 u104 104),Z599⟩,⟨(R u96 Z1580 96),(R (R Z4910 u15 15) u79 79),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2469,Z5408,Z2469,Z2469⟩,⟨Z3331,Z6834,Z3331,Z3331⟩⟩,⟨⟨Z970,Z4386,Z970,Z970⟩,⟨(R u53 Z1885 53),(R (R Z4997 u15 15) u79 79),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2723 53),Z5570,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3585,Z7044,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3675,Z7078,(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),Z4501,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1971 u104 104),(R (R (R Z5019 u15 15) u79 79) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2753,(R Z5684 u109 109),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z186 1),Z3877,(R Z7242 u104 104),(R u1 Z186 1)⟩,⟨(R u96 Z1213 96),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2213,(R Z5148 u106 106),Z2213,Z2213⟩,⟨(R u121 Z2930 121),Z5843,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4101 u15 15) u79 79),Z7440,(R u65 Z431 65)⟩,⟨Z1398,(R Z4847 u78 78),Z1398,Z1398⟩,⟨Z2362,Z5318,Z2362,Z2362⟩,⟨(R Z3101 u128 128),Z6749,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z667,Z4242,Z7778,Z667⟩,⟨(R u1 Z1672 1),(R (R Z4934 u15 15) u79 79),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2599 114),(R Z5466 u106 106),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3427,Z6889,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,Z7119,(R u65 Z28 65)⟩,⟨(R Z1097 u30 30),(R Z4570 u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2014,(R (R Z5038 u15 15) u79 79),Z2014,Z2014⟩,⟨(R u117 Z2789 117),(R Z5730 u109 109),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z258,(R Z3977 u78 78),Z7295,Z258⟩,⟨(R u57 Z1248 57),(R Z4763 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z5177,Z2237,Z2237⟩,⟨(R u57 Z2953 57),Z6121,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z529,(R (R Z4120 u15 15) u79 79),(R Z7506 u104 104),Z529⟩,⟨Z1447,(R (R Z4868 u78 78) u109 109),Z1447,Z1447⟩,⟨Z2403,Z5354,Z2403,Z2403⟩,⟨(R Z3205 u128 128),Z6774,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4305,Z7827,(R u65 Z845 65)⟩,⟨Z1797,(R (R Z4952 u15 15) u79 79),Z1797,Z1797⟩,⟨Z2649,Z5505,Z2649,Z2649⟩,⟨Z3503,Z6934,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3786,(R Z7160 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,(R Z4634 u109 109),Z1135,Z1135⟩,⟨Z2040,(R Z5063 u106 106),Z2040,Z2040⟩,⟨(R u117 Z2843 117),(R Z5769 u106 106),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4045 u78 78),Z7340,(R Z333 u79 79)⟩,⟨(R Z1313 u30 30),(R Z4788 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2276,Z5219,Z2276,Z2276⟩,⟨(R u57 Z3013 57),Z6457,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4161,Z7586,(R u4 Z564 4)⟩,⟨(R u96 (R u94 Z1537 94) 96),(R Z4896 u78 78),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨(R (R Z2453 u79 79) u109 109),Z5383,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R u64 Z3266 64),Z6809,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z935,Z4354,Z935,Z935⟩,⟨(R u4 Z1836 4),(R (R (R Z4971 u15 15) u79 79) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2700,(R Z5547 u106 106),Z2700,Z2700⟩,⟨Z3564,Z7012,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3835,Z7190,(R u68 Z161 68)⟩,⟨Z1174,Z4718,Z1174,Z1174⟩,⟨Z2140,(R Z5092 u106 106),Z2140,Z2140⟩,⟨(R Z2907 u128 128),Z5798,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4065 u15 15) u79 79),Z7389,(R u68 Z372 68)⟩,⟨Z1367,(R Z4810 u78 78),Z1367,Z1367⟩,⟨Z2320,(R Z5273 u106 106),Z2320,Z2320⟩,⟨(R u64 Z3059 64),Z6722,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z618,Z4193,Z7671,Z618⟩,⟨(R u96 Z1586 96),(R (R Z4914 u15 15) u79 79),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u64 Z2473 64),Z5417,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3353,Z6851,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z980 4),Z4394,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),(R (R Z5001 u15 15) u79 79),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2728 53),Z5584,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3591,Z7055,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3684,Z7095,(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),Z4509,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1975,(R (R Z5024 u15 15) u79 79),Z1975,Z1975⟩,⟨(R u53 Z2761 53),Z5691,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3881,Z7261,(R u65 Z208 65)⟩,⟨Z1218,(R (R (R Z4749 u15 15) u78 78) u79 79),Z1218,Z1218⟩,⟨Z2220,(R Z5153 u106 106),Z2220,Z2220⟩,⟨(R u121 Z2935 121),Z5849,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z461,(R (R Z4106 u15 15) u79 79),Z7461,Z461⟩,⟨(R Z1420 u32 32),(R (R Z4851 u78 78) u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2366,Z5323,Z2366,Z2366⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6758 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z677 u30 30),Z4248,Z7787,(R Z677 u30 30)⟩,⟨(R u65 Z1698 65),(R (R Z4938 u15 15) u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z5477,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,⟨Z3456,Z6896,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,Z7125,(R u65 Z32 65)⟩,⟨(R Z1101 u30 30),(R Z4578 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2022,(R (R Z5047 u15 15) u79 79),Z2022,Z2022⟩,⟨(R u53 Z2809 53),Z5745,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z277,(R Z3994 u78 78),Z7302,Z277⟩,⟨(R u121 Z1271 121),(R Z4768 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z5191,Z2241,Z2241⟩,⟨(R u121 Z2976 121),Z6156,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z543,Z4128,Z7535,Z543⟩,⟨(R Z1472 u30 30),(R Z4874 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2412,(R Z5363 u106 106),Z2412,Z2412⟩,⟨(R u64 Z3220 64),Z6781,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z864,Z4322,(R Z7837 u104 104),Z864⟩,⟨Z1814,(R (R Z4957 u15 15) u79 79),Z1814,Z1814⟩,⟨(R Z2661 u113 113),Z5523,(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3530,(R Z6953 u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3799,Z7167,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1153,(R Z4646 u109 109),Z1153,Z1153⟩,⟨Z2053,Z5068,Z2053,Z2053⟩,⟨(R u117 Z2847 117),(R Z5779 u106 106),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4050 u15 15) u79 79),Z7350,(R u4 Z340 4)⟩,⟨(R u94 Z1320 94),(R Z4792 u78 78),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2289 u106 106),(R Z5227 u109 109),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3027 121),Z6477,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4174,(R Z7612 u104 104),(R u68 Z580 68)⟩,⟨(R u94 (R Z1551 u78 78) 94),(R Z4901 u78 78),(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨Z2458,(R Z5392 u109 109),Z2458,Z2458⟩,⟨(R u64 Z3272 64),Z6820,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z954,Z4364,Z954,Z954⟩,⟨(R u68 Z1853 68),(R (R Z4976 u15 15) u79 79),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u114 Z2705 114),Z5555,(R u114 Z2705 114),(R u114 Z2705 114)⟩,⟨Z3570,(R Z7023 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3841,Z7197,(R u68 Z165 68)⟩,⟨Z1179,Z4729,Z1179,Z1179⟩,⟨Z2158,Z5097,Z2158,Z2158⟩,⟨(R (R Z2911 u104 104) u128 128),Z5812,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4077 u15 15) u79 79),Z7411,(R u1 Z389 1)⟩,⟨Z1379,(R (R Z4816 u78 78) u106 106),Z1379,Z1379⟩,⟨Z2350,(R Z5291 u109 109),Z2350,Z2350⟩,⟨(R u64 Z3069 64),Z6732,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4206,Z7682,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1597,(R (R Z4919 u15 15) u79 79),Z1597,Z1597⟩,⟨Z2487,Z5422,Z2487,Z2487⟩,⟨Z3373,Z6859,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z987 4),Z4410,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,(R (R Z5005 u15 15) u79 79),Z1937,Z1937⟩,⟨(R u53 Z2735 53),(R Z5663 u106 106),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3596,(R Z7062 u104 104),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,Z7103,(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),Z4542,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1984,(R (R Z5028 u15 15) u79 79),Z1984,Z1984⟩,⟨(R u117 Z2781 117),(R Z5712 u106 106),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3885,Z7275,(R u65 Z218 65)⟩,⟨Z1224,(R Z4753 u78 78),Z1224,Z1224⟩,⟨Z2224,Z5160,Z2224,Z2224⟩,⟨(R u121 Z2941 121),Z5871,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4110 u15 15) u79 79),Z7470,(R Z490 u106 106)⟩,⟨(R u96 Z1426 96),(R Z4857 u78 78),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2395 u106 106) u109 109),Z5329,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6764,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4265,Z7799,(R Z780 u15 15)⟩,⟨(R Z1735 u50 50),(R (R Z4943 u15 15) u79 79),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z5484 u109 109),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,⟨Z3471,Z6914,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3735,Z7142,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u94 Z1113 94),(R Z4586 u106 106),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R Z2026 u104 104),(R (R Z5051 u15 15) u79 79),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2819 53),(R Z5757 u106 106),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4017 u78 78) u109 109),Z7316,(R Z302 u15 15)⟩,⟨(R u121 Z1279 121),(R (R Z4776 u78 78) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2246,(R Z5198 u106 106),Z2246,Z2246⟩,⟨Z2999,(R Z6269 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z548 4),Z4134,Z7567,(R u4 Z548 4)⟩,⟨(R u94 Z1479 94),(R (R Z4880 u78 78) u109 109),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2425 u15 15),Z5371,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3256,(R Z6787 u104 104),Z3256,Z3256⟩⟩,⟨⟨(R Z887 u50 50),(R Z4330 u106 106),Z7844,(R Z887 u50 50)⟩,⟨Z1818,(R (R Z4962 u15 15) u79 79),Z1818,Z1818⟩,⟨Z2671,(R Z5532 u106 106),Z2671,Z2671⟩,⟨Z3539,Z6978,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3806,Z7175,(R u4 Z144 4)⟩,⟨Z1158,Z4669,Z1158,Z1158⟩,⟨Z2083,(R Z5078 u106 106),Z2083,Z2083⟩,⟨Z2871,(R Z5785 u106 106),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4054 u15 15) u79 79),Z7373,(R u4 Z347 4)⟩,⟨Z1338,(R Z4799 u78 78),Z1338,Z1338⟩,⟨Z2293,Z5254,Z2293,Z2293⟩,⟨(R u121 Z3037 121),Z6585,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4181,Z7639,(R u68 Z587 68)⟩,⟨Z1568,(R (R Z4905 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2463,Z5398,Z2463,Z2463⟩,⟨(R u64 Z3281 64),Z6826,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z966,Z4377,Z966,Z966⟩,⟨(R u68 Z1864 68),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2710,(R Z5562 u109 109),Z2710,Z2710⟩,⟨Z3577,Z7034,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3861,Z7220,(R u68 Z169 68)⟩,⟨Z1185,(R (R (R Z4735 u15 15) u78 78) u79 79),Z1185,Z1185⟩,⟨Z2162,(R Z5105 u106 106),Z2162,Z2162⟩,⟨(R u57 Z2918 57),(R Z5821 u109 109),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4082 u15 15) u79 79) u106 106),Z7427,(R u65 Z415 65)⟩,⟨Z1389,(R Z4822 u78 78),Z1389,Z1389⟩,⟨Z2354,Z5305,Z2354,Z2354⟩,⟨Z3076,Z6737,Z3076,Z3076⟩⟩,⟨⟨Z653,Z4218,Z7701,Z653⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z4923 u15 15) u79 79),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R Z2503 u128 128),Z5429,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3385,(R Z6871 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4473 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1948,(R (R Z5010 u15 15) u79 79),Z1948,Z1948⟩,⟨(R u117 Z2740 117),(R Z5668 u106 106),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3620,Z7066,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,Z7075,(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),Z4494,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1967,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1967,Z1967⟩,⟨(R u117 Z2750 117),(R Z5680 u109 109),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3874,Z7234,(R u68 Z174 68)⟩,⟨(R Z1208 u32 32),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2207,(R Z5138 u106 106),Z2207,Z2207⟩,⟨(R u57 Z2927 57),(R Z5835 u109 109),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4092 u15 15) u79 79) u109 109),Z7435,(R u65 Z427 65)⟩,⟨Z1394,(R Z4842 u78 78),Z1394,Z1394⟩,⟨Z2359,Z5315,Z2359,Z2359⟩,⟨Z3098,Z6744,Z3098,Z3098⟩⟩,⟨⟨Z661,Z4237,Z7723,Z661⟩,⟨(R u96 Z1649 96),(R (R Z4930 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5456 u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,Z6881,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3715,Z7114,(R u65 Z25 65)⟩,⟨Z1070,(R (R Z4557 u106 106) u109 109),Z1070,Z1070⟩,⟨Z1998,(R (R (R Z5034 u15 15) u79 79) u109 109),Z1998,Z1998⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z5725 u109 109),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z249,(R (R (R Z3973 u15 15) u78 78) u79 79),Z7287,Z249⟩,⟨(R u57 Z1239 57),(R Z4759 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,(R Z5170 u109 109),Z2233,Z2233⟩,⟨(R u57 Z2949 57),Z6101,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4117 u15 15) u79 79),Z7479,(R Z515 u15 15)⟩,⟨(R u96 Z1438 96),(R (R Z4864 u78 78) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5339,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3183 u30 30),Z6770,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u1 Z814 1),Z4298,(R Z7819 u104 104),(R u1 Z814 1)⟩,⟨Z1782,(R (R Z4949 u15 15) u79 79),Z1782,Z1782⟩,⟨Z2639,Z5493,Z2639,Z2639⟩,⟨Z3495,Z6927,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3754,Z7154,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1125,Z4618,Z1125,Z1125⟩,⟨Z2033,(R (R Z5056 u15 15) u79 79),Z2033,Z2033⟩,⟨(R u117 Z2834 117),(R (R Z5764 u106 106) u109 109),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4033 u78 78),(R Z7337 u104 104),(R Z329 u79 79)⟩,⟨Z1308,(R Z4784 u78 78),Z1308,Z1308⟩,⟨Z2273,Z5208,Z2273,Z2273⟩,⟨(R u57 Z3010 57),Z6304,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4151 u106 106),Z7576,(R u4 Z560 4)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z4887 u78 78),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5379 u106 106),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R Z3261 u128 128),(R Z6800 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z917,Z4350,Z917,Z917⟩,⟨(R u4 Z1831 4),(R (R Z4968 u15 15) u79 79),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2697,(R Z5542 u106 106),Z2697,Z2697⟩,⟨Z3548,Z7006,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3829,Z7184,(R u4 Z157 4)⟩,⟨Z1167,Z4713,Z1167,Z1167⟩,⟨(R u121 Z2123 121),Z5084,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z2879 64),(R Z5792 u109 109),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4061 u15 15) u79 79),(R Z7385 u104 104),(R u68 Z365 68)⟩,⟨Z1358,(R Z4806 u78 78),Z1358,Z1358⟩,⟨Z2316,(R Z5268 u106 106),Z2316,Z2316⟩,⟨Z3050,Z6716,Z3050,Z3050⟩⟩,⟨⟨Z605,Z4187,Z7665,Z605⟩,⟨(R u96 Z1581 96),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u64 Z2470 64),Z5413,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3337,Z6835,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z973 4),(R Z4389 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),(R (R Z4998 u15 15) u79 79),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2724 53),Z5571,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3586,Z7049,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,Z7079,(R u1 Z12 1)⟩,⟨Z1023,Z4502,Z1023,Z1023⟩,⟨(R Z1972 u104 104),(R (R (R Z5020 u15 15) u79 79) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2755 53),(R Z5685 u109 109),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3878,Z7244,(R u65 Z202 65)⟩,⟨Z1215,(R (R (R Z4746 u15 15) u78 78) u79 79),Z1215,Z1215⟩,⟨Z2215,(R (R Z5149 u106 106) u109 109),Z2215,Z2215⟩,⟨(R u121 Z2931 121),Z5846,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z436,(R (R Z4103 u15 15) u79 79),(R Z7455 u104 104),Z436⟩,⟨(R Z1415 u32 32),(R Z4848 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2363,(R Z5319 u109 109),Z2363,Z2363⟩,⟨Z3102,Z6751,Z3102,Z3102⟩⟩,⟨⟨Z670,Z4244,(R Z7782 u104 104),Z670⟩,⟨(R u1 Z1674 1),(R (R Z4935 u15 15) u79 79),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 Z2600 114),(R Z5471 u106 106),(R u114 Z2600 114),(R u114 Z2600 114)⟩,⟨Z3428,Z6892,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3721,(R Z7122 u104 104),(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),(R Z4573 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2016,(R (R Z5039 u15 15) u79 79),Z2016,Z2016⟩,⟨Z2806,(R Z5731 u109 109),Z2806,Z2806⟩⟩,⟨⟨Z270,(R Z3985 u78 78),Z7296,Z270⟩,⟨(R u121 Z1265 121),(R Z4764 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2238,Z5183,Z2238,Z2238⟩,⟨(R u57 Z2956 57),Z6124,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z535,Z4122,Z7508,Z535⟩,⟨(R Z1469 u30 30),(R Z4871 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2404,(R Z5355 u109 109),Z2404,Z2404⟩,⟨Z3211,Z6775,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),Z4310,Z7830,(R u65 Z849 65)⟩,⟨Z1802,(R (R Z4954 u15 15) u79 79),Z1802,Z1802⟩,⟨Z2658,Z5507,Z2658,Z2658⟩,⟨Z3505,Z6939,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3787,(R Z7161 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1137,(R Z4637 u109 109),Z1137,Z1137⟩,⟨Z2044,Z5064,Z2044,Z2044⟩,⟨(R u117 Z2844 117),(R Z5770 u106 106),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z334,(R Z4046 u78 78),Z7341,Z334⟩,⟨(R Z1314 u30 30),(R (R Z4789 u78 78) u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2278,Z5224,Z2278,Z2278⟩,⟨(R u57 Z3014 57),(R Z6469 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4170,(R Z7599 u104 104),(R u4 Z566 4)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z4897 u78 78),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2454,Z5386,Z2454,Z2454⟩,⟨(R u64 Z3267 64),(R Z6812 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z938,Z4358,Z938,Z938⟩,⟨(R u4 Z1837 4),(R (R Z4972 u15 15) u79 79),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2701,(R Z5550 u106 106),Z2701,Z2701⟩,⟨Z3566,Z7013,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3837,Z7191,(R u68 Z162 68)⟩,⟨Z1176,Z4719,Z1176,Z1176⟩,⟨Z2151,Z5093,Z2151,Z2151⟩,⟨(R Z2908 u104 104),Z5801,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4066 u15 15) u79 79),Z7392,(R u68 Z377 68)⟩,⟨Z1370,(R Z4812 u78 78),Z1370,Z1370⟩,⟨Z2321,(R Z5276 u106 106),Z2321,Z2321⟩,⟨Z3062,(R Z6725 u104 104),Z3062,Z3062⟩⟩,⟨⟨Z619,Z4194,(R Z7674 u104 104),Z619⟩,⟨(R u96 Z1588 96),(R (R Z4916 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u64 Z2474 64),Z5419,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3355,Z6852,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z982 4),Z4405,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2729 53),Z5585,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3593,Z7056,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,Z7096,(R u1 Z16 1)⟩,⟨(R u53 Z1043 53),Z4510,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1976 u104 104),(R (R Z5025 u15 15) u79 79),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2762 53),Z5701,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3882,Z7262,(R u65 Z212 65)⟩,⟨(R u96 Z1219 96),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2221,(R Z5156 u106 106),Z2221,Z2221⟩,⟨(R u121 Z2937 121),Z5852,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z462,(R (R Z4107 u15 15) u79 79),(R Z7462 u104 104),Z462⟩,⟨(R u96 Z1421 96),(R Z4852 u78 78),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2367,Z5325,Z2367,Z2367⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6759,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z678 u30 30),Z4249,Z7791,(R Z678 u30 30)⟩,⟨(R u65 Z1700 65),(R (R Z4940 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z5478,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,⟨Z3458,Z6897,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,Z7126,(R u65 Z33 65)⟩,⟨(R Z1102 u30 30),(R Z4581 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2023,(R (R Z5048 u15 15) u79 79),Z2023,Z2023⟩,⟨(R u53 Z2810 53),(R (R Z5753 u106 106) u109 109),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z3996 u78 78),Z7303,(R Z279 u78 78)⟩,⟨(R u121 Z1274 121),(R Z4769 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z5193,Z2242,Z2242⟩,⟨(R u121 (R u114 Z2977 114) 121),Z6161,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4130,(R Z7546 u104 104),(R Z544 u79 79)⟩,⟨Z1473,(R Z4875 u78 78),Z1473,Z1473⟩,⟨Z2413,Z5364,Z2413,Z2413⟩,⟨(R u64 Z3221 64),Z6782,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z869,Z4325,(R Z7838 u104 104),Z869⟩,⟨Z1815,(R (R (R Z4958 u15 15) u79 79) u109 109),Z1815,Z1815⟩,⟨(R Z2663 u113 113),(R Z5524 u109 109),(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3531,Z6967,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3801,Z7168,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1155,Z4657,Z1155,Z1155⟩,⟨Z2054,Z5072,Z2054,Z2054⟩,⟨(R u117 Z2848 117),(R Z5781 u106 106),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4051 u15 15) u79 79),Z7365,(R u4 Z341 4)⟩,⟨(R u94 Z1325 94),(R Z4794 u78 78),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R Z2290 u106 106),Z5231,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3028 121),Z6480,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4175,(R Z7619 u104 104),(R u68 Z581 68)⟩,⟨Z1553,(R Z4902 u78 78),Z1553,Z1553⟩,⟨(R u64 Z2460 64),(R Z5393 u109 109),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R u64 Z3275 64),(R Z6823 u104 104),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z958,Z4366,Z958,Z958⟩,⟨(R u68 Z1854 68),(R (R Z4977 u15 15) u79 79),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u114 Z2706 114),Z5557,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3572,(R Z7025 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3854,Z7198,(R u68 Z166 68)⟩,⟨Z1180,Z4730,Z1180,Z1180⟩,⟨Z2159,Z5098,Z2159,Z2159⟩,⟨(R u57 Z2914 57),Z5813,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4078 u15 15) u79 79),Z7412,(R u1 Z392 1)⟩,⟨Z1385,(R Z4817 u78 78),Z1385,Z1385⟩,⟨Z2351,Z5293,Z2351,Z2351⟩,⟨(R u64 Z3070 64),Z6733,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4213 u106 106),Z7683,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1605 u79 79),(R (R Z4920 u15 15) u79 79),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2493,Z5424,Z2493,Z2493⟩,⟨Z3375,(R Z6863 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z989 4),Z4414,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1942,(R (R Z5007 u15 15) u79 79),Z1942,Z1942⟩,⟨(R u53 Z2736 53),(R (R Z5664 u106 106) u109 109),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3606,Z7063,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,Z7109,(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),Z4545,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1986,(R (R (R Z5029 u15 15) u79 79) u109 109),Z1986,Z1986⟩,⟨(R u117 Z2782 117),(R Z5716 u106 106),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3886,(R Z7279 u104 104),(R u65 Z219 65)⟩,⟨(R u96 Z1226 96),(R Z4754 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2225,Z5161,Z2225,Z2225⟩,⟨(R u121 Z2944 121),Z5872,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4112 u15 15) u79 79),(R Z7474 u104 104),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1427 96),(R (R Z4859 u78 78) u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5331,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6765,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4269,Z7800,(R (R Z783 u15 15) u32 32)⟩,⟨(R u114 Z1744 114),(R (R (R Z4944 u15 15) u79 79) u109 109),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2613,(R Z5487 u109 109),Z2613,Z2613⟩,⟨Z3472,Z6917,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3737,Z7143,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,(R Z4589 u109 109),Z1114,Z1114⟩,⟨(R Z2027 u104 104),(R (R Z5052 u15 15) u79 79),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u53 Z2820 53),(R Z5759 u106 106),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4018 u78 78) u109 109),Z7323,(R Z303 u15 15)⟩,⟨(R u121 Z1280 121),(R Z4777 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,(R Z5200 u109 109),Z2248,Z2248⟩,⟨(R u57 Z3000 57),(R Z6272 u104 104),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4136,Z7571,(R u4 Z551 4)⟩,⟨(R u94 Z1481 94),(R (R Z4881 u78 78) u109 109),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2432,(R Z5373 u106 106),Z2432,Z2432⟩,⟨Z3257,Z6788,Z3257,Z3257⟩⟩,⟨⟨(R Z888 u50 50),Z4334,Z7849,(R Z888 u50 50)⟩,⟨(R u4 Z1822 4),(R (R Z4963 u15 15) u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2673,(R Z5534 u109 109),Z2673,Z2673⟩,⟨Z3540,Z6979,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3808,Z7176,(R u4 Z145 4)⟩,⟨Z1161,Z4694,Z1161,Z1161⟩,⟨(R u57 Z2086 57),Z5079,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2874 64),(R Z5786 u106 106),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4056 u15 15) u79 79),(R Z7377 u104 104),(R u4 Z351 4)⟩,⟨Z1341,(R Z4802 u78 78),Z1341,Z1341⟩,⟨(R Z2294 u106 106),(R Z5258 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3038 121),(R Z6660 u104 104),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4182,Z7641,(R u68 Z589 68)⟩,⟨Z1571,(R (R Z4906 u15 15) u79 79),Z1571,Z1571⟩,⟨(R u64 Z2464 64),Z5399,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨(R u64 (R Z3288 u32 32) 64),Z6827,(R u64 (R Z3288 u32 32) 64),(R u64 (R Z3288 u32 32) 64)⟩⟩,⟨⟨Z967,Z4378,Z967,Z967⟩,⟨Z1871,(R (R Z4993 u15 15) u79 79),Z1871,Z1871⟩,⟨Z2717,(R Z5564 u109 109),Z2717,Z2717⟩,⟨Z3581,Z7038,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3864,(R Z7221 u104 104),(R u68 Z170 68)⟩,⟨Z1186,(R (R (R Z4736 u15 15) u78 78) u79 79),Z1186,Z1186⟩,⟨Z2189,Z5106,Z2189,Z2189⟩,⟨(R u57 Z2920 57),(R Z5822 u109 109),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z7428 u104 104),(R u65 Z418 65)⟩,⟨Z1390,(R Z4825 u78 78),Z1390,Z1390⟩,⟨Z2355,Z5306,Z2355,Z2355⟩,⟨Z3086,Z6739,Z3086,Z3086⟩⟩,⟨⟨Z654,Z4225,(R Z7712 u104 104),Z654⟩,⟨(R u96 Z1638 96),(R (R Z4926 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5430,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3386,(R Z6872 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4476 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1949,(R (R Z5011 u15 15) u79 79),Z1949,Z1949⟩,⟨(R u117 Z2741 117),(R Z5670 u106 106),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3633,Z7069,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32787 ok32787)
