import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s25571 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450682937349) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 837765194645454894) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306960629901) (lf 124805711134758) (lf 130306960629901) (lf 130306960629901)) (node (lf 7986798679) (lf 936836693758705690) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812062219) (lf 94566456066076) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994319) (lf 119854284357686) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839052823) (lf 120958896332860) (lf 5839052823) (lf 5839052823)) (node (lf 3211559) (lf 936857584882286662) (lf 3211559) (lf 3211559))) (node (node (lf 10403111059) (lf 8456503324) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550600218) (lf 112158642667596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 827491) (lf 990896381021896716) (lf 827491) (lf 827491)) (node (lf 3178857) (lf 990906279982137406) (lf 3178857) (lf 3178857))) (node (node (lf 1279055281468424204) (lf 8043564137036567134252) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 125908377247941) (lf 1022398488668962828) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859787) (lf 855771900063236116) (lf 1859787) (lf 1859787)) (lf 94564442800133))) (node (node (node (lf 1597579) (lf 117656066375685) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 95665967972398) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192781) (lf 846766896543399972) (lf 62128917192781) (lf 62128917192781)) (node (lf 14020088513050675347516) (lf 8560145018799807512602) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 81000834017446539126980612) (lf 6442893340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 918836585008037946) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103971162662587912732344344) (lf 1130517868967493702) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3522871) (lf 7010555472807673069606) (lf 3522871) (lf 3522871))) (node (node (lf 84022336846697872777953286) (lf 8412499010814847860766) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548475) (lf 8322285646) (lf 1548475) (lf 1548475)) (node (lf 1062977070778040516) (lf 8559964868217642598414) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3539315)) (node (node (lf 88521357582479) (lf 837764097012875308) (lf 88521357582479) (lf 88521357582479)) (node (lf 8486466154191170060422) (lf 1044959917515800588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676941) (lf 7674701299961603538964) (lf 15906676941) (lf 15906676941)) (lf 837765197262700590))) (node (node (node (lf 319495) (lf 1035953265466703877) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 1035923580129165358) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430150867) (lf 1022421580829409328) (lf 14430150867) (lf 14430150867)) (node (lf 3293449) (lf 972868789715271718) (lf 3293449) (lf 3293449))) (node (node (lf 96217938911371) (lf 112157702848540) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 963872583295090746) (lf 1466419) (lf 1466419)) (node (lf 1126020867820241098) (lf 7010429357724455305228) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227973) (lf 936845484885475376) (lf 3227973) (lf 3227973))) (node (node (lf 5972893717) (lf 918821193858514974) (lf 5972893717) (lf 5972893717)) (node (lf 12819325103) (lf 981902374833176662) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 972865489972428814) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473791)) (node (node (lf 1335331) (lf 963864886713696300) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 1130511268542185492) (lf 14564270279) (lf 14564270279)) (node (lf 16040902830) (lf 87970997010454) (lf 16040902830) (lf 16040902830)) (lf 8926396470))) (node (node (node (lf 1187973) (lf 837756396002066460) (lf 1187973) (lf 1187973)) (node (lf 103915728511117) (lf 117653516173366) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307530437) (lf 16846127160) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326229) (lf 127554087092280) (lf 3326229) (lf 3326229))) (node (node (lf 14026940559) (lf 981902372551442460) (lf 14026940559) (lf 14026940559)) (node (lf 103366039732372) (lf 112158508171340) (lf 103366039732372) (lf 103366039732372)) (node (lf 6510272543) (lf 936836692819181580) (lf 6510272543) (lf 6510272543)) (node (lf 3424597) (lf 1044942872669356088) (lf 3424597) (lf 3424597))) (node (node (lf 102815008776331) (lf 981871587702292510) (lf 102815008776331) (lf 102815008776331)) (node (lf 14161584323) (lf 125352782102624) (lf 14161584323) (lf 14161584323)) (node (lf 893003) (lf 990896381156114446) (lf 893003) (lf 893003)) (lf 8926511132)) (node (node (lf 125905692598437) (lf 94566456721452) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698504387) (lf 138003474464790) (lf 14698504387) (lf 14698504387)) (node (lf 2023651) (lf 120956345843734) (lf 2023651) (lf 2023651)) (lf 102263507877946)))) (node (node (node (node (lf 548875) (lf 9060728910) (lf 548875) (lf 548875)) (node (lf 3825541159) (lf 837765196658720814) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132620) (lf 124807187529788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023639) (lf 990882088310046746) (lf 2023639) (lf 2023639))) (node (node (lf 13624254603) (lf 95662746484764) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 126450683084854) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415255) (lf 1022424880303865918) (lf 135804250415255) (lf 135804250415255)) (node (lf 3375405) (lf 972891879459455056) (lf 3375405) (lf 3375405))) (node (node (lf 14161240211) (lf 8322416668) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 981902372551442510) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876195) (lf 990906276626694156) (lf 1876195) (lf 1876195)) (node (lf 3359083) (lf 7969930296323065118788) (lf 3359083) (lf 3359083))) (node (node (lf 34636696870935) (lf 783720901618548780) (lf 34636696870935) (lf 34636696870935)) (node (lf 8412670172895966150788) (lf 124805308317708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1663147) (lf 972865490375082004) (lf 1663147) (lf 1663147)) (lf 1035922479140667397))) (node (node (node (lf 7158066364012550996100) (lf 1035947767908483077) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 963865984212058158) (lf 3154485291) (lf 3154485291)) (node (lf 101553901283135817486237712) (lf 1022420480646676518) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 14093884496544902529086) (lf 990910675612794906) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 112711552868493) (lf 918836583665713180) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695688721) (lf 981886979388588090) (lf 62125695688721) (lf 62125695688721)) (node (lf 12691792317210304249880) (lf 1130522267685158992) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3277113) (lf 936839987327336486) (lf 3277113) (lf 3277113))) (node (node (lf 118208171548823) (lf 86866653528094) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564735) (lf 8322416718) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 7010456380421731205134) (lf 1892455) (lf 1892455)) (lf 3219847)) (node (node (lf 105014032031895) (lf 918828890305691692) (lf 105014032031895) (lf 105014032031895)) (node (lf 4899528773) (lf 124804099670030) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 7674728321559367811092) (lf 1957999) (lf 1957999)) (lf 1035923578652311557))) (node (node (node (lf 1368199) (lf 126451354222597) (lf 1368199) (lf 1368199)) (node (lf 33538393350157) (lf 95665968349230) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698602707) (lf 1022431476434206768) (lf 14698602707) (lf 14698602707)) (node (lf 3244301) (lf 846773497706807344) (lf 3244301) (lf 3244301))) (node (node (lf 783713206245908614) (lf 117653516173340) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1532083) (lf 1026922976333529146) (lf 1532083) (lf 1532083)) (node (lf 1126020317460381850) (lf 720658413146783756) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211591) (lf 7969840213335401267248) (lf 3211591) (lf 3211591))) (node (node (lf 14563877015) (lf 86867861684254) (lf 14563877015) (lf 14563877015)) (node (lf 105015844126878) (lf 117656200675414) (lf 105015844126878) (lf 105015844126878)) (node (lf 62129454243913) (lf 990883187016384526) (lf 62129454243913) (lf 62129454243913)) (lf 95666571690012)) (node (node (lf 12013854883) (lf 981879285088993324) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 124809334915092) (lf 15638012101) (lf 15638012101)) (node (lf 13577312605488510992432) (lf 891800697216483350) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 8456159239))) (node (node (node (lf 1253521) (lf 86869874556956) (lf 1253521) (lf 1253521)) (node (lf 130304812884109) (lf 7516831798) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510599237781) (lf 1130507972691607612) (lf 121510599237781) (lf 121510599237781)) (node (lf 3277079) (lf 120958896832572) (lf 3277079) (lf 3277079))) (node (node (lf 11879587985) (lf 117655261069340) (lf 11879587985) (lf 11879587985)) (node (lf 31339772698647) (lf 954875278705459276) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107619407) (lf 6494001588452941152268) (lf 6107619407) (lf 6107619407)) (node (lf 3277145) (lf 7674701321951836094524) (lf 3277145) (lf 3277145))) (node (node (lf 120409073868939) (lf 86869740879902) (lf 120409073868939) (lf 120409073868939)) (node (lf 1613893) (lf 8322416736) (lf 1613893) (lf 1613893)) (node (lf 811051) (lf 720658413683654676) (lf 811051) (lf 811051)) (lf 86870479077406)) (node (node (lf 1368103) (lf 963865983540707374) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 1022420479841370138) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056403) (lf 7674701301061115166742) (lf 2056403) (lf 2056403)) (lf 112155421147141)))) (node (node (node (node (lf 1138821) (lf 1035944469373550597) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 8412634127599762243630) (lf 7046766629) (lf 7046766629)) (node (lf 44535523106831) (lf 124808529707088) (lf 44535523106831) (lf 44535523106831)) (node (lf 1908953) (lf 7010555466210603302938) (lf 1908953) (lf 1908953))) (node (node (lf 11476885643) (lf 95663954444316) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221903) (lf 125352782102582) (lf 131403519221903) (lf 131403519221903)) (node (lf 972895731106496662) (lf 124809335259198) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3522861) (lf 1044953871544025176) (lf 3522861) (lf 3522861))) (node (node (lf 83418980732527781374738436) (lf 774706003769131038) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150619963546) (lf 117655261069390) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 990873291411587086) (lf 1876069) (lf 1876069)) (node (lf 3408241) (lf 990906280519008326) (lf 3408241) (lf 3408241))) (node (node (lf 4228112411) (lf 1026915279751790636) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 124803965452300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389533805) (lf 990882087907393556) (lf 8389533805) (lf 8389533805)) (lf 94566321848325))) (node (node (node (lf 303109) (lf 7516979205) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 981880383795314734) (lf 11611234467) (lf 11611234467)) (node (lf 114912656949392) (lf 1022425978204897318) (lf 114912656949392) (lf 114912656949392)) (node (lf 3416479) (lf 882795697656070180) (lf 3416479) (lf 3416479))) (node (node (lf 918828891648401540) (lf 102261024309276) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524526761) (lf 102262903521338) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564384921) (lf 124809335472216) (lf 14564384921) (lf 14564384921)) (node (lf 3440955) (lf 7674692302657953431590) (lf 3440955) (lf 3440955))) (node (node (lf 963853893275631750) (lf 837756397344473118) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638576082975) (lf 981901275455766612) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563297027211302) (lf 738678309348737038) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3441021)) (node (node (lf 720663361889681550) (lf 8043735273822407524396) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5436416069) (lf 1130517865209397262) (lf 5436416069) (lf 5436416069)) (node (lf 7584210991) (lf 6493947550754970746902) (lf 7584210991) (lf 7584210991)) (lf 95666572345390))) (node (node (node (lf 598033) (lf 8322416645) (lf 598033) (lf 598033)) (node (lf 90673421238057828838834188) (lf 981886979388424246) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698569875) (lf 138003474677808) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 972874287273410608) (lf 3260687) (lf 3260687))) (node (node (lf 3288473615) (lf 126450682937372) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 102263037886522) (lf 12550824083) (lf 12550824083)) (node (lf 121510666338508) (lf 7010456379322219577356) (lf 121510666338508) (lf 121510666338508)) (node (lf 3342663) (lf 990906279042613296) (lf 3342663) (lf 3342663))) (node (node (lf 972865490711134356) (lf 8043735266125826129950) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1564833) (lf 119855089713242) (lf 1564833) (lf 1564833)) (node (lf 15638257893) (lf 990888684574605326) (lf 15638257893) (lf 15638257893)) (lf 112159246352412)) (node (node (lf 88255274378863047984037892) (lf 94566322274348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 1022408384944848918) (lf 1663051) (lf 1663051)) (node (lf 958563) (lf 1044923084547358742) (lf 958563) (lf 958563)) (lf 102263507501114))) (node (node (node (lf 1646745) (lf 94563234840604) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 116554675683382) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 990910679573217428) (lf 891816086956720188) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3391773) (lf 936853186835775550) (lf 3391773) (lf 3391773))) (node (node (lf 1204243) (lf 1026940568519524380) (lf 1204243) (lf 1204243)) (node (lf 171527639580696) (lf 963882476886474828) (lf 171527639580696) (lf 171527639580696)) (node (lf 6107553823) (lf 7231916387398939181068) (lf 6107553823) (lf 6107553823)) (node (lf 3514795) (lf 990899682778054716) (lf 3514795) (lf 3514795))) (node (node (lf 981886983952621706) (lf 86869741010974) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 97926681115941660810297348) (lf 1035953267077333092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941731) (lf 720660612706942996) (lf 1941731) (lf 1941731)) (lf 783720902088310828)) (node (node (lf 88859811120682653817520134) (lf 1035923578652377134) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124497688531337228) (lf 1022431474957811738) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1728691) (lf 990906277297782806) (lf 1728691) (lf 1728691)) (lf 112159112544332)))) (node (node (node (node (lf 1204359) (lf 117656670437462) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 95663954706478) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 138003206111320) (lf 1712209) (lf 1712209)) (node (lf 1007675) (lf 7010609509406131847194) (lf 1007675) (lf 1007675))) (node (node (lf 24740957921293) (lf 112155286749212) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715651750) (lf 8456732726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108003719927611542) (lf 1022435875822960708) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244337) (lf 990896382632509476) (lf 3244337) (lf 3244337))) (node (node (lf 14295441557) (lf 783713200205316126) (lf 14295441557) (lf 14295441557)) (node (lf 33539064438813) (lf 119854284357710) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076771388835266596) (lf 6493929531958414721038) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539313)) (node (node (lf 4228112399) (lf 7896044227642150830124) (lf 4228112399) (lf 4228112399)) (node (lf 127008023060679) (lf 1022431474018287628) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693645) (lf 855765297222058004) (lf 7315693645) (lf 7315693645)) (lf 95666437537838))) (node (node (node (lf 1351813) (lf 9060712544) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 95665833902126) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 1044959919260631078) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 91270202982438) (lf 3178761) (lf 3178761))) (node (node (lf 81605370723237347941498886) (lf 112155421147164) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 954865383100809274) (lf 11879702673) (lf 11879702673)) (node (lf 6107521051) (lf 990869992742436876) (lf 6107521051) (lf 6107521051)) (node (lf 3350935) (lf 7674701309857208188966) (lf 3350935) (lf 3350935))) (node (node (lf 1677910037) (lf 918821190637289502) (lf 1677910037) (lf 1677910037)) (node (lf 69823216672815) (lf 116556689047636) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108608413863) (lf 846764700405825550) (lf 128108608413863) (lf 128108608413863)) (lf 3359103)) (node (node (lf 855771350710796430) (lf 8043744281021662281772) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7047094345) (lf 846758100450377748) (lf 7047094345) (lf 7047094345)) (node (lf 8523735119) (lf 990876590483390486) (lf 8523735119) (lf 8523735119)) (lf 8926117942))) (node (node (node (lf 1187975) (lf 9060728944) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 102263037575222) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486623764) (lf 138001326243896) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195157) (lf 104464342564920) (lf 3195157) (lf 3195157))) (node (node (lf 5436219409) (lf 981901273039798300) (lf 5436219409) (lf 5436219409)) (node (lf 12684927125) (lf 102262903799866) (lf 12684927125) (lf 12684927125)) (node (lf 8523620443) (lf 87970325921804) (lf 8523620443) (lf 8523620443)) (node (lf 3457359) (lf 120958896013368) (lf 3457359) (lf 3457359))) (node (node (lf 50031738724379) (lf 8043744273325080887326) (lf 50031738724379) (lf 50031738724379)) (node (lf 1450145) (lf 119855224062042) (lf 1450145) (lf 1450145)) (node (lf 15638241449) (lf 7674692289463813898254) (lf 15638241449) (lf 15638241449)) (lf 119855827861532)) (node (node (lf 11611185315) (lf 1026915281496997932) (lf 11611185315) (lf 11611185315)) (node (lf 6107521035) (lf 1022425977131155478) (lf 6107521035) (lf 6107521035)) (node (lf 974899) (lf 7010555464011580047382) (lf 974899) (lf 974899)) (lf 102263641866298))) (node (node (node (lf 1006739467) (lf 94564442800156) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994347) (lf 1035945568885194806) (lf 34637904994347) (lf 34637904994347)) (node (lf 1761367) (lf 1022431477239513148) (lf 1761367) (lf 1761367)) (node (lf 3227941) (lf 936856485370658884) (lf 3227941) (lf 3227941))) (node (node (lf 10134659219) (lf 125351037239324) (lf 10134659219) (lf 10134659219)) (node (lf 34638710399003) (lf 112157703012428) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523538463) (lf 7010609501709550452748) (lf 8523538463) (lf 8523538463)) (node (lf 3408231) (lf 7674728344649111994430) (lf 3408231) (lf 3408231))) (node (node (lf 33537051025429) (lf 6862972516317008347180) (lf 33537051025429) (lf 33537051025429)) (node (lf 125908377182403) (lf 126452293927014) (lf 125908377182403) (lf 125908377182403)) (node (lf 1958115) (lf 747685509006147604) (lf 1958115) (lf 1958115)) (lf 837764097616855084)) (node (node (lf 783718705347707014) (lf 7527109347266800336942) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306960662733) (lf 124809334964250) (lf 130306960662733) (lf 130306960662733)) (node (lf 7852564565) (lf 792721505682587674) (lf 7852564565) (lf 7852564565)) (lf 117656804573262))))) (node (node (node (node (node (lf 286727) (lf 8926396494) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 8412553062806469427246) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 124806382223408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986798647) (lf 972865490777735194) (lf 7986798647) (lf 7986798647))) (node (node (lf 9597722763) (lf 95661135872028) (lf 9597722763) (lf 9597722763)) (node (lf 61027123601455) (lf 119855089664054) (lf 61027123601455) (lf 61027123601455)) (node (lf 119311441748167) (lf 124809335242812) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227943) (lf 972886381901316166) (lf 3227943) (lf 3227943))) (node (node (lf 12013723795) (lf 125351842578460) (lf 12013723795) (lf 12013723795)) (node (lf 94905178115550791936065562) (lf 963886874261880910) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 843875) (lf 8560145011103226118156) (lf 843875) (lf 843875)) (node (lf 3228009) (lf 8560226103384309628990) (lf 3228009) (lf 3228009))) (node (node (lf 10478020865789331144716) (lf 783720899605282860) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7822338331541218279556) (lf 1130484879725854732) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859755) (lf 882793497827508244) (lf 1859755) (lf 1859755)) (lf 94566926254124))) (node (node (node (lf 1335443) (lf 117656670683222) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 8043735274921919152174) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192777) (lf 1022413883576811558) (lf 62128917192777) (lf 62128917192777)) (node (lf 1711436586065756220) (lf 990899680496353306) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 95117487743115) (lf 125351036895260) (lf 95117487743115) (lf 95117487743115)) (node (lf 1450033) (lf 918836586081779770) (lf 1450033) (lf 1450033)) (node (lf 12691792317210438565912) (lf 1022435875957178438) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3178809) (lf 990888686185218086) (lf 3178809) (lf 3178809))) (node (node (lf 84023517438318590189256710) (lf 783713204902936606) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107373) (lf 8456503374) (lf 12685107373) (lf 12685107373)) (node (lf 1062977070778040484) (lf 720660612304289806) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3252619)) (node (node (lf 105014166282391) (lf 837764097147093036) (lf 105014166282391) (lf 105014166282391)) (node (lf 1035945575462789254) (lf 124805308334094) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906676909) (lf 7969849205141493235732) (lf 15906676909) (lf 15906676909)) (lf 918829990421299246))) (node (node (node (lf 581639) (lf 125353251962980) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 1035923580263383086) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 1130507971886301232) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 120957420437542) (lf 3326217) (lf 3326217))) (node (node (lf 6420178585566483398790) (lf 112158508154908) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3959873587) (lf 981886979791339578) (lf 3959873587) (lf 3959873587)) (node (lf 1126020867820241050) (lf 7231790286609372577804) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3293509) (lf 1044931877552980016) (lf 3293509) (lf 3293509))) (node (node (lf 5973155865) (lf 954849988058923038) (lf 5973155865) (lf 5973155865)) (node (lf 12819325087) (lf 981902374967394390) (lf 12819325087) (lf 12819325087)) (node (lf 1908841) (lf 120957017636878) (lf 1908841) (lf 1908841)) (lf 3539327)) (node (node (lf 2617548835) (lf 981879283209945132) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 1022425976996937748) (lf 15638012103) (lf 15638012103)) (node (lf 62129856913457) (lf 846764700942696470) (lf 62129856913457) (lf 62129856913457)) (lf 8321941509))) (node (node (node (lf 1253509) (lf 86866653331484) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 119852807864374) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530389) (lf 127558583386168) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162391) (lf 855787294031331388) (lf 3162391) (lf 3162391))) (node (node (lf 10805715085) (lf 117654187327516) (lf 10805715085) (lf 10805715085)) (node (lf 12617810068) (lf 112158642389068) (lf 12617810068) (lf 12617810068)) (node (lf 8523620431) (lf 972865489838211084) (lf 8523620431) (lf 8523620431)) (node (lf 3178841) (lf 120960238354488) (lf 3178841) (lf 3178841))) (node (node (lf 120407194820747) (lf 981871588641816606) (lf 120407194820747) (lf 120407194820747)) (node (lf 13624729795) (lf 126451354222688) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 8560145012202737745934) (lf 892971) (lf 892971)) (lf 9060728860)) (node (node (lf 15369314469) (lf 837765192095285294) (lf 15369314469) (lf 15369314469)) (node (lf 14698504331) (lf 124805308432410) (lf 14698504331) (lf 14698504331)) (node (lf 2023635) (lf 7010609507207108591638) (lf 2023635) (lf 2023635)) (lf 102263037575173)))) (node (node (node (node (lf 286739) (lf 116557158809684) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 918829986730311726) (lf 7046766631) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 124807321747518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781975) (lf 6936723453919357091866) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403045515) (lf 954858784151683100) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510351) (lf 7516979254) (lf 97318524510351) (lf 97318524510351)) (node (lf 118211661586583) (lf 1022431477373730878) (lf 118211661586583) (lf 118211661586583)) (node (lf 3440941) (lf 120960239009872) (lf 3440941) (lf 3440941))) (node (node (lf 7748434236364146507923) (lf 8456634396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 117654187327566) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892579) (lf 720657313769357326) (lf 1892579) (lf 1892579)) (node (lf 3457387) (lf 990906280384790596) (lf 3457387) (lf 3457387))) (node (node (lf 2080595991) (lf 837764092583657516) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167501956) (lf 1022407284762116108) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9224444023323630321834) (lf 120957017686036) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 1035922481221517356))) (node (node (node (lf 1089541) (lf 119855089664005) (lf 1089541) (lf 1089541)) (node (lf 3959791659) (lf 963865986225324078) (lf 3959791659) (lf 3959791659)) (node (lf 101553901350691461298454544) (lf 1130506871703568422) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3162371) (lf 792723705108496420) (lf 3162371) (lf 3162371))) (node (node (lf 774698310208405636) (lf 102259816349724) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695672337) (lf 102261024473146) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564384981) (lf 120960238510160) (lf 14564384981) (lf 14564384981)) (node (lf 3309881) (lf 120957419585574) (lf 3309881) (lf 3309881))) (node (node (lf 118208171532435) (lf 86867861487646) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638576148527) (lf 8456634446) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273252903) (lf 7674539167076483022862) (lf 57731273252903) (lf 57731273252903)) (lf 3375485)) (node (node (lf 105014032031887) (lf 1026915279751987244) (lf 105014032031887) (lf 105014032031887)) (node (lf 5436416071) (lf 846754801915494414) (lf 5436416071) (lf 5436416071)) (node (lf 7584211047) (lf 990899680093700116) (lf 7584211047) (lf 7584211047)) (lf 95666438012974))) (node (node (node (lf 1630343) (lf 126452159528965) (lf 1630343) (lf 1630343)) (node (lf 90671650296583557193433100) (lf 918836583665713206) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430134467) (lf 1130517867491098672) (lf 14430134467) (lf 14430134467)) (node (lf 3162383) (lf 855780696961564720) (lf 3162383) (lf 3162383))) (node (node (lf 783713206178758790) (lf 119852807864348) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466531) (lf 1035930175722487866) (lf 1466531) (lf 1466531)) (node (lf 121510733455565) (lf 7010438364923710062604) (lf 121510733455565) (lf 121510733455565)) (node (lf 3227975) (lf 990895283926171696) (lf 3227975) (lf 3227975))) (node (node (lf 10805780629) (lf 86868935426078) (lf 10805780629) (lf 10805780629)) (node (lf 12819341473) (lf 117656200806486) (lf 12819341473) (lf 12819341473)) (node (lf 62129454227529) (lf 6936768483318561112078) (lf 62129454227529) (lf 62129454227529)) (lf 3624108037)) (node (node (lf 8338730055520019054755) (lf 981879285223211052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 138003474448404) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510795824) (lf 936836693490270230) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 918836583665713157))) (node (node (node (lf 1384593) (lf 783720896249823260) (lf 1384593) (lf 1384593)) (node (lf 6936768500368374268044) (lf 8322138166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307415701) (lf 882808887701962812) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293463) (lf 1044938478381236284) (lf 3293463) (lf 3293463))) (node (node (lf 14027071633) (lf 117656066375708) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 954875279510765644) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523571287) (lf 7010510422517748121612) (lf 8523571287) (lf 8523571287)) (node (lf 3293529) (lf 990896384243122236) (lf 3293529) (lf 3293529))) (node (node (lf 837756402512576650) (lf 86869875097630) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55531042086981) (lf 8456634464) (lf 55531042086981) (lf 55531042086981)) (node (lf 614443) (lf 6936651393026784149524) (lf 614443) (lf 614443)) (lf 1035914782559158277)) (node (node (lf 56628540203047) (lf 981880382318624814) (lf 56628540203047) (lf 56628540203047)) (node (lf 12248998395249496195084) (lf 1130507970409906202) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056371) (lf 990896381692985366) (lf 2056371) (lf 2056371)) (lf 1035940071326973957)))) (node (node (node (node (lf 1204357) (lf 116557158940756) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 918829989951537198) (lf 3825606697) (lf 3825606697)) (node (lf 5436465167) (lf 138002669240400) (lf 5436465167) (lf 5436465167)) (node (lf 16510681304) (lf 990888685379911706) (lf 16510681304) (lf 16510681304))) (node (node (lf 13624369291) (lf 1026916379263352860) (lf 13624369291) (lf 13624369291)) (node (lf 105015105904783) (lf 126452293746742) (lf 105015105904783) (lf 105015105904783)) (node (lf 1108004270019068054) (lf 138003474792510) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3457327) (lf 127558114082920) (lf 3457327) (lf 3457327))) (node (node (lf 10182981044251920580612) (lf 8412490003615593103390) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224218816401005428890) (lf 117656066375758) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 5682272792713718054926) (lf 57731139018789) (lf 57731139018789)) (node (lf 3441009) (lf 990910678565584966) (lf 3441009) (lf 3441009))) (node (node (lf 34636696838159) (lf 94566321930284) (lf 34636696838159) (lf 34636696838159)) (node (lf 98531217785703672605851654) (lf 846753702403866636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194637) (lf 6936723450620822208532) (lf 7584194637) (lf 7584194637)) (lf 94566926483500))) (node (node (node (lf 565253) (lf 8926396512) (lf 565253) (lf 565253)) (node (lf 12550774955) (lf 981880384734838830) (lf 12550774955) (lf 12550774955)) (node (lf 14027423888) (lf 1022431475763118118) (lf 14027423888) (lf 14027423888)) (node (lf 3514795) (lf 936838893184614436) (lf 3514795) (lf 3514795))) (node (node (lf 1171471) (lf 102262098051100) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 102263037739066) (lf 11879702701) (lf 11879702701)) (node (lf 14564368585) (lf 127558584336488) (lf 14564368585) (lf 14564368585)) (node (lf 3473723) (lf 7969840207837843128358) (lf 3473723) (lf 3473723))) (node (node (lf 963857191877664902) (lf 837756398552432670) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 69823216705583) (lf 1026937269984690260) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777095) (lf 747685508603494414) (lf 131407277777095) (lf 131407277777095)) (lf 3473789)) (node (node (lf 855771900802187414) (lf 954857685445673004) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5973286981) (lf 138003474399246) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 6936669408524805292054) (lf 8523735143) (lf 8523735143)) (lf 102263507337270))) (node (node (node (lf 598041) (lf 8926494832) (lf 598041) (lf 598041)) (node (lf 90673421238059478307602444) (lf 102261024309302) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1744981) (lf 1044959919931719728) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 120958091526192) (lf 3293455) (lf 3293455))) (node (node (lf 5435957263) (lf 7516831772) (lf 5435957263) (lf 5435957263)) (node (lf 12685041829) (lf 1026922977944174650) (lf 12685041829) (lf 12685041829)) (node (lf 14832795852) (lf 990876589812301836) (lf 14832795852) (lf 14832795852)) (node (lf 3375437) (lf 990910677089189936) (lf 3375437) (lf 3375437))) (node (node (lf 1269787) (lf 954849988864278558) (lf 1269787) (lf 1269787)) (node (lf 12685025441) (lf 119855223930970) (lf 12685025441) (lf 12685025441)) (node (lf 15638257865) (lf 855761998687174670) (lf 15638257865) (lf 15638257865)) (lf 9060335644)) (node (node (lf 10773348921001831055364) (lf 94566456492076) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302231115) (lf 846759199962005526) (lf 5302231115) (lf 5302231115)) (node (lf 958547) (lf 6936723451720333836310) (lf 958547) (lf 958547)) (lf 954865384510095418))) (node (node (node (lf 1646761) (lf 954857684640038940) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 116555749425206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 972894631594852500) (lf 1022425979681292348) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3490077) (lf 972881983854805054) (lf 3490077) (lf 3490077))) (node (node (lf 1543675923) (lf 119854284357660) (lf 1543675923) (lf 1543675923)) (node (lf 1405154423445192728) (lf 963882478765523020) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8523571231) (lf 990888684440387596) (lf 8523571231) (lf 8523571231)) (node (lf 3391845) (lf 990900782289698876) (lf 3391845) (lf 3391845))) (node (node (lf 981886983751221386) (lf 86869875228702) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 97926681115943859833552900) (lf 125352782200932) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2056429) (lf 7010456383720266088468) (lf 2056429) (lf 2056429)) (lf 94561624227845)) (node (node (lf 96218610196643) (lf 95665028251694) (lf 96218610196643) (lf 96218610196643)) (node (lf 121509793849485) (lf 1130517866014703642) (lf 121509793849485) (lf 121509793849485)) (node (lf 1126035161941164210) (lf 8560226081394077073430) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 112159246762060)))) (node (node (node (node (lf 1597575) (lf 117656804655190) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 1026916379263615022) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412365) (lf 15235514528) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056411) (lf 990895282449776666) (lf 2056411) (lf 2056411))) (node (node (lf 42334217805837) (lf 5234933788) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781442908838841073806) (lf 918836583800078394) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777753) (lf 124809335308356) (lf 1777753) (lf 1777753)) (node (lf 3309873) (lf 990906278237306916) (lf 3309873) (lf 3309873))) (node (node (lf 954846693886673028) (lf 6862972508620426952734) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 68723570860077) (lf 119855089664078) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132933) (lf 7010438366023221690382) (lf 130307766132933) (lf 130307766132933)) (lf 3359091)) (node (node (lf 88521357615255) (lf 837764095133827116) (lf 88521357615255) (lf 88521357615255)) (node (lf 127008023044291) (lf 1022435872064864268) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501005) (lf 120956211626004) (lf 8389501005) (lf 8389501005)) (lf 95661135872007))) (node (node (node (lf 1613957) (lf 8926511200) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 95665968119854) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 846773493613166640) (lf 5839167571) (lf 5839167571)) (node (lf 3211529) (lf 846768000148668454) (lf 3211529) (lf 3211529))) (node (node (lf 81605370723245044590043142) (lf 954875276826345500) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11879686313) (lf 8043744288718243676218) (lf 11879686313) (lf 11879686313)) (node (lf 121510733439179) (lf 720657313635139596) (lf 121510733439179) (lf 121510733439179)) (node (lf 3547567) (lf 990896382766727206) (lf 3547567) (lf 3547567))) (node (node (lf 3825410071) (lf 7896125284738862252062) (lf 3825410071) (lf 3825410071)) (node (lf 69823216672799) (lf 116556689178708) (lf 69823216672799) (lf 69823216672799)) (node (lf 9076870068535266394310) (lf 855771899660582926) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3383707)) (node (node (lf 10805829785) (lf 963864884700430380) (lf 10805829785) (lf 10805829785)) (node (lf 7047159881) (lf 1022420479438716948) (lf 7047159881) (lf 7047159881)) (node (lf 8523735087) (lf 8559982887014198624278) (lf 8523735087) (lf 8523735087)) (lf 117656670355510))) (node (node (node (lf 1253511) (lf 8926511228) (lf 1253511) (lf 1253511)) (node (lf 103915460059277) (lf 954875276826345526) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544308434414017740820) (lf 124807723647032) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227925) (lf 114359947362360) (lf 3227925) (lf 3227925))) (node (node (lf 9731956877) (lf 116554675683356) (lf 9731956877) (lf 9731956877)) (node (lf 12617924772) (lf 102263038017594) (lf 12617924772) (lf 12617924772)) (node (lf 6510305311) (lf 846764700271607820) (lf 6510305311) (lf 6510305311)) (node (lf 3178833) (lf 936853181466918968) (lf 3178833) (lf 3178833))) (node (node (lf 50031738740763) (lf 963857188119035934) (lf 50031738740763) (lf 50031738740763)) (node (lf 104466222547104) (lf 119855224160346) (lf 104466222547104) (lf 104466222547104)) (node (lf 1049465172316979368) (lf 7969840194643703595022) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 9060483100)) (node (node (lf 125905692565667) (lf 1035922480751755308) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980291) (lf 1130517865746268182) (lf 13758980291) (lf 13758980291)) (node (lf 811059) (lf 846759197344727062) (lf 811059) (lf 811059)) (lf 1026922978548154426))) (node (node (node (lf 1812045835) (lf 1026915279751708700) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349391) (lf 117656066375734) (lf 26941189349391) (lf 26941189349391)) (node (lf 5973401671) (lf 1130517868296405052) (lf 5973401671) (lf 5973401671)) (node (lf 3309861) (lf 972885282389688388) (lf 3309861) (lf 3309861))) (node (node (lf 10403094675) (lf 126450683084828) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 112158508318796) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523472927) (lf 990895281510252556) (lf 8523472927) (lf 8523472927)) (node (lf 3424615) (lf 990899682912272446) (lf 3424615) (lf 3424615))) (node (node (lf 33537051025421) (lf 7527055302971760164908) (lf 33537051025421) (lf 33537051025421)) (node (lf 117111747322053) (lf 8456732784) (lf 117111747322053) (lf 117111747322053)) (node (lf 2056431) (lf 792721505279934484) (lf 2056431) (lf 2056431)) (lf 918828887084204037)) (node (node (lf 8486285992611741450374) (lf 837765193437495342) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301325) (lf 138003474497562) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523800679) (lf 87971265445914) (lf 8523800679) (lf 8523800679)) (lf 119855693643854))))) (node (node (node (node (node (lf 155659) (lf 8926494798) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 837765195719196718) (lf 2751782949) (lf 2751782949)) (node (lf 8117504253868195217548) (lf 15235022904) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986667575) (lf 120957017735194) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403029131) (lf 837765192095219740) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 119855223881782) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804250415303) (lf 138003474776124) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260711) (lf 120959567921222) (lf 3260711) (lf 3260711))) (node (node (lf 14161207443) (lf 125352782102556) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 116554675683406) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 811075) (lf 7674728317161321299980) (lf 811075) (lf 811075)) (node (lf 3309929) (lf 990910678028714046) (lf 3309929) (lf 3309929))) (node (node (lf 1302559) (lf 8412499018511429255212) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 1022399588180606988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056395) (lf 891800697082265620) (lf 2056395) (lf 2056395)) (lf 1026915281966759980))) (node (node (node (lf 1597587) (lf 117656804900950) (lf 1597587) (lf 1597587)) (node (lf 1044931881915957412) (lf 8412670156396781273134) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62128917192721) (lf 124805710282790) (lf 62128917192721) (lf 62128917192721)) (node (lf 1711436586065690684) (lf 990900780007997466) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 112709673787531) (lf 8321941532) (lf 112709673787531) (lf 112709673787531)) (node (lf 62125695688749) (lf 918836587021303866) (lf 62125695688749) (lf 62125695688749)) (node (lf 12691760790363645214744) (lf 124809335324742) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211577) (lf 8560081975002093977638) (lf 3211577) (lf 3211577))) (node (node (lf 84023517546404981246148614) (lf 783713205037154334) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685107373) (lf 126451354222670) (lf 12685107373) (lf 12685107373)) (node (lf 1044961022799544484) (lf 6125012664882062114830) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3449251)) (node (node (lf 105014166282383) (lf 7822338316140471222316) (lf 105014166282383) (lf 105014166282383)) (node (lf 1035945575395639430) (lf 1022408384407977998) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906480301) (lf 990896381558767636) (lf 15906480301) (lf 15906480301)) (lf 954858787440328750))) (node (node (node (lf 1171591) (lf 125353252077668) (lf 1171591) (lf 1171591)) (node (lf 26941055131661) (lf 95665834033198) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 1022424879364341808) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 1044926383753330726) (lf 3178765) (lf 3178765))) (node (node (lf 711647915559436422) (lf 112158642372636) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3959840803) (lf 981886980865081402) (lf 3959840803) (lf 3959840803)) (node (lf 1126020867820175514) (lf 7674512144379207122956) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3342661) (lf 7010609521500759752752) (lf 3342661) (lf 3342661))) (node (node (lf 10268893333) (lf 963857187447881758) (lf 10268893333) (lf 10268893333)) (node (lf 12819226783) (lf 117655261151318) (lf 12819226783) (lf 12819226783)) (node (lf 62129454243941) (lf 1044923084010487822) (lf 62129454243941) (lf 62129454243941)) (lf 94560953008133)) (node (node (lf 11208532131) (lf 8412697176895033917484) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 1022431474555158548) (lf 14027399365) (lf 14027399365)) (node (lf 62129454063665) (lf 855771900197453846) (lf 62129454063665) (lf 62129454063665)) (lf 8926494774))) (node (node (node (lf 1384581) (lf 981871586225405980) (lf 1384581) (lf 1384581)) (node (lf 103915460010125) (lf 6443089974) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330785941) (lf 855787289937690684) (lf 121510330785941) (lf 121510330785941)) (node (lf 3211543) (lf 936852087324147772) (lf 3211543) (lf 3211543))) (node (node (lf 11879456909) (lf 1026938369496236060) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930791) (lf 8412670172889455689804) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510207007) (lf 120957017620492) (lf 6510207007) (lf 6510207007)) (node (lf 3211609) (lf 1044949469739221048) (lf 3211609) (lf 3211609))) (node (node (lf 120409073901723) (lf 1026907583170740254) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161600707) (lf 126452159529056) (lf 14161600707) (lf 14161600707)) (node (lf 909411) (lf 990900779202691086) (lf 909411) (lf 909411)) (lf 86870478929950)) (node (node (lf 15369347237) (lf 918829986595913774) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 1022408385213284378) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 7674692293861860409366) (lf 2023603) (lf 2023603)) (lf 102263507894330)))) (node (node (node (node (lf 548899) (lf 116557293027412) (lf 548899) (lf 548899)) (node (lf 3288670245) (lf 7822338317239982850094) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898083468) (lf 124807724400708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023657) (lf 7010510430214329516058) (lf 2023657) (lf 2023657))) (node (node (lf 11476787339) (lf 963865983540641820) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 8322285622) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804116066455) (lf 1130517868430622782) (lf 135804116066455) (lf 135804116066455)) (node (lf 3457325) (lf 1044949473497514064) (lf 3457325) (lf 3457325))) (node (node (lf 1220629) (lf 8456732700) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 1026938369496236110) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 6936642382528994508814) (lf 1859779) (lf 1859779)) (node (lf 3285391) (lf 8560226106682844512324) (lf 3285391) (lf 3285391))) (node (node (lf 34636696870927) (lf 94563234922540) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630279) (lf 1022408384273760268) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 1044923084413141012) (lf 1941613) (lf 1941613)) (lf 94565516541957))) (node (node (node (lf 106501) (lf 119855693938778) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 981880382721572910) (lf 3959808043) (lf 3959808043)) (node (lf 14027423944) (lf 1022421580158320678) (lf 14027423944) (lf 14027423944)) (node (lf 3195139) (lf 90170691354660) (lf 3195139) (lf 3195139))) (node (node (lf 918813498284261508) (lf 963872580610506780) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 1035930175722340410) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441764505) (lf 124809335406672) (lf 119311441764505) (lf 119311441764505)) (node (lf 3359035) (lf 1044926379994841126) (lf 3359035) (lf 3359035))) (node (node (lf 711652314142883974) (lf 86868935229470) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638576148511) (lf 8456732750) (lf 34638576148511) (lf 34638576148511)) (node (lf 108203214782563847118798918) (lf 990876589946519566) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391869)) (node (node (lf 105014031999119) (lf 94566322126892) (lf 105014031999119) (lf 105014031999119)) (node (lf 5973286983) (lf 1022421578547707918) (lf 5973286983) (lf 5973286983)) (node (lf 8523751535) (lf 990906277163565076) (lf 8523751535) (lf 8523751535)) (lf 95666438127662))) (node (node (node (lf 204817) (lf 126452293746693) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651620) (lf 102259816349750) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134419) (lf 1130522265537675312) (lf 14430134419) (lf 14430134419)) (node (lf 3211535) (lf 891809493980594224) (lf 3211535) (lf 3211535))) (node (node (lf 1187857) (lf 6443089948) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 102262098362426) (lf 1466515) (lf 1466515)) (node (lf 14832845012) (lf 990874390789013516) (lf 14832845012) (lf 14832845012)) (node (lf 3260743) (lf 990896383437815856) (lf 3260743) (lf 3260743))) (node (node (lf 14563877013) (lf 86869740732446) (lf 14563877013) (lf 14563877013)) (node (lf 1564861) (lf 117656200904790) (lf 1564861) (lf 1564861)) (node (lf 13282128667113555558440) (lf 7010555459613533536270) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 8925921308)) (node (node (lf 1351717) (lf 1026915279752134700) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 1022401787874983958) (lf 15638077641) (lf 15638077641)) (node (lf 13577312604388730732592) (lf 972865490509299734) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 918836587491065914))) (node (node (node (lf 1646737) (lf 94561624227868) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486564) (lf 8456355894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510330671253) (lf 1022424880169648188) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326231) (lf 882809991307231294) (lf 3326231) (lf 3326231))) (node (node (lf 14027202705) (lf 117656200593436) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730988573316399126) (lf 954875279644983372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107619359) (lf 990883186882166796) (lf 6107619359) (lf 6107619359)) (node (lf 3318163) (lf 8560145037491505184828) (lf 3318163) (lf 3318163))) (node (node (lf 981871590588432522) (lf 1026907584915603486) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926090784102505085681668) (lf 8456732768) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133264657432618) (lf 7010438369321756573716) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 86870479208478)) (node (node (lf 88858040197222780681601030) (lf 95663954509870) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124497688531386380) (lf 1022424877887946778) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859795) (lf 8560145016600784257046) (lf 1859795) (lf 1859795)) (lf 112159112429644)))) (node (node (node (node (lf 1335429) (lf 116556554731525) (lf 1335429) (lf 1335429)) (node (lf 7046832169) (lf 963865983540903982) (lf 7046832169) (lf 7046832169)) (node (lf 5302181903) (lf 118757994029144) (lf 5302181903) (lf 5302181903)) (node (lf 1024123) (lf 846761396367982618) (lf 1024123) (lf 1024123))) (node (node (lf 7453250302387237781643) (lf 95665967710236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 8322416694) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076770979996205891734) (lf 1022425980218163268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522863) (lf 747687701855387684) (lf 3522863) (lf 3522863))) (node (node (lf 10182981046451145187332) (lf 774706005648179230) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9224227823600260169882) (lf 117656200593486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 720658413281001486) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457393) (lf 990910679236673616) (lf 3457393) (lf 3457393))) (node (node (lf 2080563215) (lf 94566456148012) (lf 2080563215) (lf 2080563215)) (node (lf 98531217821732469624815622) (lf 1022420478901846028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194605) (lf 6936768486617095995412) (lf 7584194605) (lf 7584194605)) (lf 94566456066053))) (node (node (node (lf 1155205) (lf 8322285573) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 1026916379263762478) (lf 11611234443) (lf 11611234443)) (node (lf 14027391120) (lf 1022435873809694758) (lf 14027391120) (lf 14027391120)) (node (lf 3547567) (lf 120957286219812) (lf 3547567) (lf 3547567))) (node (node (lf 81604190059559036492267526) (lf 102262903357468) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524526737) (lf 8043735281518988918842) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564368537) (lf 720654015100207116) (lf 14564368537) (lf 14564368537)) (node (lf 3522875) (lf 990895283255083046) (lf 3522875) (lf 3522875))) (node (node (lf 963857191810515078) (lf 837756400431480862) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 69823216705567) (lf 116555749523540) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407277777063) (lf 792721504877281294) (lf 131407277777063) (lf 131407277777063)) (lf 3506557)) (node (node (lf 855771900802187406) (lf 8412670155297269645356) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 7047028805) (lf 1022401787740766228) (lf 7047028805) (lf 7047028805)) (node (lf 7449927759) (lf 7010456384819777716246) (lf 7449927759) (lf 7449927759)) (lf 102258474139655))) (node (node (node (lf 598057) (lf 9060712560) (lf 598057) (lf 598057)) (node (lf 97318390292645) (lf 102262098051126) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 103360737280056) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326223) (lf 1044931881311469616) (lf 3326223) (lf 3326223))) (node (node (lf 3288473613) (lf 8322138140) (lf 3288473613) (lf 3288473613)) (node (lf 12685041813) (lf 1026922978078392378) (lf 12685041813) (lf 12685041813)) (node (lf 6510305367) (lf 747685508469276684) (lf 6510305367) (lf 6510305367)) (node (lf 3457357) (lf 855787287454646328) (lf 3457357) (lf 3457357))) (node (node (lf 32437673631771) (lf 954849989938020382) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548465) (lf 1026940569324912730) (lf 1548465) (lf 1548465)) (node (lf 15638257833) (lf 936826793187803150) (lf 15638257833) (lf 15638257833)) (lf 116557158711324)) (node (node (lf 95119098552483) (lf 1026915280557473836) (lf 95119098552483) (lf 95119098552483)) (node (lf 6107553867) (lf 1130506870629826582) (lf 6107553867) (lf 6107553867)) (node (lf 958515) (lf 7674593214670058078230) (lf 958515) (lf 958515)) (lf 102261024309253))) (node (node (node (lf 7379454317793767374980) (lf 963864884028997660) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 981902372551442486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990909030104334484) (lf 1130512370738184252) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3178789) (lf 120959031050302) (lf 3178789) (lf 3178789))) (node (node (lf 1812111379) (lf 119855089664028) (lf 1812111379) (lf 1812111379)) (node (lf 171527639466008) (lf 963882478899740748) (lf 171527639466008) (lf 171527639466008)) (node (lf 8523538511) (lf 855760899175546892) (lf 8523538511) (lf 8523538511)) (node (lf 3424613) (lf 990906279847919676) (lf 3424613) (lf 3424613))) (node (node (lf 8043618172539877081226) (lf 86869875327006) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111747289283) (lf 125352782299236) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941707) (lf 990876590349172756) (lf 1941707) (lf 1941707)) (lf 94566925910060)) (node (node (lf 127005338443943) (lf 95665833558062) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510062301381) (lf 1022435873004388378) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389566565) (lf 990910675344359446) (lf 8389566565) (lf 8389566565)) (lf 116557158711374)))) (node (node (node (node (lf 1204363) (lf 1035945568885194757) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 1035923578652573742) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434573) (lf 16846127264) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056379) (lf 7674701303260138422298) (lf 2056379) (lf 2056379))) (node (node (lf 80999653353768227677749252) (lf 117653515976732) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651726) (lf 7822338323837052616762) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287348821) (lf 138003474841668) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408183) (lf 792724797640802342) (lf 3408183) (lf 3408183))) (node (node (lf 1237015) (lf 783713201815928862) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 119855223881806) (lf 68723570860061) (lf 68723570860061)) (node (lf 128108474179749) (lf 7674521152677973508110) (lf 128108474179749) (lf 128108474179749)) (lf 3391859)) (node (node (lf 88521357615247) (lf 8412553061706957799468) (lf 88521357615247) (lf 88521357615247)) (node (lf 963880284776317062) (lf 124809334849548) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389500973) (lf 7010609506107596963860) (lf 8389500973) (lf 8389500973)) (lf 837765197128482862))) (node (node (node (lf 122887) (lf 8456503303) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 1026916380874407982) (lf 12550758563) (lf 12550758563)) (node (lf 6107603027) (lf 1022420481317765168) (lf 6107603027) (lf 6107603027)) (node (lf 3227913) (lf 855775199403425830) (lf 3227913) (lf 3227913))) (node (node (lf 87420906365067) (lf 963882476215304220) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879686289) (lf 963872581281824826) (lf 11879686289) (lf 11879686289)) (node (lf 121510733439131) (lf 6051198665889813790732) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178821) (lf 990906278371524646) (lf 3178821) (lf 3178821))) (node (node (lf 5972893719) (lf 918821191845249054) (lf 5972893719) (lf 5972893719)) (node (lf 69823216607263) (lf 981902372954128470) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076870068535266394278) (lf 882793497424855054) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408255)) (node (node (lf 10805829777) (lf 8412679162496524402732) (lf 10805829777) (lf 10805829777)) (node (lf 13490512069) (lf 1130506870495608852) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 747685509140365334) (lf 7449731119) (lf 7449731119)) (lf 8926265398))) (node (node (node (lf 1384583) (lf 783713199668314140) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 963882476215304246) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486509076) (lf 138002668585016) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3277077) (lf 118757993939000) (lf 3277077) (lf 3277077))) (node (node (lf 10805715087) (lf 116555749425180) (lf 10805715087) (lf 10805715087)) (node (lf 12617924756) (lf 102263038115898) (lf 12617924756) (lf 12617924756)) (node (lf 6510272591) (lf 855771899526365196) (lf 6510272591) (lf 6510272591)) (node (lf 3244369) (lf 120959030247480) (lf 3244369) (lf 3244369))) (node (node (lf 102815008776339) (lf 963857190132301854) (lf 102815008776339) (lf 102815008776339)) (node (lf 4765294659) (lf 125351842578528) (lf 4765294659) (lf 4765294659)) (node (lf 909421) (lf 990895281644470286) (lf 909421) (lf 909421)) (lf 126450682527749)) (node (node (lf 15369281699) (lf 94566322405420) (lf 15369281699) (lf 15369281699)) (node (lf 14698520779) (lf 1022435872735952918) (lf 14698520779) (lf 14698520779)) (node (lf 111830139851395718072385586) (lf 855766396733685782) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 102263507779642))) (node (node (node (lf 2885787659) (lf 94565516541980) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994343) (lf 117656200593462) (lf 34637904994343) (lf 34637904994343)) (node (lf 5973401623) (lf 972880880249536572) (lf 5973401623) (lf 5973401623)) (node (lf 3326245) (lf 120959433703492) (lf 3326245) (lf 3326245))) (node (node (lf 12013707411) (lf 7516979228) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 112158642536524) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288977) (lf 7674701295563557027852) (lf 6510288977) (lf 6510288977)) (node (lf 3457383) (lf 990900782423916606) (lf 3457383) (lf 3457383))) (node (node (lf 33537050976269) (lf 7822203208151649861676) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907840344261) (lf 124805710831654) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958091) (lf 87970862792724) (lf 1958091) (lf 1958091)) (lf 918828890909671468)) (node (node (lf 1035920284480454790) (lf 7822257252446690033710) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306960629957) (lf 1044959918455324698) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523800663) (lf 846764701211131930) (lf 8523800663) (lf 8523800663)) (lf 8926265422))))) (node (node (node (node (node (lf 286731) (lf 8926511182) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 837765196524503086) (lf 3288670247) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 103364831240252) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023655) (lf 1044923084815794202) (lf 2023655) (lf 2023655))) (node (node (lf 11476770955) (lf 918829986595848220) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 125351037239350) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441649815) (lf 1044938474623098940) (lf 119311441649815) (lf 119311441649815)) (node (lf 3309863) (lf 1044943975939375174) (lf 3309863) (lf 3309863))) (node (node (lf 12013756563) (lf 126452293746716) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 116556688949326) (lf 103916399648923) (lf 103916399648923)) (node (lf 811043) (lf 8560172032700990390284) (lf 811043) (lf 811043)) (node (lf 3342697) (lf 1044956072580546622) (lf 3342697) (lf 3342697))) (node (node (lf 17044242358287) (lf 783720901484331052) (lf 17044242358287) (lf 17044242358287)) (node (lf 8412670170696942895236) (lf 1022401787203895308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056363) (lf 936836693356052500) (lf 2056363) (lf 2056363)) (lf 1026915282100977708))) (node (node (node (lf 1597603) (lf 119855693693018) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 8043744282121173909550) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 846767996055027750) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 14020088513050675347516) (lf 990906277566218266) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 112711552835723) (lf 8456159260) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695688745) (lf 963872580610670650) (lf 62125695688745) (lf 62125695688745)) (node (lf 12691792317210438467608) (lf 1044959921408114758) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227961) (lf 846767993437749286) (lf 3227961) (lf 3227961))) (node (node (lf 84023517546408279848181766) (lf 837756396002263070) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548461) (lf 126452293746766) (lf 1548461) (lf 1548461)) (node (lf 1062975421309026468) (lf 6493947546356924235790) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3187075)) (node (node (lf 87421577519247) (lf 918828889500385324) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646665) (lf 1022413881966198798) (lf 1646665) (lf 1646665)) (node (lf 130307430383788) (lf 8560145015501272629268) (lf 130307430383788) (lf 130307430383788)) (lf 1026916381612605486))) (node (node (node (lf 1237127) (lf 125353386295396) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 95665968250926) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1022425978875985968) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 96767761121328) (lf 3195149) (lf 3195149))) (node (node (lf 783705509597364358) (lf 116553870327836) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959840787) (lf 981886981804605498) (lf 3959840787) (lf 3959840787)) (node (lf 9224362949183415074970) (lf 990873291277369356) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162439) (lf 7674692308155511570480) (lf 3162439) (lf 3162439))) (node (node (lf 10805780631) (lf 981871586225799198) (lf 10805780631) (lf 10805780631)) (node (lf 105015911243935) (lf 117656066457686) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273498665) (lf 6936723447322287325198) (lf 57731273498665) (lf 57731273498665)) (lf 95666437472284)) (node (node (lf 11476967587) (lf 981879284283686956) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 1130522263658627092) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488510992464) (lf 882793497961725974) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 8926511158))) (node (node (node (lf 1646725) (lf 86867861291036) (lf 1646725) (lf 1646725)) (node (lf 130303739076749) (lf 125351037091894) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237829) (lf 1022421581634715708) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227927) (lf 972880884343177276) (lf 3227927) (lf 3227927))) (node (node (lf 14026940557) (lf 1035945568885194780) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930775) (lf 8486457149184428113996) (lf 34638441930775) (lf 34638441930775)) (node (lf 8523620383) (lf 1044923083876270092) (lf 8523620383) (lf 8523620383)) (node (lf 3227993) (lf 7305766440476973973564) (lf 3227993) (lf 3227993))) (node (node (lf 120409073868947) (lf 86868935573534) (lf 120409073868947) (lf 120409073868947)) (node (lf 8338874188302428700867) (lf 126452293746784) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909355) (lf 990906276760911886) (lf 909355) (lf 909355)) (lf 963857190736281630)) (node (node (lf 8412490009117514285188) (lf 95662746550318) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388872717) (lf 846761398985261082) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056419) (lf 990895282181341206) (lf 2056419) (lf 2056419)) (lf 102263037575175)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026937272199315540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 918829987938271278) (lf 3825541157) (lf 3825541157)) (node (lf 5436465223) (lf 124807858618438) (lf 5436465223) (lf 5436465223)) (node (lf 2023641) (lf 990883187821690906) (lf 2023641) (lf 2023641))) (node (node (lf 13624270987) (lf 981880382318559260) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 8456503350) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108004270019068102) (lf 1130522266477199422) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3506477) (lf 120960775880792) (lf 3506477) (lf 3506477))) (node (node (lf 10182728842672787832836) (lf 6862963501421172195358) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150620029082) (lf 1035945568885194830) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 7010429358823966933006) (lf 1859747) (lf 1859747)) (node (lf 3375473) (lf 8560262135479863541828) (lf 3375473) (lf 3375473))) (node (node (lf 2080595983) (lf 94564442882092) (lf 2080595983) (lf 2080595983)) (node (lf 56630687948871) (lf 1022413881831981068) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194661) (lf 7231862348601457147924) (lf 7584194661) (lf 7584194661)) (lf 94566926385196))) (node (node (node (lf 172037) (lf 126450683084805) (lf 172037) (lf 172037)) (node (lf 11745468587) (lf 8412697177994545545262) (lf 11745468587) (lf 11745468587)) (node (lf 114912656949392) (lf 1022424878693253158) (lf 114912656949392) (lf 114912656949392)) (node (lf 3326211) (lf 855774099891798052) (lf 3326211) (lf 3326211))) (node (node (lf 918828891447050372) (lf 981886979388424220) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11216124826914660876304) (lf 102262098214970) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564384969) (lf 1044959922079203408) (lf 14564384969) (lf 14564384969)) (node (lf 3391803) (lf 7010609516003201613862) (lf 3391803) (lf 3391803))) (node (node (lf 7895918115861830975622) (lf 86869874753566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 69823216705591) (lf 981901275321548884) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 8559982882616152113166) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3416479)) (node (node (lf 7010483411371519295630) (lf 94566456344620) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7047028807) (lf 1022424877082640398) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 720660612841160726) (lf 7584211023) (lf 7584211023)) (lf 95665967710215))) (node (node (node (lf 335889) (lf 126452897923174) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651596) (lf 963872580610506806) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698569923) (lf 124809335144496) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 936845490254381104) (lf 3244303) (lf 3244303))) (node (node (lf 1140973581) (lf 125351037091868) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 102262903668794) (lf 12550824099) (lf 12550824099)) (node (lf 14832845004) (lf 720660612170072076) (lf 14832845004) (lf 14832845004)) (node (lf 3293511) (lf 8560145030894435418160) (lf 3293511) (lf 3293511))) (node (node (lf 14563942553) (lf 86869874950174) (lf 14563942553) (lf 14563942553)) (node (lf 1564849) (lf 119854284406874) (lf 1564849) (lf 1564849)) (node (lf 13282160193960214593576) (lf 7674638246268285353998) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 102263507337244)) (node (node (lf 10773096719422698307588) (lf 94565516967980) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638143177) (lf 124805308399638) (lf 15638143177) (lf 15638143177)) (node (lf 974965) (lf 120957017702422) (lf 974965) (lf 974965)) (lf 102259816349701))) (node (node (node (lf 1384601) (lf 918828887084204060) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 981901273039798326) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 990910679573217476) (lf 1130511271226540092) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3375389) (lf 891817190561988670) (lf 3375389) (lf 3375389))) (node (node (lf 7674638256168252850316) (lf 119853210615836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1405154423445192728) (lf 8043744298613848326220) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8523571279) (lf 7010555458514021908492) (lf 8523571279) (lf 8523571279)) (node (lf 3490145) (lf 7969876248729490063420) (lf 3490145) (lf 3490145))) (node (node (lf 981886983952621714) (lf 1035914784170360862) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 97926681079912863791333380) (lf 1035953266943115364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958125) (lf 990874391325884436) (lf 1958125) (lf 1958125)) (lf 86870479323166)) (node (node (lf 88859811084653856798556166) (lf 1026916379263418414) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124496039062568972) (lf 1022425977399590938) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859763) (lf 990900779739562006) (lf 1859763) (lf 1859763)) (lf 112158508154885)))) (node (node (node (node (lf 1138823) (lf 116557159055444) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 981880382318821422) (lf 7046897705) (lf 7046897705)) (node (lf 100949364581849158054887438) (lf 124809066578008) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1040507) (lf 120956614279194) (lf 1040507) (lf 1040507))) (node (node (lf 1155085) (lf 102258474139676) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 8456634422) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1108004270018969750) (lf 1022431477776384068) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211569) (lf 7010510435711887654948) (lf 3211569) (lf 3211569))) (node (node (lf 14295408787) (lf 774706005782396958) (lf 14295408787) (lf 14295408787)) (node (lf 1548349) (lf 119853210615886) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 6124994650483552600078) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3482023) (lf 8560262142076933308496) (lf 3482023) (lf 3482023))) (node (node (lf 4228112407) (lf 837764093925867564) (lf 4228112407) (lf 4228112407)) (node (lf 118210990497987) (lf 1022424876948422668) (lf 118210990497987) (lf 118210990497987)) (node (lf 8389501029) (lf 7010555462912068419604) (lf 8389501029) (lf 8389501029)) (lf 94566926499884))) (node (node (node (lf 1220741) (lf 8926494816) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 95665028595758) (lf 11745452195) (lf 11745452195)) (node (lf 114912656949392) (lf 124809335062566) (lf 114912656949392) (lf 114912656949392)) (node (lf 3383707) (lf 1044925284241702948) (lf 3383707) (lf 3383707))) (node (node (lf 81605370651179753903570950) (lf 102263037575196) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879702697) (lf 954865382027067450) (lf 11879702697) (lf 11879702697)) (node (lf 977398781112287384) (lf 7010402336126691033100) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3277119) (lf 8560136018197622521894) (lf 3277119) (lf 3277119))) (node (node (lf 1253401) (lf 837756400565698590) (lf 1253401) (lf 1253401)) (node (lf 34638307647519) (lf 116556554829908) (lf 34638307647519) (lf 34638307647519)) (node (lf 135805324288199) (lf 87970460139534) (lf 135805324288199) (lf 135805324288199)) (lf 3539325)) (node (node (lf 855771900802154638) (lf 954857686519414828) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 5973352521) (lf 124805308383252) (lf 5973352521) (lf 5973352521)) (node (lf 7449927727) (lf 7674539171474529533974) (lf 7449927727) (lf 7449927727)) (lf 112159112134710))) (node (node (node (lf 79791760605869320014184452) (lf 8926511216) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 102262903357494) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544182333624451366932) (lf 124807186710584) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3178773) (lf 103364830920760) (lf 3178773) (lf 3178773))) (node (node (lf 5435957261) (lf 8456355868) (lf 5435957261) (lf 5435957261)) (node (lf 12013838485) (lf 1035930177333149754) (lf 12013838485) (lf 12013838485)) (node (lf 6510305359) (lf 792721504743063564) (lf 6510305359) (lf 6510305359)) (node (lf 3490125) (lf 936852081955274808) (lf 3490125) (lf 3490125))) (node (node (lf 50029859676187) (lf 954849990877544478) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548449) (lf 119855089844314) (lf 1548449) (lf 1548449)) (node (lf 15638241481) (lf 7010609502809062080526) (lf 15638241481) (lf 15638241481)) (lf 117656804573212)) (node (node (lf 11342749859) (lf 1026915281362780204) (lf 11342749859) (lf 11342749859)) (node (lf 6107521091) (lf 1022424877619511318) (lf 6107521091) (lf 6107521091)) (node (lf 974947) (lf 990883187553255446) (lf 974947) (lf 974947)) (lf 102263507648570))) (node (node (node (lf 1138699) (lf 981879282806915100) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 117654187327542) (lf 1433647) (lf 1433647)) (node (lf 990910679573102740) (lf 936852083230507068) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3195173) (lf 1044939577892864062) (lf 3195173) (lf 3195173))) (node (node (lf 1812127763) (lf 119855223881756) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 981896876469731404) (lf 1531963) (lf 1531963)) (node (lf 5839118367) (lf 120955674755084) (lf 5839118367) (lf 5839118367)) (node (lf 3457381) (lf 990910677894496316) (lf 3457381) (lf 3457381))) (node (node (lf 15944730714125) (lf 783720896786710572) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 126452293828710) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941675) (lf 738678309751390228) (lf 1941675) (lf 1941675)) (lf 837764092583575557)) (node (node (lf 127005338427555) (lf 95665967775790) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724033677) (lf 1130522264061280282) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566549) (lf 747685509408800794) (lf 8389566549) (lf 8389566549)) (lf 117656670355534)))) (node (node (node (node (lf 1335435) (lf 117656670568534) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 95665028448302) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192783) (lf 127558583844968) (lf 62128917192783) (lf 62128917192783)) (node (lf 1711436586065756268) (lf 990896381961420826) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 81000833945388945089052676) (lf 119852807667740) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715618958) (lf 7896125300132025040954) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12691792317210438565960) (lf 1022431477910601798) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3424567) (lf 6936768496512700645414) (lf 3424567) (lf 3424567))) (node (node (lf 47832447049751) (lf 783713203023888414) (lf 47832447049751) (lf 47832447049751)) (node (lf 68723570745373) (lf 7516979278) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307497435301) (lf 990874390923231246) (lf 130307497435301) (lf 130307497435301)) (lf 3424627)) (node (node (lf 105014166282395) (lf 837764096207568940) (lf 105014166282395) (lf 105014166282395)) (node (lf 1035937878814244998) (lf 138003474382860) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315497005) (lf 990895282047123476) (lf 7315497005) (lf 7315497005)) (lf 837765192095219719))) (node (node (node (lf 188423) (lf 9060728928) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 1026916381008625710) (lf 12550758539) (lf 12550758539)) (node (lf 6107619411) (lf 1130506872374657072) (lf 6107619411) (lf 6107619411)) (node (lf 3260681) (lf 936839992696242214) (lf 3260681) (lf 3260681))) (node (node (lf 96217938927759) (lf 112156629106716) (lf 96217938927759) (lf 96217938927759)) (node (lf 797232803100295312) (lf 963872582355566650) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510733373595) (lf 6493920523659648335884) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195205) (lf 855780690384846896) (lf 3195205) (lf 3195205))) (node (node (lf 3825410069) (lf 918821192918990878) (lf 3825410069) (lf 3825410069)) (node (lf 11732696719070564040734) (lf 981902374027870294) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9076843046387410583718) (lf 936836692953399310) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3441023)) (node (node (lf 88521290481808) (lf 963864886579478572) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027399367) (lf 1022424877485293588) (lf 14027399367) (lf 14027399367)) (node (lf 16040911023) (lf 792721505414152214) (lf 16040911023) (lf 16040911023)) (lf 126450682740743))) (node (node (node (lf 1646727) (lf 86865042718748) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 112158642372662) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237843) (lf 138003205521464) (lf 121510599237843) (lf 121510599237843)) (node (lf 3293461) (lf 14765260856) (lf 3293461) (lf 3293461))) (node (node (lf 11879456911) (lf 116556688949276) (lf 11879456911) (lf 11879456911)) (node (lf 11946721428) (lf 954875276826361932) (lf 11946721428) (lf 11946721428)) (node (lf 8523620439) (lf 882793497290637324) (lf 8523620439) (lf 8523620439)) (node (lf 3342673) (lf 936856480001851448) (lf 3342673) (lf 3342673))) (node (node (lf 120407194820755) (lf 981871586628550686) (lf 120407194820755) (lf 120407194820755)) (node (lf 13356277955) (lf 125352647884896) (lf 13356277955) (lf 13356277955)) (node (lf 893027) (lf 7674701296663068655630) (lf 893027) (lf 893027)) (lf 8321728517)) (node (node (lf 11611218085) (lf 94566456623148) (lf 11611218085) (lf 11611218085)) (node (lf 13758980235) (lf 124809334931478) (lf 13758980235) (lf 13758980235)) (node (lf 2056439) (lf 936831191234314262) (lf 2056439) (lf 2056439)) (lf 102262903357445))) (node (node (node (lf 5033271307) (lf 94566321848348) (lf 5033271307) (lf 5033271307)) (node (lf 26941189316623) (lf 119853210615862) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106488855) (lf 1130522266342981692) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162407) (lf 1044942876427747396) (lf 3162407) (lf 3162407))) (node (node (lf 14161191059) (lf 8322285596) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 1026932873548824652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556769360) (lf 7969849200743446724620) (lf 193520556769360) (lf 193520556769360)) (node (lf 3539303) (lf 7969930293024530235454) (lf 3539303) (lf 3539303))) (node (node (lf 1279055281468424212) (lf 7895990184446622285868) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 125908377215173) (lf 138001326563388) (lf 125908377215173) (lf 125908377215173)) (node (lf 1958059) (lf 846764700808478740) (lf 1958059) (lf 1958059)) (lf 94566926106668)) (node (node (lf 1035923583082487942) (lf 8043618181331607306286) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121509793800333) (lf 124805576917028) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800631) (lf 855771900465889306) (lf 8523800631) (lf 8523800631)) (lf 9060483150))))))
set_option maxRecDepth 524288 in
private def p25571 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe8e02583a283ff01240ff41e78072079a262c61b0989130e30d84c2862b187418a44c98c361322260c61b0981131e30d84c6815f00d405740ad806a02b20e5c50f03950d9e2868366823700dc08d40c7808a031a065c045019515062858540825f011c0974131808e04c209ac047026904ce02381328193011406440c3808a030a062c045018902c601a80b0825b011c09645238a12148a292c5090a4914fe285853e8a7b142c29e453b8a1614ea1c2c03b07090e0e01d8382871300ec1c4438780760e1a1c5c03b07150c3630e830c861f187418743118c3a0c42189c61d0625149e2848526a01301148044f1d8c363c727dac61b1f6907ee02481fa8c5718ac007501381860234047858aa0230e8428683650be5403e2c1823f047a17cc226c44b089a00a2806c5830b0202547cc500981c24022805c363073d402604780c4a00f401c0258490a00b401427184df1625401659084f5168d2c6e58d90049cfb39f42898e34a00f1824248849306ca0e7a58dc4e309b22c6a802cb2109de2d42801c3c1078e0d9a800c4b109293ffe22185f28c4f18543134ffd86660cac3e34fed8eea1dc419587788a5f140c2db86030a5d1e2e3c587750ee21de428185b70c0607ac1168fec8a5f07ac29745d98c2a17627fdc13f1ee93fe62fa85970c431854310468d8e2e1a327fbc17717c53fd601b80391e613df66fc8d7b02ee335a311c6150c45336e6fb8cd502ee35e22ecc6211efa176236cc7170db11ab666d81771bf9189e31386ac9fe7120c2f94ff1806e00e416f4fef8c3208b419582fc9fdb14bc7e582fc9fd71a4c3594fe98956123a37bc7170ded3f9e2d9852c8c7b1c8c31e80569fcb10ac423c84700ad3efe02b8fbf039d3f8e37a87250e613f8624381b69fbf1b8c331c7270cc51c76397871d0bb9196639486588ca71a6c37686529fbb03cc0914fd79fae3f6e7ed84d509ae136458a4fdb9fb62c8c2748b489fb713ac2778b0a9faf186c7eb8b531fb32c5c27a8b3c9faf186c5848fd59686137458e4b0989be138c5844fd3829204b27e8cb6d1f9f2d442758b469f9b0ce45034fc394ae3f0c54c469f8e4a1a7a38fc7250e3e1772373c7230dcd192e393864a9f971bf43594fc986562a62323c7290c8d3f1e0a780e900e93f161978fc3866627d27e0c0eb00e93efe33b863a8d3b1abc34e463f8952015c31f86e8908f18f439186dc8cf31c8c33c4845908a211c03a4fbd81c201d20b8c4ab099905be0b8801d02dd0c06115831b06013eee1b2835f08dd3e0e07680748d6b1aec35a46fd8e2e1bf239cc619065e3e0a314c61905860cb417e45d98e721ab430b86290bb20bf27dccf390e553ede06f80c49f6b16042f684c69f670e3c2964fb18b3e026c79b4faf863e3baa7cfc3c900e93c761ee84430996131a385c61d0e160c4c78e82cf05a23e8278dc63f00ad1c2e30e8589047a08fc78d46a78e461a9a375c6eb0d571bb4355456d8e1615b2396c61d0be20b3c1688f9f099118c6318872c9f5b0e042014f358c3a05a41f18f350c3a08fc0b483128ddf01b403881be8c6718cc3774f7380ae3dcc17a4fab820204d27d4c445088e00a27cbc61d1f2d125e30e81651f29124624b85e309213e9e2dd86170bfe0ce43144fa58c2e17ec2d986288a63140c2984709843a086429141fb8a16143c0fd46378c6e1c242b64fa38ada1cac39d87088daf1b5c378868e9f430f8c7cfc3e100513e761ef83db00513e6e012816c8df71bec39f4f998a1a143c0144f9786860c527cac44909913e4e39986d58e2e1b527c8c595083a0f4c04d83ec9f1f17247c6c72d0e5e1c427c5cf1f0e1d3e262d68f878c2e18a234acf7d0e7118d631a86948df71c9437d4f85845a0a1a7bdcf7b050d3e0e16182fc9f0308b416183049eff164430fc6150c3d3df639d872a8d271c5c3494f7b8d261c5c3a04f7983f216fc0fe4f77809207e42df8f449eeb0bcc02b8f738d5218fe386863e9ee30d7c1cf4f6f8892130a7b6c0ff01fa17ca7b5c2c906193d8e2f285f1091d3a0e7b18e8307563a227b4cf691c8e085c72a4f69842608547304f679eca3a441dc8e889ecb0eec1db8e8c9ec70eb41db8e809e9f14e41e18f4e9ec307140f34f5980963d627afce6f075e39da7abc21b043209b273fcf571cfe0ec47464f5d8b42156a7adcc0f075630427acc36307393d5e1dc83b51cf13d3e0248f4e9eab08541088e2a9ea7084c1774f51845e16941ee858a9e9f07f401383a09e9b0efc21a4f4b80960f0c03a4f4984ca02aa7a3c0ab015a169413640ab806a02aa33bc7290ced3d1610c8049038a07f2363c7270d8d189e31b872b0c4d3d0e1e680748d631ac4313872b0c6e1ab438d82fd0ad21772358c55f0ac6177417e871f0e4a1ac27a0c16506863cca79fc069096d3cf630484af091d3cee0af816300513ce639d86ac964b2c945bb44338c2e0b0c2ff83051e4a18a2216c42d00da10ca79bc41b07a60fb279ac5f109913c6678c84c89e671874119832306213c8e2cf8f229e630b24170428f83660a3c0d845218a121482797c61b07ba131a796c617066a055418c822b06013cae1bb80289e530794793c5090702149a792c73d0d5f1cbc3574f238136094236dc64b0e4e1b6a592c4e316493c8616183029e3f1cec39c4f1d898e17c41894f1b898e3c6622784510051) (q (ReplayFast.packedGroup 6 0x43f61c890fb8da2195287cc23703ee16fc14c50f782d6418c06150f588d243aa879c0f3022543c62b7857d080d10362068575080943be20083f30b1543b6167823d062543ae0a5811aa19314cc1cf47af8aee1624204479f87864322336c6d10cd91e6e3d7879f065e1e6a7afcf5f0ce943a60768436a1cf0fec21b50e581ce10d2871c121001607b2870c3c307453ece1ee8fb2a1bf15bc2be8408a0fb169483e50dd80e6436e0358434a1b304047e950d788d242de7b6811aa15716448554f5f8c8607ba294c0e707ee10ba288c3a70a2214a473b8f5f07720ed485b8e70a1ab06546e250d38a3a0e1a857c1070be514462888e730a5242ba868c0f30221433e10c81f8a19b11ac08d50cb87ea10da864c539073d430624381309cdb03ec08d45298a2218447394511876639b41db8e71074e39d41fa85111a7603842184511876639b41db8e711cea0fd41dd8e77076639b41d68e6f06be0e9c1c2851d1c5e14441db8e7100aa0e7c21885290a72039c0768e3d19ba392c0e1827f2181431e07a81770221430612381ef21820742862c0850159430e048816ca183190c33a50bf85d2070c0f850b79cda0d7c85b8382a17b01e405b809f2177191c32650af9cee0ed48578e6ca17301a421a50b787ea39d285ac079017142ce234811aa163247c48e84e3124942be2338e748bb7020c06d80c48baf175c2ed90ad9f0e3c9679282fca1573e3c30f4f9f80763e7a5e0c02f00662f025c1c02f005a2e0a513c4d9144d42a62ae8f86a14f3f8c28a50a589fa31ea851c0d11c9d428604080b68e0f034c69a454f8c761afc2a746fb8bf63e9437d8706a13f17942f88492a13b070c0e7509b863e42662ce8624a12f091c6bd509584660c4234ac6950c49116621d8458a127038c0585091828e04ca32cc6590cc9423e042816ca11b0c7c845c5f7202d422678d86e90949421e2cd8624a10b04040974aa3955e106c551504986464122841c5f70c4542062b18302a0ff08bc14e507d845e162a4d3c59b134d41ee2cb859d13a9403e164900f1ed541e618385f28d4f1a6435382f4a0ef403c18950758c1617ca57cc59b15f1418e1a09062a0e70514096507183ca148a4d3c59d134d41be37d852ea0db140c301871ea0d708fc188506986ae3862833c3fd0b1541960f28526a0c708e480e46418c821caa830c58904e1417e16182fea0bb0524099505b81c6101a82cc06b00de06fa82bc06d070941561ba846ea0a701a421b505182aa0bfa825c2c905b924b6496904b1515413e0a3812ca09b07942d18526a0971394534504984660c32423c2c90be510a64238428a08f165c822c5f50c3d410e04680caa08308cc80e503f810e02aa81ec1d904d940ee303903aa03b0c847b546dd8682407235dc6bb0db940ee2a88708a0671cf4318861e8e1314ec29f856f0b7e1c2481981f8a073110c23750378d2a188281ac5bf0a7540ce0e28522a0630d7c1ce502f8c4240b67dc82fea05711042375029843a07e2813c1c903f140962fb8f46a047110c1bd84cb08dd0df62d0837d0a41408604580c2a03f0a7414f823703f91a6e34d863aa03b08e4186501b8116032a80cc1e505b5405e2ce8620a027110c265838108dd4006316864c824b04947ffc6630c5d3eb62d08fac9f6f022c7db4fed811603127f3c10102d53f7615c82b700e93ece2658f81888613027a3c59b0c3d3c862d083810a41032607080c89e3303ac0df478b84263dd239dc2230ab50aee15e82bb00e91cbe080812c855f18ec34d82ae8e5311242604727845a0c12392c0df01911c8e7f6878a8d6318543584721808a404a38dc61b1e311c5e01a8f468c0318047d94433865e10ca38ac61b1ffd1c3601f8fdc8e0f140c7f347058c124002180c61906011c0e1958f808a2b140428a410f805e043a296c5030a59074601881d083a700c40e941cf8062073a1b9c03306e50dbe019836e86db00cc1b6437180660dc2050c02d01410276016809c813f00b404f4125807e0492091c03f0245049e01f8126824300fc0904113805e044a05ac03d016902e601e80b8816f00f405b40bb807a02ea0f7c04103dd07c602081f083db01040f64115805e0452088c02f02211bce30c8f208727010c1c9439580860e521c8c043072119c639786708de31cbc37946418e761902342c70d0d09194638686508d9b1c3436646cb8e461c0a360c7230d811a0e39186828ccf1c8c333465b8e46196a35dc7230d951a8635d86a08d231aec34846738de219ca2b6c7170ad91bd638b87148dc31c9437046c58e4a1bd235cc6b90d891bb635c87068dbf1ae436f46d18d721b4235fc6ed0e091a6e376869a8d0f1bb4343467b8dda19ea316c7290c5919fe39486be8c571c9c31546438e4e19fa2eec7210bb9190638d85dc80af190c02b463b8c82015a31cc63b00ad18be31c8056801f18bc007462d8c5a003a17ec61905f90c1630c830485ff186417f43038c320c0a312c6150c49145e28085168a33140428c500b8096402a801c50d20053f4e0238fd29f6f01147db4f7784323dda7bcc0491ef11c2628487089ee3012c7b84fab808e3eaa7cac61b1f293dbe30d8f6e9ed718747b54f6184323d827a7c21d1e9d40560428f4883f301240fc41fd809207f2100c04904010e8602583a0874b012c1d2439f80960e7a1cec04b0739) (ReplayFast.packedGroup 6 0x46be0c691708dd33c6c37484a6a35b1b4402b51ab87ee02b28d4c0e10869469e07080c484eb104c05b426b84d615dc13a466d8cda0e528d2c14f22d1468e0ce85da8a7314e40fe519382ee464a8d0c3c9070d467e1e183a0a33b0ffc056519b81c602b28ccc0dd0189465e1af83bd070546561e384b6a32701ec04f51918242463e179918d8d5619aa842c19b2109462e1e0839ca313040409851878106036c056518589020e428c1c2211e95460607c8130a2ff110c261517d81f642ca8bdc013003201d2008c011002e01d28bcc3cb085f03ac2175177879a10da043c0870112162a254c4a90dd71bac17a51758a3a0e12869c3c921a545ce14280b4a2e3104405b516f830e4282088c02f022145b60d085daa19b03ec866486590c621942778868a2d7036c0555169806a038c03a5167879610da1b6c3a906ba0e441b6867f0d910a2e14582910b15459623f8122a2b7091c05042538412456a125c24b0ac6094a805c3c30a72402a8b1c6ab05dd42ce0a690b29e7f01b479f5137888212ac2395031811a0a2c0634f43877a40c237cc0ed1e851bc628b86f10df123ee47188fb119a0e3c89b516181163e6289bc90111f223ec89b86faa2534504894515f8b8a3042087c13f021d457609c80f30241456e17282ee82233c6c32e8110a2b3160c2f7827122560b728abc14501f2046a7dfc1c31f7d455623683ff0711450600b805901592c0e2f085ed091e2edc6088c0f182e450458151538106031a8a8d15118a6081c61c5151842a082c611514f982e13f4608514d8cd2048a627ccad0b8a313a581c40f08f62c0a8a5c1231fbe128235dc47b0d7545260678f1aa28f007405651458bc217b4285850d073e12528a1c50b0a1e07f28a0cc0d08aa305a89fc5090a1a119c1c3513d8d7e18ea89dc3f5078a0e12895c037225514a61e28528a2731424285805f00ba156a89bc8fb0a8a23f2873c0e721cd44d6073842ea26713d44a4513182c6057c7cc512f89f62c2a896c4f50ffd3f667ed8fd8a25703ec894c0851f31449e284850b00e201bc2ad50818e661cac37a8f392102171a892c3cd224703b421a512189d6136455e4abb9576137c56146bb876e13f420783910d76109a88fc56f0aee0a7288ec5a30a4143060a490c0a2370d7c1c35119891612342f9511781f20514098511581ca02aa74fc2851d3d08f6167823d0619282e210841f1415444e2d083770a4d09ce2d28272a22305a4835510f81ca03b4203505b81d6416a885c047008a06e2883c1650e5a41960b2904906291cb62f8872ca093162411e823f0e3541162ff8f86a0470f742604ff588e60ffc2384f29888217ca300c5030c0128be0c98d38944b051c097488b9116225250ac7330dea171a396c4c907c61cb2501c449091d22460ec885c9117222c44849ff892e05942c4831493fb059418747438d6a1d0c7c3498187ba3e524bfc0d5055a0274323869692fb0b347b682e092433e1c2b382fc91271544309488f8b5a164c21085c6911b150c15185c89117138c444488784da09cc15e80ac8617169479441d58b22411418581d50e920c74500486b8bca0b6a3a4c5910c490c2e2c8830b0e91217616482da8e9307542c88625063e260c16487488f4307942d1826c8e930b6c0f28a348e8f1bc4388437f9e3e3e1a0eac59116c607547a386250bea0dfc512888b16c625f44bd82c913f90dfe0ea8f470b9e13642c88625062e17d42108a150e8e25ec18f87490f3a1e84501897903ca168c171837f0a4d1d2618f831705920b6c3a48a2f130a3d0427389208e930b2418f850903ca260438a860909be25fa3a3c7470b2216b442e8f870e821bd42e385430c2618244464747862e1d1c449886b03ca168c293846d05c51d1e18b87490e8e223c449886b0886168c0f2906508e20dfe291837906fe046408b85591f3e0b6c15d82cb13f2028c01441d58b220754185c3170c490756185859116c607544fe897b11151c6634887188f4f1684201840b0a42039c2ac855700e907561858a150b22136444381d512f6187c4ff85f52026280a0eac7490e8e223c3d390230996110c78e8ff908de11c4435837501f6169408c82bb13f202a4053807500520754508c2cb05b527e613a827103b208d4014488793f2221c4bdc31d0c490c2e2c8830b0c491e9e4499013111d0c2e8838a150b220c5c508831f0c3e17d47fa82c905ba0b6c08c897b209213644bd82c922160c2c3d38985202626023d3c5a503ca077c3d38a2f204601d415d80a904e1442e1898233221541268248985202613644c04a11862e441c4438a1109b22172508c5ad14221d047c385ff1105284616482db05ba1d247fa861d0b2216b437a8a11208a224a886c5e30c25284608b850907023c842d081dd0a8618347ce85c70be61064232840292f728440f2897aa20f16445b186250c3e17d451282c9111625f618b831f203225f242ec2c906520c5c187888f02ca217419d8882942b441c442488d89be2232442c4df09c62852435c885063621aa885c97b1e3a2602884c38108e941c62d19070a01f187480751078b222d8c25586090c4a187c2fa8a250a12441c26c8a22a20f186c22485f30592222c18e89fc96c717dc30f4b25964a2d8a350c52f03d61bfc35082eca20b15548138540a2073db48755101826243fe08281030be5))) (q (q (ReplayFast.packedGroup 6 0x4aee27d8aaaa573073412852b7a1fe04d295ac44909924ad47b75219846e48627e5c7031f9614ba95ac3dd09a54ace2d69032a11708b484552b19e8a0a62955d2ab0e054abe11787a0a153495c29749ffa1b21262396c1650e5a27fa38ec6150e3a1c7c39e873121514ab6042919aa557054c26450ad866616ec11690aca553478c0b5508b8b7a0f4c31b430186360c0484552a78afe09c2854d0a90c3d4a961bb8366a5471cac78f8f3912414a862d98530a53f13ac4ad529d863a188a94dc58f0ad94a5e05f8296a52b14247b082da95f72bec590841d16d102be057921b0112131a945c1651edd44ce45f836b11f118a6115862886033ee4180512f85a617ca33ac4490c36124c0d4928b1f290b1e01c803705c104be0a2812e858b0b1c162862b0cea073a59ec4f9167915a630b8568962f2c5c27c9132962f44bc4ad45dd8b764a5a1bfc37f0e55175e82388f88ad315a42ee871f0d6a1cfc49045698ad2175a278d29509e213ec2798b1689e32d4c2788b22a53306dc0d9808b018d4a5e2dc8a18a52b25ac4af84ef12914a4e2778aaaa52301e406780a0a4d7478c935525ba3c6496a947c17d199d0e2e1e3838aa51b00ec01c8526a5173e84944c5810be51ac616185f70d613e861658fa0a50f47842f95285a0e22412358c43b0d6148660fb9218a507168420352818a260dba93fc17719c949f60b28310a4f727642a289da8a77181c29d52798bca184a93bc3d30ad91ac630286b0a4eb073412652738092012c2a0527183da1a14334526f85920c9480c445b805e00cc22d526d883a0fa2935d0af02d549a61f183e123c200a4933c1d905b5499605f80ee8b6b140c2da856ca4c711242f9526182a60c0a92cc5af24b1497e0428172a4bb0e1c20643e787ce36b292dd0af02e5496620e85c6823b047424c52578a8641c20e5c2cb039549566a281951ba1072e11881ca880b10341de8404a4a700e401a826a95ff0084012816a8b3f164c2c78afe82eb00940ba424f8136167c127525187a60fba6e3cd3d032a371a927cdcd032a3502926cd39032a370a925c17d1cd149266a181951b9d491e0ef82e2a48b37040ca8d36a48749040be8d69032a342a920ccb5032a332291fc1791bf548f611982c9064a0c4a91dc23906214126824872d062548e63048492a46f021c05647478e8e172291ac0e5016148ce2b7857d080548c61e38386a45f16c42e4522d8c0e14f2795c5a10a423cac2914f9b80423e6a915c347242940ee6fc817b19ad0e0e2a8903b0a4614941de835f0b420e0a89ec3b9227948a6376854ca44f012c1cd8028a44b15145bc5223812602142045221808e01140db521f9ec63f4c24c521da0921cb418a4f2b83ba3caa90dc085015d40f6118903ca43316fc14c888d0a79485e2a185c8a42b08e47b55213811a0c4a097c0f9025d4846099814505b9483e2cb85f50a2d48361ee84c49f4317c41668fa10991130e26184c508a20f8c01451f5889e0f8426041cb83b2072a314c6211f7218a2876d1f521d9481e1e1839ca3eb007c011816c910f007c11888868de3163c2a286f123e91a463488736a06f40dc7c351f58a8a14ba254c143095141de30e9076a067164481951af8b22481a8b1c20f22c5464609d9190a2b315c48ac51058bca4412808c04b20211d0e2ff8742884f0edc2135121877647d2839c0d3235d2aee8908aba8d4303e483946038c061a822ebc5650bad48261619208a08b16b482251ff875a47fa08ac13f02293f060238fc0a2e3034c8b8515b81aa456a8b2c13d22c944a601a9128a17b033c85e50cd829a43328bac3c922e914e610e8538a13b081484e50c987864322300c5b50c0142d606790b4a147034c851470781b21c1a4d3c591134d41ee2c8907a8e1b04e438647038c321c0a8b5c08322d5482e0a58e6ca063037c818511b877a446a8a9c0db22a544fe1e3913e9eef07147bb4f71877a3dc27b0c0391ec11d0e19787430e714826115832f05f940ce8199044a3c30b348f05207a06e4112902c1e5209a0ffc13951b9863a236a2aec55d0ac642b2522ca9515b20cac52244a3870646e41c3449f893e014c251520381ce02c2900c3bf074547fe23d840f072147f6305853ea3f714840f351f98416144c0e181d0a3ef104c0ca80ba884f13f42098426a3eb085c8f9c1430c7947c608d801d22f6077c05551ef81ca47128f6c0df204147ae36d8426a3d3039c1fd90c4a3cf15bc2bf826ca3cb182424c46f984461be28f1c0930122162a8d5c0e7235547861658028a3bf009c0f350cf838a433a7e0c1471f811a7616182ed0d3a0bf2423c61d108d0fa61e983e8a3bb3e342e551db877e0e7a14fc64b0cc602dc0028120852f0a7c2bf8296a3b3140c2d58636a3af08bc159911f04e1475639e86af20bd474e1ab82dca3a30b2419082dca37f46fc20151cf863622c2202c4050812168488d45198e661bdc28c51cd8a1a14241c351cb81ba3fb28e4c5e505b9471e07191c5810a02aa832c5f120c9470e1168432a38340145b651bf8b4a02ac206518587620d742079184a1a304e486851bda31a048289ed13d0a9942be08490aea37701e48dd4f278b423c9a8ddc0cf013d46e62d0852284b309642c551b7801a07428dac1c303d946ce01983b11e35004e00c8013029a0f2c03a51b1878201d28b8c08122e1) (ReplayFast.packedGroup 6 0xd3498493ab839a0b6a9a5d34b0a16143c13b8201185b07ac616534b8586142c2848b7116f24eac9a592eea757142c18e8906985b30b41a88c00a7530cac55681eb14114e9e9cb8880a74b0a9493d4a438a12142c5218a470a8a28fa9d1cb610a8a2daa9d0d3a1193d4e7e9cf8c0ea2771424286913aa74332bc2958c32a73f30042958c1e8a33165c2fa8519208d4e76285850d073d4e6e0ae81611f314e669cb89e111020c744d15397a72e2b7418f88b6a72f0c6c18c890ca72b1424287937ea7273fd41c253919712300c1238bfe9fef3fdc5db538f86d211ca1fbc3f707094e36285850d090e0e82912c46b27012dd69128b74a7170a9452453898b6216ac5215387864e079a593c5ab0b5e2c9a0fdc21d03f54e16284850b270701b4035855aa117142c286908aa4f71424285927aa7030f1c8e6537f843e079a627cc4f1965457e60f915f18054df62c085ed0a1215c428683c5078e10242388388a2c304048b0537b82aa242a807c3cb08690b1e163900e9f7b0f2c7de53798cd2049a9bbc5a30aa2148a9bac4492045479622491e4a6e73a142088e8a898747d479d84c2a30700e48c149fd859227f29b8d37109be13ac5a75371968a487e26c8b3e910f2dec5b484e31651076e2d181db110d20ce419921ea6d3011c0258498a43f487c9b4896709c6252a9b4d21f09ce13ec58f521f92e62dac2728b2a955f179490f4833955e0614419834326d120ce557816526e2442c883880309c620ca9b8c343155d4dbe7d38a8aa003400405b4aaf8d3e2b6a39fc2b304dd1a7e56684e3155d04762fd81eb1f4e0ce43a0873f0dfa1a7c08e92a0a6db12ac26948919f32186c2f9844f112200a29b5c4fd1ce14da656d897310b2215c88341f185d207c28d8c04b23614c76164931ca6cf3bac680817d1b494d960d490d88ac316742b04ef19de2367c22a8ef6850f16dc1435363863608ac19993618b7617529afc32f0d614d76061902120d54d6e1df83a09f733ee494e52878c3616041f19286a513186c94484c88ad310ec2fe8568a537140494d4fa38a02165c7d18ff89e4b1cac31245618456176437943f181ce45da1f5c3f10ac20faa2ecc6b50e6e18922eac5d926b61754792535b9f0e173c2ec5359865e41129abc5910c4124862ff89208a83150429e8363240d3fae34687330c490a1e1958fef03d63fac14353558442079a9a9c3e106cd4d460428028a4c7186c93141cf839e18829a7c1b3011606da7eacfdb1fa9073e7dc83028007083415686990cf218f400181cea69b3e34979534b9f723fe29a4c1cd2611422e1e1839e8483186484541c7838e09027f1c5971fc614529a3c58908054d160ac890aa687137446b51cb833a472a9a0c4e516394cfe509833714bd4cf619d89e4a677138c26f8aa692470ccc491533989c61364554533787ba3cec7ca5335867a0ce442f49938632264a999c5a50805247648e90631261116624e8458a66308ac379532f863610f2176c0e521890476176838d0239189e18e832f0c4d27f619089fc9f27163c1b58f9320494cb6280831b25ba1ccc7fc532b8a8a18027c9cf9324d94bc62a292f0a65317fc21e532786724aca5b1c59116c54c961ee84c8a647101c26953218086010495049fd868627f298fd15705c54c76190830ea63716bc2d88a20a633022c7f3531787820e8293ac08b02d52b5e304861295973c9c3469274955b2b2c56b84e315594c5622084ab09254c4e00f802302e53efe1028fbea1c7199c34190e2a62301e405a530f8be642bc25e8172a61b04cc096860921fd4c2e072840ca613483c7f1cfe3208d4b5e07981109ebf08147af52958bde4a5294ec5f725394a061da9280884f034c21351f781a647da839c08120e54b2e19392ca8e3b186c38e52a18bf64a822cfc5910b3d417e15992d68c4f189c82f52fda532037c0db45998b324bf2983c32d12494c161938e18a6070884171455f8b3a157a80cc327203142a637e90a8a603026c4d752ff83be09b297ec36b25f7106c1f452f98dea4bca97bc6f525e6235a97acfb91fdd4146161832d20a14bce2d7841f0b8d4bc62d585c68c6b135c46b42898c6a0a227f7c2c31fdd4bbe11682fca5db0d7c1c252eb883e172a974c4210b26172a973c5ad0b8d4b961a280c49ea3186c28585bf1ea14b8e19792b2a5c30acc96fc34506b5452e09e914a947b0a9451e488da0e222343d052d988de11c41bd92d8a4ef166c93b52dd8c3208ac2ca856ca03348140f282352226406256fc41f08422b7a96dc43909914b6608c8074a5af08bc13652d5868a0a627afc1c31ebe074a2b3c5b916510e661158398887b0b0c197855d0c42159c21e43998b5a1d0a12fc60b0732123a12ac25504be162a969c1b103660d148a95019a3c240628e1c5bb23854b462c3829ca58f13d455752c38892186c305871d258e123a83ac06925851ce626984c0887b157481b437f887a0dfa2b3c72b0ace3ce439c471d8a1641d2314c41d11990c1616183048c3f040c09a45658c4e0bf22afc31b0c510dfe38e855f0aca0dfc30f51af8b5a46ba967c069057d4b362808641208d3ebe19c8faea5970acc95747098a42465c38452c989de2332963c2cb1f420e6c79d5075889241d2904c31924114b161158742a58704a40dd9298a583008c0b552bf883a2aaa95ec4f51555)) (q (ReplayFast.packedGroup 6 0x4e6c3288c91154e47dc19982789623002c2c085ed0a1215c42868b1109824df48e6838508e210240a780eb172e30e613c85e10bda142c7b884991fb62c265848fd89623002c285913b1ee22df4005913f0a163dc42f685e1091e151c5ec8509161a2c3c61c8545162130e6005913f0bda17842858f71091e14245868b1317bb17d47f14bd997ba11ec23e8bd897bb328c2408bdc8a8f051c84245158a5600f400585e10bda14242858bb7005e30bc6088f7101a6104c6078f5b183644fc60b914f091e050423d8b0d161e2c4c2cb85f5208e1ccc37b85150a8a151c7f24c378a12143404283ff20ae46723a3c04702021d1a617d13b183530b60758c29829e06fa606c3bd27392fb607181be97cb1424285873a97af17b4284850d07924e4c8d044298a8a151c2144baf86a24102295c00b01f62ebc2368c1b0a562f461e28bbf81d610d2295c0fb175e11b42858f7116fa14aa5d7d1cd00e2046a295d2250bda17842858f71091e03ec01d85090ae2143c2868cb1194a11ec58787f91f32488c1c28073079232cc29581fd186d2e5e0cd81be96fb104c20a8c9e813b42ec04e4a9381ee048a51fc3cb096d289619380aa93b711a4269468587f6134a0f6c13b05d207b417986850d511ec69c284b9879a10d213ac3fb2405002e64d87b1177e002c13a917d23d21b1464c8b97175e00b401e80cf181a052c07581bf06a20d6462d819b191231140a18bd709720b9c3c54275801617842f685ef251209d45cb83fb099d09d62f785e10bda4a243d88bbf1486025c5f6800b0f622efc2f085ed0b0615c464c8275181a2df4249835706b231b4622827102f6092443a46c5808a319a13ac47908f63254285850d26b501de4dd809b15e1002e0058c970f622efc2f085ed0bde13f464c917d2512290a005c7b1177e17842f6850b0a1a30340a5800b030a1bbc0df80dd175e063c0ca839f17da2f5c07d917d091e2892005c7b1177e303464b85e10bda01dc5f6920b01f645f42298c99076e276c13a8bd70926452c40d895b0e8e319c0058b9684eb325c3d88bbf006e011c8b0819b175e104c4a440778f622efc64b80370bc217b42f781532512290c64c8a93147e1b8c32586630d8a2f5c02380f916fa3e640418077175e034c13a46c581ee1b125bec14b006e011c07c900d03422b5606e81be9527050c62d4a4388d2133251fcc97076e129c4edc50b0a1a11e423d83a519291ec6606810d0bde474a3a3c50f0a1a00d49a84713827e083c17a46f18356406a25cc3a70bc217bc2f3850b19320eb48a284b88d8b048c23c850b0a1a11f42408c99262e3252141c02d1ee9002e04b800b0506067c60644b9a0223252141c0f117da03d407b8bbf17ae00dc023900c83db082417481ec801715e42c1800b0542456414e400b975e32241418079019e061425c864f0d06002c285850f040230bc3628bd705d607b41048c5a8d8b03c404b80470d8a2fb480680f5006e2efa362c19b18190a0e285850f04ee0a1414144b98a16143c05a917304ee0a0e1008c2e84f3142c2878a9304021b143d8871305ca30b4549850b0a1e08042c187b106524074362871305ca0b9c5e88c39008e1bc413c8a3f185109e66118b7d0d8a1ec419485e10bda17bc284832b066e09e4141828115ba2b5449b8ba5034e06845f2928906b62b1c18b84b88de3073436287b10a12142c9ca874706562b745568ad515b617d437847139526142c2c187b106524074362850f040230949d489db14861c4a4edc50b1526143c1008c250b061ec4194901d0d8a4ea461c850926aa0c9c4ed8c56987317bc16d8c3906ae301261cc7b10d8a17bc16d850b0a1e2a4c10082e5185b0d5c6004b718956184a549c7b1065215e42c185ef0a162a4c14c829d1e8a2dc416d832722d60d5c60f939124f6277a549c7b106520acc1aa85790b0617bc94a82db272a0a62389cc6305ca30e2362ca97185a0d542858a9318a627dc2db850915222a642cb82a30bde15142e487130d8a4eac9074c53985a17bc159939506aa0b6a616ca97185a142c5498509152215146298f4525ca0d5c60f4c53985a314c3d883290af2160c14c8c3904fa27da616ca990a864b542848a910b2e15e43d883290b062dc414c89f7062e0d5c7fc87330dea142c54985b716e2150c3d88a970b9209f460047b18a161ec45498a970a122a442a28a99185a4b5696a92e58bde0b6a96ac50926922a428acc50b0a1e086c0fe4c67806e143c286808b01f600a261ec5910b2e2dca3d8c7b1185b0d341ab8c0a96f30b0c115856496e3142c287884f843a07f23d8c7b118ce0d4460447b1909e17bc16d87b1147f28fc5b88b79063a0c644f04b7996f2262418f8a4896f317bc36e939713452dc62f78b71116e1b7444a4b778af2160c96a4b71947e243418d8880947f142c2f782db1e8a07342bc85830ae21d1c13891590626276c14d82990106036c97249db9492282418e88948e8f142428582a3056628fc5248a471486165c9c487468f63142c7a285790b061424287805d008a1ec40f382b305351d1e3a3920e897312e47d1484f8a16143c13b8201185a4d2c28585830bde213c5568b79275a2dc49d7834d0626241c8ac850b13b60c7c61e93a516ed4ebe2c1901ca75b160c2f7834f06aa0c325b8c50b16f24d2c5568583203a142c2848b710bde) (ReplayFast.packedGroup 6 0x27c05c80b307922f945d38ba90a12150c2bc858306a22eb414e81fb174a09f417289f517ba27ba059c00b07922f94284850d070a02e401d85790b02160c2b8804501ba04541308389227e053c2048f9f0166020c10e811301850e2600580b9022a09841e485090a1a0e148d085ed08e2132c1c49059034230e21c4c50900160f24157c50b0ab5098606e804507922f94284850d070a46842c085830ae2052c2368f9f081245ac110835704d9045605c80dd00160f2421a411386a20a6205cc00b022a0f245f28c2f0016027c5d182610a1204541e4850b0ab630146018213182203645db813f005e143428491a108a60f241c28045007616042b8850f043a08846008bff008202e460b913f0812020c01480f10226197432f8f1b22c63d6c174938d179d02e60208c0301b22edc017849b076e2f5c05c8fbe84c314342848115234211b460d41159836178489f861281731424287824326aa4e42059c50f0a1a011404180290bda17bc0d0819d0215027e005809f0166142c0058f7101722df2088c4e309e102e65e8800a8167142c7b88415181d027e130809f0016142c7b88509001602e41e4850b0ab602cc2bc8583044608746238c31053609fc44440b9981a329c284850b11a210a4467409f84c2002c1c48427013e02e41c685790166160c2858351191604448ac93a118660a841428a1c8223322c65780b30af2160c284850b18920a741408a1b143a151450f40b98222142428683c5070a0f9485e8185017104461fb80eb007a2e841d78359171e034410a8111022a051c5cb4115878a473422983f7170a04545c0813925ad04561fb8b85078a48945cd914508fe2322088c0d1078a473422983f700762e1c0888b85030e45bc327865b0cce151a088c21501a20ebc01e80b3008e403407880f91702044409f8b90813f0f2404f80cf01a204541fb8be5171d027e284850d07920e141f2809f0c92193c8dd8115227603ac1fb8be5171e0abc05d818516210abe13b827f03f62e3208ac5090a1a0f241c280b3055d027e284850d07920e141f2803d0166027c0c290bd022a0abe5cc83ff0db61d4c8b48223043a0abc624827f1865151e86880f7170245945ca409f8166151c587809f00f20abc05cd13b01d62c4204fc0b3161e151c284850d07920e141f2803d01721934323809f055e04561fb865b0a1a14248d084530792142c2ad820304422e445c58031022a18f45c08b95a44a2e6a588c6db037d0abe284850d07920e142bc858317320ffc3a986db11120abc8b44b0f87922f922a3c3c904ee07ec2a38c3304fe2f94624454784ee07ec1e483f717ca151c0168b8d04fe2e3a2a3c54701d609dc0fd803d18463094109863d185230d22a3c27f050a151a31ec3ad23e5151e28483c90a161cec1a88c40884f1424285850d18220f141fb838517120f940168079019e027c32486450c9602e413b842703f6300413f873b1805109e01e8c1f075e109c60b9225176e301409f82170c79109e01e912118090e2613083890a12233c213854317ba2352213c50b11a214244678429183d0e26130800b0712109c2c085ed0982232c46684d904f1109e1ff88b9119a10844694389801609841c684190712109c89f85e10bda123c2a38bd91191231e236920a884f142c4688509119e16042b8850d08120e141e4842919650e262c080b30832002c3a9803b0ae240341c488c70812109a463c00b071a17842f685ef227e4a2424788cb119213ac13c4389871a17842f685090a1a489407c849511922c3c23691cd0712231c46686ef07ca12740c290bd17352c3e658847f17bd145618d86208853151446944278bda14242868389070a0f1c23842af843a0a6a130c00b0a2a109c5f1842918360fdc60880d3007a1424286913f22aa0ffc60b8bd7176e0e147b28141183e00bc0bc806d181202c4121826504c2300c7aa915f055d10a62f085090a1a2e247fb9225183611b48d08612884f145400585090a1a109c588913f085211b48d08b0d8bc2184a214c00b181a10a41ab8b0d02f205dc5ca4b0d970205ec5dd4429970e033c016800b162244ec5f8803d17de10442148bb502fa0d5c5f4442997de44ec5f8913f17ea0edc2f085ed0a12142c286846d071246848ab83e517fa12545e6813d08fe2c342148b0e962302cc01d850b1ee22e7402f83c9078e4df480680f101f201cc1ac914322a22c445fc4b9d8b0214242b8850d070a2efc2044b11807a32945ce8cb117be00b406783ad030e04f47ff91648db700ec2f685090a1a01c4037805b00d2053c8e692d90709109e005850b1ee21454213452b829606fa213c00b07ee14ac284850d178648948aa8bf9084e0f946528cad00161424286838908a6063c8b8864f0dce32c423d84fd093d109e2f685e1091e2f1464f8ca316221b6c2134bc5995a063c8b886550dbe109c6584bc397862fe45e4817906ae320a5e1c5ef0bc217b4944800b07fe133a588c0d3214245bc0c2812f17bd14ae1fb85090a1a14ac5f8835718f205e45e29155195914ae2858f7108222fbc284850d0a564554652452b978605e41ab8c7287ef142428683c507ed1456005850b0a561454588808523563dc45be85e116221d1c2f6850b001602148d58f71093230dc01d8c45194a12045ef4c458ff22f246568bdf032a1c344a28669033e)))) (q (q (ReplayFast.packedGroup 6 0x11c255874d8c12125239fc4fb0ed11ce6025804723c91b6e0a684690db61c8e30484b68db7053486b410f82f2043a366c08323351b2e08884f109ae258a213c24722b6001c0e84391829a109c85b40098ca21b3405b800907211b061ae83a906e11aee01680d70c751a6608d802500d601cc0f191f124b919b601680cf0c5d196e22086091fd1174e77e8d6108223c022c6c3cb21d115960a68463216d117610482e905e70bcc8c6812688af0a0413f8eba87cf35446a4827d1ac1092e159907f052e3ddc8f341c38b2a08a4152824c81330264155824a80cf0084012817280cb0c9416d4063811601867d98172807725ac495832f126500e609e8122806f108495f403588ba174c22b402b9a6e38e413f8e46802b0b9c8ae400380561a6400a85f50b2e0f9c001803700723fc417182c1062e0c9c33687ad1ffa1592015c02b07ce1f9200ac02b0006018401a8015007200ec03280630f3a1f6c4448525209a07e43d987cd0ef20afc3ee82a50aa21d3c556809b03d633a2031c3e700c6018401d806500ce070c8268844838716343c28775058600e401d85250a8600ac34c86150006070c2a887228b1b163435d869906361b042d882a510160f9c031806100ca019c32d88448d831a6418d86bb0f8217647f746bb80060f9c3d6458d8d3200e401d858d0a4e1fea34cc3e710b51a5e2c484068cfb064c6df4287845a0a1a336c003045a08ac3b843e787ce201441b465b807200ec94685250b1a485a2e4c4bf02e50f9e01587f70b9219b41f380030cb61e7497187988cb700ac32d466d8bee17d4444880e8b9300ac3fb83e70006196c3d187a50f3a40943958f1f0b91196e3fb83e70cb61f4c3d985f7264d196e1f38591066610f418e87f70eaa0f9c2d685f720661d32324c5f7256510f6199843c8b934d643cc43e787ce204c01b803b226e200a21ec22d26c110de18d85d487cf1f0400187ab1f4e1cf43189025208e1fb20e1c03700720c5c171402b806e00e41908f308007000c36d8760801b16b419d903280071e4c3fa85f70ec20f9c7bf872b1e7200dc01c800307ba3fc483182e305820c5c193800d0eea1eec3d9822b0385003601c803705c60c9c83187930fea17dc3b083e71efe1cac78f859126b21f5c27187b880071fd422984d300c2019c1f384370f261fd42fb87611efe1cac78f87330dea16442d6800d04ee00d401580390076418c21e8f0b1d363b8c68485cb25ce04fc12380d5076a000a21ec43d26b2207a21ec7bd08421eda1f3c7c1007200dc1718327062e418c3fa87930bee1d842ff83e7087a1de21f3c7f50f2617dc3b088d10fc1070e9308f94801b1f444f7800c8143112439c400d801a1fd43c985f70ec21e3c7bf872b1e3e4d643ba400d8fa202843c787d10142018401a803b00ce0f9c3be83dd001a10d4203400d8fa21f1405083e70efa003401b803b0b92144c6d583f90f06070c6d445c98f261fd42fb87610fa23dfc39986f50142164497387830387107c3bf40a1806a00e4117866d06461cfc2d283e70f9900363c9882d0b221d843e2861b0fea17dc2298277006e00d401d8f7f0e661cc439586fd0dea1b840068b81198e134c1ee80a103864b9c20c888921e241f43c241c3806a00dc416806100ce171421a8cc481431e4c41685910ec216b401b8035007200ec65f85c90566150c2928784801b16b430b86970b92172c1dc821101ae19f405086490cf21b0436581d10cb6153400681c308ba1aec950467d8422001c03e807f03a24764914867c8d2f083406a82ad0d321a5c33c864703a2001c05047ed908622243f647e1a0c61f723e8c7d106ae286a1f3c7f508a6018403383e509a610dc1f347d194361f1401b803519760d5401b90968f731fd43c985f70ec21dfc3e8883b0f711f1650d803700720d5c6bb4793a0c61f843e288530f26286e01b803905c51e4e18b87610b5a27bc962879293df0c9c33648d18bfe4cba444c0390076168429348578b5a172241dc32f06362de2416c0390076210c29385a30f1d207e3e684210fad202e38886310c49201627188048feb1d8440f880b09c61fd240fc7610fef00ec01b91370fed200e40f84f510051eee3dd84df0f790f9e01b80350076331c1f38daa904f0a747bc8296904711cc22184ce903300fc0924807886a10323b0c761007600dc41d91371046137440348179b12338c0bb8e028fe3062c68a47c78be211ca3cbcd8b24fe38123b0c817006e00e43e3906305c61f9418b83270ec2216c3cb908d04561ccc39586d51e721bcc0a98159105a201c42b8f910fe2260441d84dd10451ff673e8e928ff7165c2ce8784813b01e4067809d26211fde3fd87f709be1ff23fdc4e309ea206236dc6db104e138c3fd4767873e126236dc4d909de1ff2336c2b324a5199e02480450b1215f415044f989f21d9c27a876489f313e427d87f88cbb035412391f90cfa19e435c864925020024050465b8a2646dc940463d877a4bb22a3c02d007a4522214c27f0559109e23185f287ef0fdc455425784ae40fa1fbc8b109c622da1c4c4d3264a1332157c5e10bda17bc94484cc84c347a460d41fb819a3fb2028c66d0e19013e028804f0d7e153208ac50b0a1a476a089c35d072102e6938812081670ebc78d409f8a120aba005c00b0172027c2f78357161a489416e409f8016) (q (ReplayFast.packedGroup 6 0x268a425cac109aa2b1a424c1771b0120be0dd815082b7037c03a4157a69e05ca0aac1551162055c561415582aa056c47744ed8fd620bc4b58b4909da2d4a421c22d0e852106024821d00e90c161158304906b13ac4dd482f905e2cf44af482f89e64a7a415ccdd1cc605f46c04829946e107450c48218842106c469462991fa18a445f45178bf2145a3f1c339111500ee01d83350fc5207647b88af065e227a40ac06d00e60afa408c60926291fce01b8aa3159900de01b8aa1083e2a6a1c7c7f310020e3c53b832f16912006532832f16451fce544832f16cd1fbe1968a5e8fc71f8c54747eb8fd6139c27084db16851fae3f5896309aa25723f5c4df09b225623f1c32d15a11e1e4bc8339131516ee2dd87868fbf1f7c5688a8f065628ea3efc7df14020ce452947df86660cbc4f647d58662296419e89268f9f282448d833b13c51f2e197930686630ccc1958331125d1ea627284e116291e563c8894f12d613744ae4791962e139c27184df1289153e7ed854e8717119c1c54111822213642738946802300448bd81728f1b01cc03784b68a9f2c247ea8b528a27144c1da854e85270a4c804858a8f0f265419589888b770ccc1978976801b27344ec800d09ce244a006c5bb133a0d0c00645bb93ae21ec4ec800d0f0e244c4c88345130a08b42dd831d0e851e1e4ec84e713991dee3e88075037a0d6a006c9d7139a27543bd800d136a41ec4ea887b13b21e1c26f89bd0c1212ac309854325ce1c44318862512f60c5c3ce899c801b17dc4ec89910f0e27344ea84d909be00344e292b3137a244c197872d13391e2616581e68f030f84421477b883e26aa187c5f308de0da400542d1a3aa4d620aec2d102ba0c3a3bbc41b16551dce3b98afd083e2b8a3b9c421083a2c8a3b7ca9714be1084547476b9202242c21088c48ebf1fcc42c8421107d1a760be8cd88b9b164c21085cc8a631a7424085308ebb01c4829474b84420b7a3a2c4df09b22d0236bc3c906c20e1a369d02705b500e609e84a71fbe00e2347c5090be51a2e88d90f081730c843ce40078b46148a002c20721c6193c05a8005000e02e231bc14d08d646522eac4130175174610f82da8b7b050c7ba456b82b2235a2b1c59b063e3fac79143ef837a06ec03a43eb854a48ba1e8c379022e00a217dc025004e0d9c3e0811a84a300b40188033005e364465e83ff1b1d09063a5831f0ee5060e30787a2806b0c8412083eb064e0c5c281802d006200cc01782fb106a1d7c3ef87910c3208ac42885ab0b2a094434586890d1e1b8431b867307a2060c0a9815910563c747ca88151042127401a42fb87de1d143bb879505f616cc3a1877285f700b401785630c4a1cac39a8f1f0ce61e547d282fb03050fbe1f7822b0faa1f8c27187ce87df1674016803110b50fae18b8327005a00c42de83ef106a1f7c42887910456164c1f586d704a10fbe01680310066166c31287330daa1a341f7856b04a21e041f5878c8b7b00b401887ef0ef61f2c4d3888887d700b401983ea8a3302140b5445b81ca0afa120c24110950fae21083ea84832004120882909de2132120c2410f1216743ae831f005a146431087330e6a19cc39886e10daa200401788d103061fac0a983dd1e3a204496d845a8a3309043c4875d063e167401680310a32222455645198bee2044400803300161874164876f103a13d44264241848200c4019851925962102120c801005a00c401987a90b7a1fac2cd882f0a323cdc42086d30daa1ccc7a385d1048249bc55645bd909a21242c885a50ed620043d485bd0066002c27785c11052186c1ee8f410b162ab41138333112217523b5c76b105e139c42648d1805a00cc9284891863a1d72444c22b10b73fac12847a5831204ec17387a5231a3d4a001c0031f79214e001939a908b000c448484380064a1a41dc003236120de001921c8987000c261482d80064cda40fc00325b1204e00192c2901f000c883480b80064122402c0032031200e0018f3a8e5b000c3964675800619d23fdc00324d11fde00192268feb000c79547ed80063e823f2c0031f811f8600191e08fbb000c83246f980061be23edc00322611f5e00189f88f4f000c3d347d3800641da226c00308991f460018fdc8577000c15d47cd80063f1a385c0030e151f160018f9c8f83000c7d447bd80063e6238dc0030e351eee0018f4a8053000c0144075800601d23dcc61d0c3605ba3dbc997135a0c7443847b3825206da3d6c5ed0bc617a495b47ab80060f2c7c147a582760482162c0310589109e10684268f47053485b41ed841207b23cec2c9058d1e6630a8fa28f2717c4557477f8bea1dfa2b2c5e90ac9027e1e6809e8a2b167428a45418afa1502087c0f5021d044e1d4811280cb0b24032478f840a46d23c2c5ad26351e0e06793108e9f11043a7477f8c2a4b321bfc5f706fd1df630a92768ef3164c936477580060f3c1118fc68ee309748f74009832a04e40798481001245323b7c6091e511cfe18e90508ba71cfc404876f0ba61cfc41f8809083e21623b4c05b00b206fa34dc1931b9510a6103869b0851174e0228d670096174c9b9473f8e7e1da4271873e8ba7012c02280470ee210442e98dee8ee3012c02280471be2174e0c983510ba51da627387648ec3012c02384490e991d561ee8fac8e7f1cfc3ff474f8096) (ReplayFast.packedGroup 6 0x287e3058f4493b301244ec4a1d81a2035465a439d9e860e741b2847493b31f8401481c505c102ce02180b293870eec7b947a583523eaa32fd0e70a520f2c239436d8c2612d42558130869703dc3d2410f821e304c60e89d90c3613342558fd682e3137c26a88f6825b019c1ce410f821e3f5a092c14f2329043e087812508f204b430d8357190a429463f848718ea103c26784cd07ca114c233836d18dd043e092810f03361ee2087c34b0bd2177c9b4812d0c3628a41ac8a1f06a213f40878bf702e22fea087c61b0cbe043c5e381711795197e30d8c5f02e23182087c10f027e197c35582f50406084c03a8a1d13863132514c125062e1a8450f834b0bd2177c9b485eb0bbe06f48ab807505b608845b84a1f8bbe286c2578612943717a42ef83cf0d330f0c2474125824a177c30d93150999049609285df0bd2126424983c106964da423c812d06b20d4450d8a1f08d6465c1af83871ee20e0c34c8a1c943f2f846308c9318a2327401f813b0426065c17380d923664de250ecc5119260c5c2c3857b0ae6187403a916901ba09c414e8b9f049216ea50dc35906a22f845e58c61192631440798213032e27e61739190824b04b40928357190904962f485df092612641a58479024915ae1f28453232d049630d83591386133441d846708d2080c1ab83510ad631646378bc1177a2f5461f813b076203cc01f80d90249270e30d85850ae61334267846720b515ae1ab89c318b10d2e2f485df028e053c249419f89b64d02096c61b025a0d2c0d281a1191a2f6c0cf84d709c627e4542434b825a186c30e834b0336068c5f98c8d143615ac26c8a63065e2aa22b5c61b0c3a2c742b58ab2943704b41a581a3191a066c5f9857b1fae2ec430d85870c3a105426b84e319422b1c542848705f20cac65490a514660d4c14e434b8af62ec430d85870c3a067c26b84e3158e2d6c47b831d18f60d4c1a58c4b053a32341408a32833f186c30e819f09b2298c554832f06a232320cfc12d0c36187458e8ab3033e15ac5f9419f94da2f6c0cf8c8d13f30b9c62e412d8c3617a42ef87eb025a124c5ed814f15aa2ec4088819513f104b60a3812d02022fcc56a861b176204440c789f98d96253a4f7c5710b02101a4f1c2d50721276627e8c1893af338c0bd8e0293ab0b5c2f949cd808200f4699420b939a082c10a82071d59082e4e68e9d04163b0a4e6c209042e084c75249cb8416085c71c49c59c8a082473049c398d20b9c5ea49bd90760f3c81a49bb851a26e610d81f8802b04e4173918f002926d68358028935b0cf499e49ab847a0d0c87649a79a7237f40c38dc2933b05e40bd8cba8d5b1ab46bf400584fe0012004c41500111fc64ce818f0fe1267669181951b5d117609d845c8cbb34d46988d451a66197469e48e188f6103c585489189b2238242fc2c910be22c2430c3750051217e1648779116d0cb6164832d07ed2076094882e8ef3138c455476b8f8a101a2e6c591269a3dfa1eac3790a490cb642f832f07aa0c9c440890d0b3a0c5c480832b112a1d8c196832905960d5448588610b9a150c3bc89050ed63fe23bcc5570aa21564427929700e917361ea885f065e0ca41958895121a0d541698763065a17342fb85f511be2414292852306f2447c06087e08b9b218442f832f06520f5418b8327110224342ce85cd121608ac1698901065a0b3416482c126ae073c39981530daa1bd444888d70c6a1de440e89811189224609881b290c3217c19789010bca224430984b110c122461ea885f065e173416a8901065a18440a8812910c34d0c476476ba5ee1cca2e6c35707ab217c1978901065622543b1832905920f542e688810496235c8e587ed09ae20722e6c85f065e242c480890d05924e5c2ca822b058218943958f390606054c3b182c90fda18d440e4495826206ba1eac32910be0cbc195889512020b242f2890d06b60a8c15c82b70566242c440859104564e5c1ea88910ed61894399868d0dea09342e685cb039a150c2d582e30c26241c0a6883b20690f5642f832f05920cac44a832906b60acc4409397045624344858591056e0a8c19689010ec60b2c16685f10bde179416085eb0f8a21840a983d511be18942fb87330e621a34370824d039a0b8c08687a30236455c22c861300e206bc47680c1051612543fb8f5c87ab0b241598881272e2434485859105463c7440e86250e661a3412681cd1e4e24141ea88d690c308ac0e783030bee17d435988df159624123bcc5af0b2a10741e987790b8e4cb41b485430a4a241242fc8a710be22823aac4cb0ea9217e271889a865b218442f8335065a229a42fc869065e217a430c2c910c2225c19d88b6932305cc9a98028886f08ac21b49219e723c7c161832f12410f561ea85af0f3126162d6874292f33fe4312859116b925de2ce93628e8708ac18d874292c741bc7d3495f81f6423a4acc3c521d1251e2f8846e828305040a18d7c928b11942664393882241cc87d8392922714748ef917491a7154c03a48d187fe4312457c0ed22ed22a60a784b69133433c10e86d28f0f01bc96745bb8b761e1a0e4c1c903f9224644c88c5065e22a2444c32b114d21ee69f8e3f04fe393a41ac851106a270a42dc8e309d623ba42cca2909d628b2428c85109b2137c4dc4851939613544e0484d86560ccc52f47878f0e))) (q (q (ReplayFast.packedGroup 6 0x1e2ac800688530104214486390d2218c2718866800712bc2558003085a439463c467d9a9a34640c48d268007322400144839c9619f469a429f867a0cd43e74003885a313425790e50ca212ac25780030c220a7c60287b918e50a7e00184b1095618243d1930d00060d3463989cb0c2218240b78b8b2492120c365829e860f17cc8578306833f13c4088819e84b7021c12d4c89a6ea10b2001c003174318441ab882080072e840014c75a2d606d2001c4ab06ae000c63a834d22ae06ca602c14d02360b6401284a3180a060c63dc5730b0a102a63cd381180931d61ab8c7498bf48c488d844b09312dc65b8841318bd31d60018f6f18e71e5c6364653a4ca210414c42ad848e02ee06880bb0ca60ab261fc2a50b751946070900e80071944308819d104212c402290dd000519461ab865109562ff2328c6510c2220825c5c61d20f1285e66e82471c5d1e0e3c184e309b2285a3c1ca3309ae2882328c611085a0f941e590e5030a11e47b48d8b19ca350c72f8e531d2604fc01e86510e1a373c0d484871cea3a1461f8281075e2e2a328c6650cd2191c3289291054a1e0a636cc6d18e6235c465c4d9119531ce26b84e311ed31b648088cd09de23ba634c2e705ca375a14fce93019e39d474283af053d096e12d80aa97ff17ac2f789e290a3274c1528a3a906b20d442889d2973b012c01487c106be11d25cbcb971c56083c72340159b7e391c6bd80151c952e367468b8f173a39da448c2651e9201ac0f348579f123e2c42b485b8ade15dc14c42b5971a396a158c2b5056201d20b8c85b120205c4476485b90b605c44484a119b162ffc7344201a19e28441004919843e1e220f0c91b0f962462003c1e1000d319e0178ffa98c7163c2ca800c98bf344465c81771a590c46799903f06213176667818b1991316e070902098af03ec0b94c53a28e43aa61ccc391e213136075900e9897133c2698c4988861322623cd45082a3a1a50ec74b03c60892067ca1d019d311679f900e9883490c9264c3f9d0a10546a14c39882a359a593ce01164e361a61bc3cb08190b863f082e0859f0b3c0144307810a0c1c0b5425b8b4a096c2c5493d864e24f261ac17702f233ea619c5a504e1305e7688c1701a2359a618c2091d6d30066008db71a56064c70e4c019862300468e4c31831a061c6f44c2fa2820aec91a4c17982e3b42134c0ad04d2021a0f6ce531b9e350c7218e5f04fe07b2612cdf91a6a061c6df4c018312357a22bc55500e90f9e22b83e718023b325b8cdad1a1205dc713466d9b9e064c6a1429f96e23a4c72f8dcf1a86339410b82e7053e19b25dacb8f176a2e765ce80151719308e7248cd702fa35ea60fc2471c6530668fa8f9a982f37c47718ebd1ace001609d80048d2f15dc34b4c13a702419a608c29d223e1a5a04ac3df012926764ce8b8e981f3d140e482de8a4b11ac2848bdf0a4930362b88581080530162b8858108151e263c482dc97af2f5c73548618f8a218413d49b5847a05744da47898f120b8a601c34b1d9530061428ea297ff05e47024bcf8fc20b724a4c05f00b612da49ec2dd05c617bc12c441d927224f420e8948800b0ba40024a798a1630146078bcf18024e7c24082e914f12ff60a68e6c97f30b2c16f4b91806600b45c84bf7897a13321b0c3c706c2128a5fac3b51dbd2fce6c3899d82fa3382356c6ad133a4a3c6b8415b8446056a5f8ce6919ca05ec7024bef9b9e39d40c48e0488af115c1f34be984d62f7c5f2c5710b0609c25efc2d707212f6e8df80ac97af39242e28e6497ab15d48304bd18ade4a9a5e6cd8b2496339245cce6b1b1a05f467348219ca63a4c2e28e8a8c5318a4410841f11712f2e6c68ce702ee381a1d1c3c107452c9e0bb8ce08b1346240db423b8b5a2c9a11bc297053a01242c48237047609ea175cf031dca0b9c6f942679bb63b541758ea684b3099c12c427b80521f041b3409d848a09ec04e4bc9829246225e3cd3f082a3a0251eca3d00192f160178033005a330a32ec65d1969272e4e58d69027635f249ec93912792f0e10181ff04152e465c88cf09783010401f8dbc963b2c7406c80d519c12efe0178031005a32f25dece4b032e36fa0bac02102e92eee73b85c51ce12ed66e580151cb52ec65d68edb1bd20ba475c4bad975a377c1728dd4975b0b9c1758ea897530b9c1758eaa974f0b9c1758e38961f2c3c69f4ba5805e00cc6d44ba1879643925cfc577268d2e766df85c51ba12e1e01f8b86971f2e3c6c34b9b85ca36f2584ca5f16112e6668e85c51a412e5e10682131c59297e06c8a5e972b022c8d34b919a0e17146824b8f9af617146c64b8d9c8e17147304b8b8cda192c85a4b87808200f468b4b71807e2dc25c2c049043601d25c0cb811c22064c6d84b81831a061c6ec4b799452078c31e4b71807a34524e1c2171385272e09f81391b8127164e589c496870ec41b8415b808a056a5a0c7cb13ed2cf610f82e2963b335c06b8e4e819f34d40678cd69273108420f89388d371a6c69f4b1781ae034c65a4b1183ae0b7a587c1951b951a6e34d8e709613428c3838d4e95ab087c16f4acb9a6a06546df4aaf87920d7c31e8551073d2aa616582cd0fc22a8e3fb836695133fe42fa90a6941f084c09f86a6941716fc93946a78d4e0ab2414ca0b1052283a52fc0d11a7d28a602583bd00e9) (ReplayFast.packedGroup 6 0x201e0e091f5195e130c65c8ca10596238416e91571cda0b6c038806903ba326c8e28387100d326e90d8ef719f6379c23e807711c523860e08ca11f0240e47a18c9b11c23bda65dc8e309ea2332470c8e11d1532e665784c319670b2c93348e191c23bca657c1c119531e445a4896b09ee2c8a650cca1194f329c18f831d1335329e4e88319159d32962fa92b28cdb19b473a4ca393a6263c197899a930b23fc4808879116223f44c288a0994323fc8e78878807700ec5688ca1126510ce21989d099430cec529443384562b3c5b68b69151a16b42194c9f863a10f251acac9146a470c5434c9d96d22d945c5854516bd326612e8918968304f40a18dc0948b00cc0188e30940b2d047288d411cba37340028e4092bb291418e8a55140a0ce456d41c18382153a425cabb109522ce16e930324f121f64598909063621f2434c0712171070660881c1193613123d2c88b266a21a20f6c7b706320c7c55841c19822326464d87a512ba0d140d584c309820d3c0e0910d113207b264dc3dd085932661ad842d07ba1304892910c992f18342f94c95879a4392646d02308591dde07390c48a831dcc3bb407f8c0e150203ec07f00fa15b25a0ce5101a235023e7cb410f9d270e0a189c2991704ec6e64815902a43a2434c869066e229a503c2f91c51075e1e283bf06cd071e0eb82da810f162c04381c69247248c49a833d140d248e19a892298bf15dc14d4c478bfa17fc53b470b82ca1c2a61fc77316d530de93c82da98233a3c27e8e8a8a27087c8fd42118422144a5e3c231005125763d4879112ba13744a74bbb81f64aa22b4c5f9058615a25dacabb15a10d76224835c868f0d1c39648538b0617bc4298f96974329247e48adc971b0c1c878925a96230b2c5884b01814e218204dcafd0136274a3bbc7771601284e509827d05023492509cd2904fe3832426ca13109a2a9253fca6509de29fa5c5ca8d16ca258c51c4b81831a064c6dc4b198b3a2c62544cacf15122b225bdcb6d15122d8258cc22b039d2a5672980d519c929ce1e38c36947b077c03a4a1785862a2a416c739105925e62738978936f139458c4971942e392a42acacf1472470c546469f803e4b022b3c3210acd166626c8a808acf16642b384ab00060c5c19389710bee215451e869e92e323744db8a7315712156566859ba6522a2a2ccc5670956000c18b8b3b0b32420c3958f390642242c18b8adb17020c9c4ef822b1715159e1a6800316f62da42b3885512e1159e001856716f62b6418b832713ba4b1454a45678ace2dea2ccc4ab00060c5c5bd8b3b160217dc2cd86210e661b544858b0109562cec5b58b2b1f624bec2cc89df06d241345b94b2989b223ca42acb6910aa1cb4594497189ce25c2539c59d12f61cac4908a7296af13645624b2996ae135c5944b8b8de62a5a5c0c15916b2054c4c04a3d8bee4ca44f5c4e314d125e626c8960927f24fc20d894a8f972b141978a808e3b45ac0d7469b8d361022389c59108791a6e1ed925c8cbb16447c78748822b16448ee874880070d540014015831e34ea001c0150bc2000c08a8ba10cba142c2f6850d095e1d9a32ed13f0e8e27bc9b64115800600545d0865d0bc217b408a84988cfb1f2c19c87ce8cbb143c28680470956133440190d88c671e0c50c445d9bb23afc22e8ea080a30eac028439387560e4a24dce1d19fa05dc6d04483970219f21aecaa90e390c1e2b98585080d0ab61ae83a9072902ee68a827f1b7900563088014816745ac8e281b8802b0d5c001834d095e12ac266861b0db61824931844909a6126c258832701662e845c590af060e2bfc0b5912f011643643c984a301de43c441d8c110406005492a84830b8a1a6a00ac0151c9e39c42dd82a5216102ce1938003069a12bc25584cd0c361b6c26983dd0c12498c224849b030a26040b190af24421fd489782cb016645ac0d3849918be1fdc20382ad178602ea156c85b181e080c05dc0bb002b00542e28b8c81772ed473840b38956134c12884cd244226040b182cb02ca061422484b1095e2c247f0899107fe03bc03a82030c6602ec05982ad054a16ec5dd40bb9c9e39c461f80ba8c672c2413b80bb055a02ce72a82b5171e39347158713027e02cc35442ad8b8a35146238ce7055a38da05dce4f178e13c405d8d3e89370d5c24d4547854a268a27fc9eb09b227da24dc0030956134c5d084cd0c360fe430484491716322c935834d215e05ac045801f0b522bfc0a99263058212bc36d83f50a420f94873841909620c5c24d8327225e318c9868793139643741cf8f790b7e13fc3ef854712f21ccc39586f51e72172c17f8851257624ca2a3cb2112d213ec5b644ff98c6151c31287350c6613fa2a3c20b191a49542419245147a0bd432e92410a96151c3544c8d929a138c4ba4c8b800612ac2668ba102c6182422493690c3642bc5c584d307ea498c328834d1fc2307e16589909743000c2558865a56a1332230c46110c91b2e080908e89e3338460f8e4e88c3118448084f311dd118626d84e711ed044636584f10222253a001c00317410d8623083609513165c54447a989ce1ea23e5c32b0f95172604985c88bab034c2ea43eb8b2a0faa644c59125e5081610290be98f304e48794c5381c6314a639c327248d30160a58bec92270884489456587b64a922acc5e30ac9)) (q (ReplayFast.packedGroup 6 0x17dc2fa8b32839f01dc3f9809b0c0e184c2a183d7039e0b145a443d796da2b3c5468b5f0b5a2484962858f1f9e1c3c4e88f5115f64b9a162c0770c0e184c2aa85530a861fcc04d8a0b0a1618540e78ad116f62a3c5b082c306d2181428085f51ff21cc438f8439087e11cc5a9871502320b543bd41cf8b2204142fa8ac9150e248479241058b5a311c2c88801206d026e3ef86070a1601dc3f9809b062e184c2a1810516da20e45b48fcf16be040c623861b0b1e054c3f6885700fe0b741519103070d041618e8acd194a2b4204dc09b19ae04145b68acf14722a342ee8842813701dc3f981cf02a6181c309854300fe315c42c809b04d2318c1628bb480ff181c2858c490e2a15f403f900b2209073e3ef810307ae2b445b58b61151e16442fa82c3039e08b451d43d7988e177451a85970fb50b1621e8fd08137315c42c8bb5058a09a40ac809a858b08b42d88243107e20f45b68b6116a616442fa8799261242ac0e783d707b20b1241fc33326091fce3038892858b083416244e989d22c8a3edc5f5206d1e9e70381791b191c4e7f78a8e8d630d0c98e46a78c0a0b0c38f45d9959e2a3496289d0820b1f7c0824589942e42b229ec5e52201147e3ef82fe897f084c353446395f21892219c321135510261c087a6870f0c5c1ad43618d6a1cdc3a442ff9bfe212466e41258bda178409241819afa33640bb8dfa80ef06041a7861100ed04163a4872b1e3e04145a48ad1151e1ac459c41059f1241142fe8a76820721545b64077830201dc17f81030292053408292d3069a1ab4657410585fe040c0a6810485ff10b46228fb30a9d040e0c08343068a01dc08182ff03624b4c02283290c1e0d341b089850a9e1ab430d87ed251217b41c8436184d62f945e890cf0a7a2d1483888fb0d5a20842ac831588d20e2217fc181068601dc1a682ff1942054c18a917d10422d1218ac2dd058228645a242ff83020d3430781ab068601dc0828e6d22fa03ec25982ff02e6005c042826b01de28f217fc4630c363ecc7c08be922821e02082c181069a0b74160818102a60d0c1948105195e470418e838e820b47045a2838f205a1d22081c18126ca04c408281030c1e4a242a741f38b1206d20c0c18103e60f2c89141f3830201dc91081f3036606d40a48131222e037c818801d020a040c18a80c705660a448b5898507121e5a148c4b509661f420f9c54f0c1e06041aa8077179206dc06f92fd056647141489031269e488430d880f02be1f6c4c28ca103e612d40a68bcd09a612fc6098b5083e70acc65089850c1e0d548e287d1078e12cc7368b5109a62f320c0c61103023cfc03480770c1e07cc1b0854e83e70604034807703e603842c441f382a6060479f806900ee183c1ad83172442153c30d880f1f66110c3ed85f322020b040db80bf0fbe39c43f98afb05fe2be42ec4181a01e153c03b835b0c1e060425a836102be186c9108443024a203c259807506da44bc94c822503ea07cc1d18d0286c3488422181250c3644040d941818a9e01dc307818106c22f2494c436180ee48844078b4506b6183c0c087db02c6057c389807106c201dc41f4361968a054c30d831716a20da47a1903506c217cc89782c109461594193843315922ab42a28a8886c30f7425e844f06c20e1c80a851f08112d461ee8b4502a6186c8df930f097a0b0460f83a31ea228661c7843388661d243958f3905fe0c0c1158ca28e2701dc910880f168a1f6c0b1815f0f1a01d441d83c70e2620fe26988208e27186c1ee91bf261e12f460f438f957a4af4568418180ee488430d81b302923422056cfb3218a02b40448c48824b17bc3ed928880ef0d446268076800b034400240778c2201da04dc71316a101de682807702ca153a03bc60f06b204942598d05033a054c1ab81bd0a9e3ecc95691c11fae32bc0a7807719422fa46744077968a16440a787490e6a19cc0bf8181021a0b8c41f81df043201dc04d8297143104964548d05029e39b44a4819d06ae06f42a7815f02c633944548125029e0d64307838e99cb328416e8bcf0ff617c4801438f87821e3467287df049626f48e2838f21e2407a682c357029e183c6828d06943313d4555843d1431341e885854f1a2e3ed46834d17871217c42f6855905b920064008d11a57a2af2400c801265213d453b4d09a20204c42878581003a1c6a683c61b0fda42dc16e4d058c1e442c2a784430f0213225a2cb6b168a13d458f4d0382c6057c2618467132133e670c8d9d02ee33e267ecda702fa340a652ca53194a2b22678d3a316cd33a6639883f907e01d2672cec51dda3ba46ab8ee70b8a104458f438f89a63bd47758ef3071e1fca66bcb6b168a2da459a8a8b26be2b3234ac5910d2909a65a9815915a1096e12d82690161096e200825a907f206c896883e999f37f40c58dc2998b11f423d8dc8900f201c6ff81971b5d330e2f6938f001527be005836913dd32fe5f289d504d50c3e2f785ed061d32f61af917497032e046b08deb030e387a5c0cb811a5a062468f493fa4764d7249cc939127d05d68258175179d32e61e488408fab0cdc3ea4af98b222be2403c18b032237120e0c54f0382201c3858ca8900f0704403854f195245fc6578a1117e2455c9694caf9976240264dc7ed05b9201e403854e98af4dc45b5485990b228ea470c08518ad) (ReplayFast.packedGroup 6 0x2c0c1d2814b0bda17bc071835705b644e48c18125091e153a362c3a510361b1458687b10bc217b48a7908b091e01dc0978bd916162df45d1481b903617842f685ef2512306c2678b6913dd206e1d285e10bda179c4ad912b0e8e017c025936916ba2f6403f881b21ce453a4adc3a5161a256c1f88c1a92b717842f6914f12b62dec03b495b8bc217b44ad812f16f7422c247495ba29e17842f6850b0a1a124c8cf8bd90bb61fc44ad4b698f622c32231cfc308c63f321f8c3fb07e10e962f791d307492c0e284850b0dde41642ad43a5983617841d28b030c251fe626f84e30ff12c0e2f7874b013d0e961d28cc300160da42c0857126450e965b48cc30bc217b4285850d0d0a1d1c24983a51986002c1b48b0296d3330c2f085ed0bde4a242668c1a96cf30245f18179176d2d966048b8902f62f8a043c259010d2d8612e923496bf040428c4b5d8032016c08d4b539a1605f465a4b5182de430c7b5493586320c7c49a4939a19e2fe40fc441d9272107232cc65918f112561a68494969315fc2c38577177511c63e08470968f0ec47ba4b458bca2ffa5a0c17b19cd2c8e81d8e48964304ec0a18dcc95fb37ec69b81871b812be65c48c0902fa2eda567c0eb1e992b2672585c51ced2af672c82e91c792abe6ab8de3030e3862544c187196d18063008e4894ef2d046458e5c883b10744b34a6581f614624ebc9d71ccd29562c38270936b133466190ee8ccf26d40b080288ad3199c2b44a3da26e2abc32d4a2d9af205f466a4a198c1228b24c2c9851cad099e50c82671bc60ba47574a39870211ca137d11f04dd151e2a38a08815b01a40564a35996e33ac665800519e928b64088bf7092528a610b8c30907f039441f4a1984ce0b9c1728dd2942f33240bd8dae907f095c91b4783975231a46f046338c661e0c41f4a0b9db2385c0bd8cf693e70d345f849ab9ad6364c68680051b29261691f8d7c8d3b1a7472b466784fa199a34aced50d2a3b1247dc3b917e9234e1068213040e3a522d9c5b31ccd224e27e881690b3012c1af880285e704ec179485589fa39ca424c4fd1d21155e67d85571c3518f676c8d9b02f2385a137c22f0c7a09ba179c2e705e520fe51684ef147512162428ff2881f103c61c483d9a86390c6e78e5f000a394a207c40f082635923edc4fd1ca11dbe3b787db1e2e0ed4784481981e62062300c6011bf120e62fd8e649003200474483b31cf120061db83b11cf51dbe1db88008c7b41fc7bb82968283050441c443994aa10e454b41db909a1f7c3b7842115b60cac523400786be18f48a0800703b628a405180289073203c72e48299a6a17146a2480f827e3622400c3b107723c3a3edc3b307763c323ecc4b1095e01d22a9c5510a41115e2a984568f330edc1d88eee8eff2e6c6e0477b81c23d322feced71bca3b1c2fe8d588e3f20a44f9469d8d3a35f2389c0e1035d1a566ab8de3000a3aba333c2811a8d18060bc8d7a8bfb001475845418a8230fa2fdce0102f2361a2eeceb51dd60a146ae45b389fa3992214c0d1085116ae248900709260f0c886459798f219648ae4589888611c22b4ce9f1a95095e072825721dd155e0bb8d9e8aab051c8804531a5f21aca296c2a50229145e1b08fee86fb155c1be436586ca462a274c5bf0a75118e7e28ba083eb07d42aa922c88730ccc21c443f8e661bd437e85fb0a5a103c9734439865e27ca1ebc32f0bfe0f5a1ecc1e526ed0f5e16183d1863a0e1a0eac31d0b223e2421e873d0c6207521c3c9210aba3c92187c47d08f637ba085c11702150b862d28259080d01de03b8cae858b111482a428781a647ac850423187c60f843338028839f27f42a740778a9e27f403b410582ca442c407409b8686410203fc5e1061d01de03b809b00fe2db4568831d039e2d9c1a28b6b16da28ec0828b61151e28ec7f782870d6642a442841cf868a2db4568831d147604143f98b60820b3fe43958f390e2501fe04d832900fe2b3455e87d9159e16b42c885fd1f0e1d0439e86f50c621d247bf9047062e329c2fb8ac9111a41340f28ab7046208d41bc83d105c101fe04d832900ee04145a3883916d217f47c487410dee073c18b8ca7068a0e1c0818fcf02a6181c3f9861316be1fb42a1807f0b1e0b6c59b81cd0a2d073e04d8329020a2da45a385fd1f121cf4357834514723fbc5464105863a026c1a281ce8137026c08282c515a20c745b642c5994e0b145a38b69159e2a345b293590e821bf41c392cb16424cac5af4387993a495c5c542c5863a3442082d1c101360b140828b4915a22a3c5b386050586140c1c78b3909d20e1c7d98b52871f18542fb843b0c824a721c3cb2316d62d9c2d5850315fa30fc23183d3022a1ccc96e82a30dfa274c3008327255e33c2082c09b058a04145668a8b164a4ca42d985f5258a2d7496589ce820b0e3c0828a7709ea2992162c7df039e2d245688b6b14762a3c5b38605058608b42d892ef03d61acc37e8530839f311c0e78acd0b1228da0e7c5dd188e1f7c34a8f86820b248439587488137026c2df8607141601dc0828ca7056608bc83f8387053202fc30981bb03ea234a082c0770fe604145b58b69159a2a2c5ae85f52651041603b87f3039e04145a38b6d159e2a3459b8b5f065e15a2082c0770fe60b140828b4915a22ce45478b6108761814161877e858b))))) (q (q (q (ReplayFast.packedGroup 6 0x22f687e90a0916f0b542f948958ace1e32444c3cd1081220e080819b209d0d8e010836317b5213e3ea925e833f067c088483f84124222406c56715ad1d4e42786128a773d140e28f790a751b4e2df8f708d231d4c7e9426384361b4a12bc83f04ae098a32cc6590e1909362ce90170d2209322f7c5ef24f11a3e93c868e8f9f2ce4219c883156e1f3c4a9888902ca058403b880d08660a52444c7cf12a6220c3588ab691072cd45388b390b5a2cdc9ac87430e7a26cc318888325962ccc8dc8ff891072ce459a8a71166e0cbc2ff81d511b51f8e30488528f9f13ec58243d188921e047ca40cb95ea2bc427384d912762bbc4fe83d1153d023e821808f01950f4652e85ff065e0b0c57983d111791c26304876685e304ec8de82f08da7433c36945a3846a2f1a198c331112a222445b43318fc6225c199888284f31f3c1988279126d15462a885a30e1126d688b82dc8a5b16c429642958c121134407408f811e162a149caff0bcd03260648295052517862f0882a8017002c5a4453d801614f2242c00b0909095e0058256907f002c41f45558016155212dc00b04b50b8600582e0933b002c4ea497d8016325a4adc00b1719252600589e2810f002c043490f801648da481c00b22010966005825891bb002c92d48c180162f7a448c00b225d0a4e00582928307002c0c14255801609522acc00b0ab10e4600583908db7002c36d47a380161e8a429c00b24c5211e005930c908b002c987481b8016478a407c00b108d0a2e005828a8fab002c85747bd801642da3d2c00b22311d9e0058f288ea7002c87f4751801625f23a3c00b22051cfe005907c8e43002c390471580161c52362c00b1ed9162e005858a8be7002c2f946858b224b9a333c129023220ba2f7c6a1147904ce2d6865c818b04d4099801d00d203122f6c37903cd179e010802707c21c6a2f0c1971b850dae1b5882a841b0c7c10645bd847a199a106c31d121d081e103820d1d2d160e79c873f125916064ec81ca8af3022c87b4571869e0d3461188b90b8a267473245098d5a2c9c5e583550a11143e4158e7106aa2b22286c5c50c01142e0cb8dca8a1317147be449590160d3441b4437942a1d2220dc21d181d0e967c6925886d7066418acb531a710c361988926802b00540c881991a45005600a8dfe85f708242de426384c648d200dc02100350abe30f921084f306143ea40a380e2028a132c143101d07d62df81f484c30b2442242118be22aa2097c0310421006e00d82fa824b2b5450e40a380e626f204fc59d086d01fe1a8830c80270684350400b8016004c024c05900be10d2005c07f00160da4606801300921d6c3a98751083632b203fc125013d004e00980a3189a01fa051c01300fe03ac25c8b0c80ff004c1ac807f025e09e42b880130092160c2f7861104c212cc1a8830d014609c46418c4f10f9028e0058369181a053c2c085830ae2038c5ed80b1003a028c136412f80fe04962f6812508d245f41c4412584f2099203fc125195a32c40058369181a179c03f804909fa04ba092cb0d04f2002c1b485790b02160c2f385090ae2143c9c29127055e101c09284cd136a4b949aa9183022e2c02092d3850026449c09281be855f004c5869385224e06fc09284ce84c3002c1b48c0d04c109e61ab80139836004c36285ef04f211a416e42798d8a17bc00982dd22fa0aba051cbe503be450403a80a30f79098602482608027004c60d4261989e002c28488dd12060dac46040138d8a159c13086c5029a11a408d801d1e7e1e3400989db144a27ba130c35504f209842bc86c50ace160c1a6831500d6086414c8bc9253201243d28c0a862b1424287938684f31b142b380490b0217b4264817084cb17bc16e42618bde0b7a097c00b0a1244cc46d4049813e0124626812f0092027c2f785090a1e18441ac82db04ca2f9494a81e700ba4164429835116ee09846418c4f12ba3242130c5ef05ba45f41304265813e17bc09782db05ba0124005836904ca0984606909318a645040ef84b3234909862f782dd0bda0c52097c3570093027c00583690bc216042f685ef0bce15c4287804907960984097827916ca45f420586110b1a0b6c65f90db23f509e6130809f0092306c234868484c301240978af904c22d9a097cc1b013e159c2a7809f0ace0124097812500b225242659166825f027c2b382788093306c04f812f0ace01242558bfd16ca0534257881b00160da42f785710a1e0b6c8f8806b23f602a4269412f813e0124097800b06d216042b8840713b6306a097c5ef0bda178404f804904ca4a240a6800b06d2290c606812f230e46040d8412f813e012413285ef0bda17849448a4300160da4606812f0bb61fc41d2426580160da407d917d0929012604f85ef0092159c16e40498e8e206c04f800b06d216042b8850b0a1a4c5c1328c1b080e133c0928047009229e2132c5ef0a12143c132808505ba224416f4495981a44a2132c7470bde14242878b6705be0994448916b03ce007403784948e8f027c2f085ed0a16143413c8567095e2be45b387470ecd09e63c882789037184404f43a5883a32b204fc5ef0d8a0e94586809f06ae1ec611082da874b178430986c5074a002c1b485e10b0217b42f3857116061ec42039139024a133c03f9157092601dc2698cb109fa32b23d8c6c50bc2) (q (ReplayFast.packedGroup 6 0xe9481284f50e661bd42e5821500fa20141a1880880fb0f4c36a83ed0c2e0f9421684d319564a2c2b6807d09c622c4122822d12fd1b6641185ee8d1f10cc2f7873d0c624094411468589de23d2219c09d0bde138c21944178bde218c27d85ef10c61394480409d8bde0274255841709c613d4471441792021374476409d87ca10b42f78629013a240463684e509ba043c43188ed0e12182440887610cea0cb40cd8e70813b17bc27a85ef013a138c471409d904a18542f783d30b5e18a42c98609088231b430d885309c613ec32d838d114220dc36a86d90dea0fb420b86850b96150c04e868f253623e241bc74126b2217a412c5ef121a208e27188fe903f208c23b43a58b260e94812481391e2447443b45ef91aa235c46685ef09be23222f7c3e51026133c269842d119a043c2c984ab0e1220442f7889b11ae16b44fe88ab26b20cbc3a18741256621c437a85f5064e0de4467481387ca10b4466810f11ae137c63684e711923dbc8fa844910c61824405c1630fc118a61f2862890130614396880911b5201647688e90b5a22b440288eb10ea1d0c44e45bd82ba16f2402c89d100a23941ec90712596239c2a1896311152016405904106862014471480b91d622b444e85f525c50de682681e5111a0de443587dd8b0e1f72404c89d100a4d640b889fd1159201627388629007135c59644f389e625e45a744f389b213cc12647ff8efe2ab23fdca011412138c4fd47f9814e1c6a3facdff02f2360237bc7d50a311a6e3ae8c108aa3397427e8e5a8a7f4dc45ac84d51695121603990dd0d350d965768aeb06ca28345749063153a12147bf872b1e3e4d6452d448586ca28348318a9d15d62ba42d685f515ca4b2c4d2874314b50d963fc8ae915d616442a8854304ee0d9454e87f508790d9630386130c3a0b244a9880f219e14fc24283648aa3296c2a88a9d066609dc57485ff15d6075445d45518ff2296c4a98aeb039a2ba42c886070bfe0ce47d388570e820a9437b89a5241e154457247f995ce1fec5738ae90a8a2b943fc8a9d0b5a49bc4d28229054a296c0f583391ef63e9a3fccae915d62b9c2d68333013e26943ff85430a8a1fe23ffcae70ff7258c52d40a188921e0405047f9a0e22b923fac31d117515765988b2f0f9e133446c855d156a29bc3fa84e712a11fd61a1906320820c845118faf1361157618e8a6f0bfe0cbc16189210aba1cac4bd47218afe15dc07087208fdb186c8fa917f1f02110c2f9809300210bf616182fc859f10c439f401180220b3a3f0c01112c9071e00881c68fbb004449940b9802202e21e8c01107a1168e00885a2852b004414a429380220a4a2f3c0110bcd16f600885bc8fb7004464d449580221252238c01108e1115e00884568fb300443ec43ef80220fba148c01105211026008840882eb00440ba470b80221c2a1a3c011068d1f5e0088b0086bb00441ae41c180220702158c01105611f4e0088bce84f7004413d47d180222182108c01104211f3600889908f5700443d547c5802246923bac0110ee9098600882608f0300443c047c1802220da261c01109851e76008881e8eff0044409476d8022202a3b5c01110091da600888028e5b00443964675802219d23b2c0110ff51d8e00887f48ec300443f6475f80221f823abc01122d11d3e00887dc8df3004437c473980221e7238dc0110fad174e0088f9e89f300443e942c780220b1a226c011089913de00887d08577004415d449180221f32218c0110f8901d600887c080bf004438d4029802200a202ec01100e9016e02d8ba71579016e3bf8dc480b3004423681170ed5012e16183608093133c38a84d2808f133c269871508860b5423940458fb6393a008c01100961d6c008804b0ff2209426e880880330c841ad4017883e2ec2008c74f16ba47443ab874f16ba0044024804b0032005c022876d049a174c0b584cd0ec2000c3b2841f107101160088019002e0114023873902e606c2008c73900b6016402e805f0862004419087fe8863016c02c896b037d012e02580470862124427b4431886213e47d9805b00be1ce425b44f7830a13da27cc18500b6016400c8017008a011c0b681bf0fe110c60c2876900be01642188047008a2c3c3b1875e89ef13e440484f7104926ce1c882dc8fff18243a7936916ba17c416e47f98ff21d6a3b1c4e709f61ffa3adc0770499163e2c792f08eb334cc0c38df68eaf1d8c3ad84d909be1d6439c875692d70d4488549698b3a10f444549678b5e4baa167c107059e05aa100c20104cd055e0ab81b2849f093c38c92e88c474bd431149658fc217ca0e3c01f0fc2071a49dc31d25ea25ea1b0c22b06360d8417e4933846a168c3628bce92573404679827d19d9247e23683ff18a524460c8818b1bc50a7e14f827890cf37b40c38d628d2303742954689811649322e7c069121d145e348848920b909364b3886712d20934499831d0b9e247c28b892a8b9f219c4b4824d12660c744b385cf122225ac2d692c51255173e4b492cb12ca17d4433824d12660c7449d8966849b0934831891e849b25a44b5824d12563e9c39e8631208e26ca126c96b1222418c48f8967054a08a44b48867063e254c0e681c3049a1a242e7892b1e3e0ce47c449b3a4de25924a9c32110b924ee495803b235e25aa46dc07710cd18ee1db81430c75) (ReplayFast.packedGroup 6 0x4614638404f8d721b0c0078bd3007e01342818501078220ec101805701a603645d58c3b02b6013c6434081829e1b0c34380f500a6114c35e86c70d7e003c5e985030a0203ac1e5805d1152080c23c854d055a321c6388841010103d60078bd30a060ecc1d883b5075231f463b8c8718e2053c07588890103460c6138c55040a3082029c6b90cc2003c5e9805318f22ee203ccb9300f2472c5d540538d7a198c019800f17a600fc02685070a0a014c07880fb0c5602045f3405380a631f487a8c80816b1af4331800f17a600fc02685070a0a03dc3158081810201ec5d58b930bb606140d2812118ca0b9c62a40538cfe1b9435e8663001e2f4c026847d0942052c0078bd3009a13f463b8f19030a0d4462a812705ce3192007c04d16fe141c2828501016a31ac603800f177203e488b847901ea31c4860848d091631f41d9805306e21b0c33f867b0dca128427e8c77077e1f944ce82030411014e0078bb901f2014c60340f5980e003c5dc911708f203e405a8c6b0a06140415686c90cfe1b04029c45321d5003e603888317ce051c05a8c6b0066141c28280f5043606140d08bab007a0204315862d0d7a19341ca8c7d00a6114c00788a9147e0f0463b917118e1003e05a8c6b0a0a00cc603888317ce03d410d81a1175600f428380810c561af41ca8c7d001e1b442818479090e0ab4638421b980e051c05a8c6b009a140c848847904361b2437282ad18e2121c63e83b308aa128427e8f1918ed086e603888317ce03d405a8c6b0066141c28285010cfe0e5463e848718e2010c1d4862d06de020403d83e517561b345c940b5816a301c0f7d04f003a009435087d2816b02d44418c06816b2f9c05a8c7703de31f41db8185043630ec06c804d16fe13f41a98c71077a0d7c60381a3034231945d5828108261754143864f0caa0f9437386df232e10ac22985c50942321c23c83a10a6e15521b9c4791e850d4e05a8c7703de31f427e83b7009a14148ff847b0d8e1b8c25341ef980e061405a8c77043630ec28385050a06220c0d181a117ce31945d58393050200f40408c710baa430432680f101f218b40178bb8816b086c61d83c5180e1f94441820317ce0d4c0c281a3034231945d5828101a2020405a864f0cf21a0c0f78c270432074e0e98c2086a70f1482c87e483df141c28181ef04fa09fc63281ad1755086e10d8c8107ea256210dc21b180d0a167a18c70843731542818501074a31f41e387750922086c6438a29043e309c610835320ba068c0d08c6517560a147af43538062140c280835306e6013c36743a581d2051c62a8c77009a141c28183b707a62e1402e8c270406088c10f8041190e30841d280310e021bb435f80570c861aec06981ef17262eac13b80830342030a1e9c50507920ef46438c71074a1c0436391fe872b0ecc1ca41d38a0e14040e943af8446174a1d2c5030a02085c1dd854c872b1414280845506e1086e10d849086e7121c6388043009a0d4c1d791ac86a714142818479090e31c41d7839480a71414280837106e62d0c1d383e5085e31da026cc07009a220c5e9813b18a9013602680530a0a2f9c62a8143027e04ec63e8bb917a61a8488b8185034211e42438bab18e2105445e420983a630820fdcd6d032a343a09ecde3032a355a08fc24d0d420d4c08f8dc519ba06542ed8d3a823f0d4c350811f01f609340168dc5007e0f4c8be85111ce6065409e847d1a76022c0b581fb1cb20e941098209047a2ef44dd8e3c87a70d4c73a41fb83f61ba21d2c20f05b238ba1a9c6a1023e482c4088ca882ab06546a9411f849a0e940aa824d023e176c1bf411f823e35cc1a983d3056105561a9824d02aa051c42343539bfe047e15883ed023e0bfc1d2824c826f18243de870905aa0d6a08fc3ed049a0ac408f86a1028e06fc06e83e8823f1bbc12682b1082e037429581bf185204dc8d4849b086600fc21e8cc119ea33fc0178179076e33e41a98cef0426036408f8c66887b00fc016817b02ee035c67c8da31b320d4c1db8d970f16084c08fc11f0dd110ce6b681771995105e12682b1082e05ec1ab8aae882f2a2466543ed849a176c1f690590dde1d5c0a3837e87db09342ed801487d3063c6878177196d055630e861b02a90f4e668817d20d10e9635088070a5603741bfc37f031e062c68d437f9a5206546da437986f20cec19b8a3a86f327b419e8a8e82ab05545f540958d2e0252158c8a106f2222c47e89010b5a0ac445888ff0e8621e41bf92cb11f10dfe47e8901056222c49ac873d0c62411c47f437986f2240427d88cc86f30ac445888ff11fa1644480843d19420c5c19985ad11b6228416193590bfe470c30487410e7a054c1e886f50c6223bc1bf87cf06f2175a158c901197623f41d288ef056201f445f43a5a5922402158c3dd092e233443184fb120109163048441101d0856158822f0b4a30cc13680a903be017204ec1c30e320faa03ec5ef0c52027420b807d18da237c486861507a616bc2c983e5204a3e4c1d28733120a150c36a86f507d20fb42e58369223a22041528245111616d41a289070c0e486426984c280fb17bc03e8685013a01f41f284d1086617bc1e985af0c52164c2778f93074a40942a187330daa1bd41f483ed0b960da440982450efa10b4655407d8d1e10cc20b809d0bde16bc31485930db2))) (q (q (ReplayFast.packedGroup 6 0x169481e8271046a168c08b847084e3169481e826d04e2077c05380a900ea1e72153c2a705523c6a156c3dd081212d4809429f89be0ac2144c8c300fa2422116c26113a507ae7588ec704fe356205dc0bb1b7d061e161822d0b6e07ac2978fcb0c061bfc0c38288850f113c1b34285849a0de408f427988c62e820d2c17d0349098e30c86a6838f009c0e34261865e0b42129c7f51cc5015602a887c848f14943d1422f864a098210dc185053d085e10c853a841f12b433342098b0e1c82102c1a7263107ee2f5853c814701b405141f180262dc20e9c94917d107462dc843e839712cc25a805c835b2e743e841a5912e229418d886c82fb05f418e899282fb262c18f8a56827b19f413c4127a19e099a069c78301a5048e8e38310824304f40fd817d01eb32dc0ca8cca81b709e414f89230cfa0c74493407b926a245202bc9111c32065c6d9400d801a0c6418f8ad280ab015418e831913b901564cf831f15b1010e0098bfb183a18745d985870af60d441ac83571926314414e8c85031a0a0417c891a80632fec02a8c508027004c8b5832700ae004c018807b01ea036c8a9916b230e16940d981bb0085036e90691868087010c10a80830a9e036c2268f3c81eb45ac8b6915305660d6a06dd16b230e169404180db0ef603d407c860b22a63dc4159822f20be48cc95840f98ebe1f84933844c81eb0d7c1b1407b80ae004c8b58031212a461c2d280db0c362fec6498c1d190a0be40d081bb00f609a4074cac701af135c559407b8c3617a42ef858715761264249883b06b24bfa02bc5db002501565f0834b18c1010e81e828d039500c600985db034a06b496940138062381402a803100ae06940098e1f1b72010c1738e16808701ec02a8057029603740188013034a385c6dc803f19a600b409d8043090211f47128e290ef620ec31b8e270406388c06b8b46808736e470f8185008501ee02a80570062004c6dc81a51c3e061423c8e1705ce010e09d81270cd61aac7a982ef04a6384c02180e91c1d015602b869100623812021c20f05b23822018c031008627ca026c6eb093d010e1a8803180aa0d5c02b805501ea0b5416c915708a6307403d8e351cbe00c40268e8f0286445c23c87a51d0a0d5402183ad152a4222026d157009a445a03dc07b1cbd03d602a83571b9e39d41aa8e530696397a03dc20f05b238d202ac05717e2004c03d805501d30a34131407b80ae01ec00980e906b20156505807900aa05ec6018eea81a7034c75d40e986ae01ea069c7831bd60ba476e407b9c86397c03d82e51ce901ee03d8e4300ae2fc416c8e351cbe083c16a8c1d01a6373c8ab80e9009a3a3c0a182ef0d461a9432186770f1e42741aa8e53048e24aa074d11700ad034e0c280f7232101ee02b8bf11cbe0b6471a820f0d422fbc6e7807b00ae1a4473a40b585ce0bc204bc5e308821ef203cc079199902061e7884080f703dc4fc407982f6379a02bc79700ae0d5c2ab8c3502f6331a02bcd7519a6043404b817d0aae0d5c3cb4055999a33cc6698d01069633da029c4312505014616682da809f14a4873846e809b12243b34039804e17b2007cc81001e301c075804f18d60f14865400f980e013c635803918fa0f1c63b800f17a600fc02685070a0a053c0288be701ee01545c9802d01ae01ec316862b0cae191402b8bab01ba017410180530c722ee41d59193218e15ac6384057801e2f4c07b81870169014e2828507001e2f4c0288be701ee01545c9802d007e01ec316868118ee035c0278c6b007231f41e3804d00d6080c31c80530772321a02ac04f18d600e463e8c8108ce0ffc2694051807231f40278c6b00a2119c6404051809e31ac01c8c7d078e014423c88a880a3003c5e9804f18d600e463e8057177203cc017803f0a0e1414040870d0cca19a4316805100f2013c635803918fa015c5dc802f078e31dc0078bd3007e01343e291a304062eac0698f1a80a3013c635800f17a631dc01c8c7d00ae2ee4040805118e2465c1f2835f0e1a1994323866b0cf6141c28080550772321c3ba90d3187630840e884270486471c5c940518a0a140c0284081830a013c635803918fa015c5dc802f029e31dc0078bd3007e0134281850117da2e4c06b86110102315202bc46b241500e66038039001e2f4c0748c070072015c8e58be680af003c5e9818900ad03a65d5819300af0d446324039980e31dc0278c6b001e2f4c01f804d0a0e141401c8bb91902231c236891f21d62f9c5c980f1005a01ec316866500ae048a05ac0d3009e31ac0078bd3007e013428385050c5a02d4332841102460dcc63840b58a0e14148004039801e2f4c07983b708fa13f401c4057809e31ac0078bd308f211fc142404f809e015c63e85050a020ecc1b783e506e2114c05a4057809e1414280805718ee0f2c60380e906de0f9421740e980ae31dc1e58c07029e03ac02e8203076a0ea407a8c8718e21a048c1867703a502d62698c808103321c10b913c80af1414280804f07620dbc5a18c8107ca114c269404f809e301a029c00f17a6141c281814d108231540f88c26809f1b0c343803301ea014c229804f18fa11545dc814b1cda02d45f3404f8d861a1c07a86b90066003c5e9803f009a013c06680e900ae30ec1098c54809f020463b814f0d861a1c07a86bd0d8e00cc0078bd3009e) (ReplayFast.packedGroup 6 0x272426c89e0841b103c12f41958bca183c1ca4193832a34ea0c6c4e509ce0dfa0c4c16f16a203ec8e8407b841a01ea018cc0109061714018818d1a5e06245cc418d832606346dd4031890630042e288670061112e1658431099d10fe26684cf088e11142d285a30b1510f62668ff5099d008e4498b26803f007c01185808873284437b8bcc8867186c3ea868902d510be55984dd158110ae8028b4c884f35bc0bc8db8829b052c0a64417a48a270c92740438f72010a20ad1cb002501360a182130099104e4c7899509c626321f7c4e307dd104653e84d51509066e0cd886e81ab03545084409a47a058414a40f9804e007c07c41df8e76156c0ef91e687f73b4427e8ed287df13744e043eda1aa34ea1f4c7a919510f9625d878084a7094c176882a87a7052448143c1887617e4131432389ce138447642ad89960ab200ec023003a1f5402f424b86820c8c12543358052113455142a99596171492a40eb879a03ac02e426d946a33ba12fc3e701a6279a112ce4b033234d20c5c18b031e347a10fd0630349080612e821f08b5078e12e8512838f133c15484cc83470ddc02941a186760cd4525419b858a21ca06ac6ad07f620e2051c0d5049212fa018ce211c3a1714708402581ae0d640dd81bd030a11e41ab83510c1200c440880a30c221f640f181a3040202cc0e381a1099a2194224815f0252058c0ce8e6d09321fdc86e819b1e8a00920cdc45d0d2a015467e85c50335080630485a50402077c1124201843208047ab41a3814606f43ec80d7102200c4304835706b206ec0d18219038e00942d2826d0403161c100402586a206f406b80b3014612bc3088811006218241ab81bb004a20b425184cd18f608063de82e2804b035c4088357004a43ac17141e3837a028c3ec80d7102200c4304835106ae01fc2de872d0166112c1ed84cd0932437420241a38c120d441ab8739037a028c3ec835901ae0d5c1a888110c22089486e81cd0062077c0f180b304020cc40d1922d0d1647f2100c351037a035c05187d90c220d6411281df0166078c4088031052e216c0ce88650909068e13c85bb063e426c1008733075a10e43469309038615144f840a38c12035c0dd81bd0926443422b85aa8063035c018881109a500c60d0860906a202e41ab847901ae0d640de81851022028401882dd05c617c491c80a30fb2034c63981a51d963b641798de68063482c01841a186a211e406b8359030a3b746f58ecd0276084c17a86a30cc62a4c3868e1f1b4a2044905419b976206942fe403186a20d6426680310e8d03a6017881881af0d5c0d081a306b2097c14b80d701d20cc44fe8c6c81d3066c35883c10342068c1ac825f052e035c3ef82790c120f441e98569063a0fa419c80e887a71fec27f831d065e28cc0ac8e1505ca382a1dcc60907a109a62bd92d0846308c426440d786ae06ec1de81a103460d6412f835703360ee430483d1052e035c7088a130c65035e35883d107a60f9406b8ac326722b1a06bc3ed01ae09a21f6c4d925250fa65288a5309b229621f2c159063a2c6c5ad43d3852e355c7628eaf04fe18ca1dfc5e718920f8c014425f86ae0f0412f8a1f10d5097e1e0835704be455c16e82e30be2028a12fc3c1025606ec0de83be814708648678f4507de028c12f43c186ae06ec1de43bf8c12196c1b6821d0f750ef60fd89b4877331b40d182b1020a04a440284df26850ed670f8d0102f63baa1d6ca9114ce138c54343ab89fa36221d4c07300d61ec402e43a581d614aa089cd851b0611ec0894039807247ea17cc2f909be289a0a6c14d03810e8603e88c4872b177c38481c08727203c14987e085e7084c17943878c26181c607437fa6022b8a1bcc37f032e06640c88d1286e734b40ca8db883b315bc62f407f84660b2403f416d8c0e3d1204bc233186609ac82091d103b20d0c3508baf06e629dc04b860d0c12082c0e084d308a611b42168b1d0ede2f040b6855105ea1aa478d8033005a337a0b6c76f163a29dc0b68f1b0c7e1aa417a8e5c82db2e444184097a47a03ec164861d101e01240b681c1049a1a6c04b4373859218741b8c60f1365076683190ce82db07640b6808b24910766221876d02ce3cd426991f503b200a21b1c23d0d3d0a2626181568253112430487810e52186c2f9885f05960cb41e881630ebe0b040af815305120ac44fe8363099604a4249849917fa12c42b384af0c220e6c17187631e8a0dbc1b8834511161c9c35a8737208e24148e188a286e3054c0c2835b033a0fbc14b869518e6222c0d291c3274d0dbe15d937e8253112430487810e520ac430d85f3065a0d8c26582cb07a2058c3af89fd0352455c094819b040a0dbc50186130efe21541e1835f0a720dc4171911306aa4e0c14b843510f6222a1b8c3c30442460c4488f5d221e0d6a1b7c567095e121c171835b0aca0aec48c43638c120f44050842d102212ac0d4819b060b4dac739428993fa22d448688a5065e17fc4848f890e7a1abc144815306c60984182888b062e21fc1a282b30496472c1ad428993020a221b1c90d116a470c452435389ee0d6a17cca3309aa28aa030d20b01f6471c956808520820182018c031192505560aa8ddc85df3bac6f381931ab90b4679083810b423eb464a840a858b3ecc63642a9899631b2138c32f058617fc1c34235858a)) (q (ReplayFast.packedGroup 6 0x46fa068c0d1058a03c40c880d106b20ac4255812915ae133c4578c1081e3034412280d1069e16f407884450c1e203a078c0db06b2071c0e040db869e1cb41a7815d06b2036a068c34f06b2034426681290322057406dcf4124fa05948188239035e1e1c09840d181a20644825834f02ba046c90a809b0f0d0346304834f06b202e41fb8e691cea0cc4159821f065e4e9a05ac279063616ea049d11b1eb2101a03dd11b0fe63dc2038c2e300a20b6c435915710ba01c41ac834f17de024c0d78863069e0d647348e7500f60acc06d409380260cb473a40718596455c1a7835900e20a2453240718bd617c48ab834f06b201c4165828880e3046c03480710f46455c1a7835902d615e404981c10e0a448c2028e8b0cda1072047c1d7224501e6377905900f2051c3f281bf0eae03741a8808f22ae063c43181f106e501e61a8808f00f204d47b7846080f30d5c0478013031603441da8a0b016a01e46dc40b5816a03c407b80f321d635d2068c013031641643778359180a038c3e2863d062205e40688ef71bce3b2c0bdc47d05e503460098427126a05ec6968d751c2603441408a0e82f703dc05a41799dd636940bc8e1e826b064415887c10fd503262d18c32811f21941f4408d87120614266845110ca0d3409a880680b3176c66786ad00231a8418b86910022086402c8807011e023498e807a811f201c18b80df127e01ec159872480b30d3c008831704320c3402c408d8bb62f545e88c4b0e7e1694047405980221a442ed831704321a8402c8c4b17aa328403d818d18b9016634885db062e086400881c513ae1a8402c8ca100f631740bd84fd1c020fe406440598bb62f545e88cb30e7e30cc2d28209011a016402f84cc861b176c3b682c9099a133c189846d0aee032434b42198d220c5c10c8fb706b5086610c86f08463338427e8ce284330c5c04580fb02d60c2436e40118d220c5c2ed8bf11832022c07d8011005205ac1b183170431030e90980c284331b74378417582ea47241c941e186760cdc4c4413d827a0c340f0420d8f3608343da83330f9108363cd833906561f9a0fac32115a106b6210841f15c104be2c88595064e2782082c4f316b204bc4b9407f80e60ac403f832310c501fe0398191007e053c0de834306ae16f40ae823d004204140fa807f0246071c53981ad096d07d61ed8fb30e9e400c454410580e606441a181f5020a133a0fac35700e60644385817080e701cc2a7408183ea0e8a039c073007e0202039c03f07d206f4039814f0a9e3ecc0b183dd0f1a22a441d83c7050e11aa085c0d307ce13fa040c3570fb501d64fb84df13d101ce03a83e9037a459c06b8185007e0d641a8808100e6072c2698219072901ce1f4803f16221e340398075037a459c06b8359041a117c2678231033a042c1df423186b200fc1f4807701ae06f48b3807500e61e34588820d099e186c233845f18e647440c281b902a6057c0b187cd0746181c2388891046215049cc85fc8463137c2718885154e470c530420d873a1054106407587d206f406b803f06b20d140408297033a030410c81cb162201d408582310a9d086626984148103053c0408471042e086441d447186ae0b8a235c3570fa50fa61f4879483c3086c0f04463804210c414384cd237d102618d8b18880725d41efc37309c609321ecc41f06e50ef63a4904721360c744b6891724de24da1b9c373129d0e861eb886286e7218c4a6892906e60f5c48e4373929a252c2c883731262327c4314373929a252c30e82c912523e9c39e863116c6250c3848790853f1d646de425584aa096404b40f98812182407c4191853e20120c7c18f1a5a06446b0418f8332063c70f418b83160dca1b0c2cf00fa242a167c86309ce0ac20c3c70f1e3e4d6426c889e80fb0a7c40283f7114e0b0c167888b06620d841ef812910c6118c03e8543120a061c1ec890686c30e8448642cf87ee229c161829f100a0ac448682cf120e100c4408361065a0ef2201d2cb120a151420142cf88d60fdc45382c3121a0cb416783a186c22202167c2cd059617ac2df82cf074111ae14f880505620ef63f183bc88c701f494243c18a020f0222ec5a5207a1fe4014445b854a259c46a429f853e4d0c158445581520172226cc4b0989103e49d841286bf0b34165875f06be1f42192c6dd203503e630e832501f101f645383df0c360c9c485890d00fa100c46285430a8a0f7448386071ea2184c44589b30be2217c823872b1e724aaa201c2b1121624342fa85cd11ad0f7e15883bd8c6a23da1bfc3390ff5042e166810a86e32a6c55284e315410c3e9a482e28293445c16e83bd029249e209dc13b061e37d209dc30f09023c4a097c4db16d500fe01f8f3f08d2183c0de87ed09d902ce18e89a8807f02cc1588c4d021e060c23480b3189a14ac06b835906a218dc3078611072223041968f011df637ac7668edd1d323c1c06c803f0276171409742378a7e315a059c351038a403c05941c588d20dfc52140b386ae18dc1ac81c501660b5c11b93330b0a0dc211bc40d01560f7c201857306e102ce1ab8359038a18dc2068b9f0a56035c38b80a7016507161a88c290a9e0dfc234841506ae18dc2a7837f0ab211a426083e12316045c2be823707c600a43c080d7030a45e443581c5072b305c06983e70e3d0dfe30d818284bf) (ReplayFast.packedGroup 6 0x18c40c781c70ef203e409481d589b221da0e3d09b09c61eda08ec11d1559063e822873d0c62064418e909b031d063618b818d0b5a068c15287fb073206fe04f89f48347104c2ff90450e7a1abc0c781d503273fbc4c3418f89be26620c6c3170a8e04bc0bc818b8e921cac79c818b081e26220c5c2a504560bf44fb4179a7162782088c0470f2a044430483df126e0b24429819e8223044412684030b220f7c497818b12ae026c431854302f20ef20c5c7e305821824224878108060f7c2fb8b630e563ce47ca81530812245c0c587031249062e126840307be4b2c4b6818b12de3d441b98f931281062e2018b630e661bd41ec858e82f31ccc37a817882fb11244ff8a0282f34bcc1b9417783c2104a07bd04100321e1c07b80df03e504e617791cb1cd100e6013803881d304e407440f7864203da09ec21b027905760cb8192803b186c00e414784821f0a09bc1850cb1049e1f08286820b0d442b840f9863625a202ac8b7197d011e02a804709de136458f409b89562b5a02acb6b008e135c595404780aa011c17b8832808f0154419809b008e03e45a58b6b09c225ca07cc105008e221c1eb8190813703e40238077013604144438271008e2d2c26e8b2a8137011c04d40f9808e221c0c8831d01372afc9638ada80ab221c09b896100aa03e4443809b02f9015602a8ac5026e258402381050686418c19091d112a6445c093405580aa0bdc3e58b5880ab2d6408282c3008e2cfc30292a300a904de4db8b4e81f3051c5624047826e03e402382450ab9051e18e88f2826f011c5628105110e2d641eb88f2808f04140a3812913fa221c0238b6b07ae2b32023c15d13fa083c7d980250892186c30487150956196c1dc8781059619d4309885907861ca451e842d008e04dc2d9830509ee25720aec9fd01f2221c59d8ab907ae04a20a3c0f9028e1f3c59d84e712a9051e25588110d423ecc3048a3d0c25041654b89eb1515015607c855d110e3fe48438b5500aa2bda07cc0f9028e137c0bb815d110e041418e8832820b05e4082812902ef057444381470316063418e8176831b2d5c07c418b820a03e4443809b09b205f6479831f138d05e607c8147243e04140ae888713fa2afc18e88e882bb05e40a3888701f2420c3958f1f02ba05f47d384d9146105f62cc80f882bb051c831817d02ba2a020bec0f9110e09c45ab4179828e221c0bc8271106505e607c89eb028d028601286090fc60d6c01080a082ef2ca407c415d828e13bc5344147820a221c0a3809b15b6242c0ae8731253905760ae8b4b0876051c193810501362b6c443890b063a003c2fb8263152d0576082814701362b6c443890b063a0c9c2fb8025152e188c9708a46828f221c2fb89df028e2d2c54b815d15b60c6c11585150e563ce4379815307724d145ac415d828e2d2c082834305920c8430482c6828f041407c8479028e2b6c4fe853e828f277c48588870bee03e428a87310dc211643958f390e661a34115831b087616742298615152e0b0c1e0906d0de62dcc592817725720e0a082c105028e05749bd815d121605740a38105110e17dc18e8179021a2a5c2af905113be1ad4193873705c618840f28c3c82f30414443831d028e05fc2c1866e82bb03e42738147820a221c4b983a112590416419810481f3221c2fb82b1028e0574126875b16d603e4566831d0b3505760ae82b1110e20cc18e8a8b1f7241420a3c2b1110e273c846872b1e72051c0bc8b6b1e5a20ca0bcc14702bb06140824147828e28dc44382b1139e16742fb824d0eb618245b5815d169e13bc58f415d910e0f441a381531516189c5664147910e0ac44e7908d0e563c7c9b78b6a81cf3c9c0ee8f2104420e042d08147221211dc22383cf08623eb420580e710d201720a3cf2703ba045c21882d080ab0154156823680ab091422083811e4e0154304899d226d015618583810b4201542a98f271e8a11e47938f2104420e0422984ab226e0df408c82d900ba31646378c7f1856033401981430766010441f40eb875203aa09ac02106b504c673181991a7103c62bf92050c260f0c0ef40ed8756361a068c35501a217ac2f287d500420b240b9809124be17c41ac8bcd05ae046413980f101da4374807879c81e30d540688359069e10341bd84f701b739a405ace7500db05f49cc80b506fd00862f883dd059600842658f1d02c61da41af808f01e100862f883dd099217c41a782cb0ed20b341ee8359098201b48ab811b25fa01a41aa8869004101b62f883dd09820d541658769059a0b8c3b8806d01b6023c010406d80da01a407681a306dd036e2f8835501a20d3c1ac82e30ee22cf41ee84c105961da406d85e5057e1dac0988205026a1ecc02e9003072e123a09ac2cb13720d543b480db0be201dc5e4835906aa1a741a7882b04f205242a1830f075a023c1728a2d0b6504c61a783592531008606881310be217942f5802101ee0d6415b82b3222a04d403384cd0d5a1f4423481190f76184a09ac4cb00420acc88a82b7086203441a78359026a014c3c49157216606dc249828d00ee16cc02d817c826b132c15982b7069e0d641fe837705161e248ab81b68263008409882b3222a0b6c0d1937e8263008406380f7069e0d6409881b722ae0b72098c34f06b2132c03381b481ef0d3c90a809b0592174415f40f1a616)))) (q (q (q (ReplayFast.packedGroup 6 0x22c58b80c50ace20341aa8891116e0c147398539044a094410381410a222734374401d8002044406c8015097a132c30d84190c120e4c0be808b003a48e403d81010c12280c1ee82930d3e146420380530c2616943cf935503b20d5498f40d9868200e200ec001002a04440078611096212bc02390d909ee0aa2000c00100fa061400784cb0832011c304801d009619d40e28611096212bc6398455020900763f182c1256a058c30d84490c121f84023801d02a627f420c835b062e159c193880d112222dc84f877f091e150c889814104a220741029383083608ec6318b090f760a5c10180b70f9e040c3ef85f7215640bc42887fb023a294a05bc419084615444e68f72803b00843f1400193fa003c265861b083201dc0a7819300020114023834f0042108c212855105ba0b6c0ea915703664d3c25e8771108a25f43038f45178215444e2805b050608c2000c0d905461064007814f00ee064c2d989fd00fa061426583dd0c364b7c023835b0aa2107c21181c70096075410984bf05ea1a8c354864b03ba183444c801d08ba179c22781ab03522e1c15391b3005e000407680b700aa0ffc69e41dd8b8a21220c9c193008d0756590915704c9064e0a78317032506fe26f839913d1064e03b841f001e27f403e84cb033e137c5838a6d15662cb424e9083087617dc30282c30c323054320414f8c1e011c0a7834500ee107c4fe807d001e132c30d83d3033e06cc9a78153108a0b04010835b064e137c0c5cb0715662cb40c989ae829f01dc26580470846183c30881c50f1a003c30d8419029e0d341a783d312721f6c4e581ab037d053e2658f3f001e183c30d83d32531003e023818b00fa27f40a780770996107c1ab800e839f27f416e88b30fb617c416682cb24f2174c0b187bb0f99003e007819f954e2c4c53083d71629003e26f8b0714da2acc596860505860c74007838e810f1004043418b86a2053c1ab84cb002a482c088812915fe42441ac87d30243005434f811100fa0244042808b02e204820a7c419004a132c0718357002a482c441909f05b9038e1ab8025022204a40a784cb0dde1c8c30d89b305960b3461486db03de0374071905906b2112403e801507262bfc0be845d0f121684029881b0da60d44090c21b024105de03e811124ea146486c92430865059e21084e10195058656f87ce82530d4401cc16102ee059c0b48129030a416430e806506ae08f4014844f059240748e8895312fa15dc01c920a82ef04a40c2816106ae0622094c01902c206141aa823d20c6407482091ed047e0a5409484ec82c3061400a40c38652064483180c302c247b400c41618186022c194823d02ed030e194823d018604440b081778322418c194829501ed030e0c8906306520614061872f06b641043c340c3a0c6030c0c8818b033e05dc18f807c833f06140324191833e416403e90630222030c1948357047a4c7480e904123a221740c4822702ee482c1d281cd03ce158c3aa8190833f00940e74191935a4cfa0b8c111010a022c0629059104d04a61aa9111222a03160c2807d01761a841b540c38186292419b8a9880fb011c06282cf018a01f408888ed09c20ac2062c07d032227f40b8407d818a182405c807d018a04a415884e3119502e61a180b8818b182415883610c3a0b24831832123a202e438487e3111613e43a3834f099a019472982a503aa2202061c33d067627d2046c16f002901e619381e506161dac3a880712226117202cc3410185005600a819e8087133c0214015802a125402c4015802a132422487ac80b30054624807902221fc42648449098a186c0c8808d00b100560ee861b022212540ef8191002a063c3f8834d00b100560ef81dd02220abc062801483bf179c1f1875f0c361c2495a41dd80f245fc1f2860907c64664848811106a20de204bced11e023b8c6f8834b1c4d01961648065064e0c92032c3270c3a092c04b816702d2019411787650c0e170412a41d78c1e17ca0dfcb8f04162c2401789cd1ee60ad204bd04106120d441a783270222187404b86cb2492133438484ec815b1cbc05686ca83373504720827f1ca106661a28352832717dc204418f900e06cc088418b945e370a098c111026249d410285db01f617820aed24d10d21cba05dc3ed02ba066468a409f8442156a00ac34d0029012e08880bb0686027c1948b6d151e274c0258ad0813f0d0c1a283290b5a328403b8187013e104c4cd88431305027e2c885ad013e1fec52982a50bfe192442b87cf0a86026a0c3cca10bb102ee0888343068a0d3c1948351069a02ec03e93991c92151c0bc8591031503e64f08a4915ba2a642ca8fef0d661bd44b38b2c81770d0c1a2834f065203e40c780bb0b2a061c52b90450e821bd44b38ab0830f063c7248595063206444458129030e116a05dc18f0b5a21fc20989a104be261c82291c30e82054c34983b9164618047238f8522d6445c17481e90175063e2d68591031e104c82287410e7a1bd4318896725d22d8c0cd897b132d063e2d6809f07ee0c7c72440f98b5a0d0c1a2832901f2104c15281bf0ff503e61a183450652411439e86af0c6203e43a4818f03260a9490487fa8327064c4d040f986860d1419480f9031e071c4d0825f130e470c0a983b909be26fa0e3c2a506321fea0c7c88b054a21fa07cd0450e7a) (ReplayFast.packedGroup 6 0x18443e280dd006209bc071802984364d9a00fc351000900760048111003a00140948ca109ce4e62004c005004e00940794005804e015c004800509a62f3490d8029003e130a014c009000a134c02b8bcd0eee4314072921b004e186c41080650c1a10e2002c01d00c6009c000802f000a015c25e91d1005100be1fc840117e500a630d8aff05ba03140ba81070c3e145c93c881b21921e4a002c057004e018c1ee80090c36057c0b1802f00fe007c0148005015247a41ff846305ba24f42f292790a6603c2002c02700ae057c0b1801d02ca01fc00f824300d600bc0c28063000212f45f983f50f9a1dec18a808703520b740a882e30d3a49e48c18f4f224a03345168c23000a09fc5078d68810f1dec43481f280ff0614025813505b901ae017802700ae018c00084bd07ba0074304848f0cea1dfc080806b17e6023c1ad406b87ba186c03580f1127901ae8f7835a805f015c0138163030a018c25e861b003a4724017806b096201fc1ff811d010e45ac02581b6810f02a492387d880ff0f7425e90030c3605940b18845030a00045f983f5178a04741ae8127201e194486e808f03923f840668b87009609ac0f282152706272c34e8bc300fd01ae01383dd00ae018c25e861b02c600bc80180010012007425b806b10d22fca03fc8b905ea021c354406b8012009c02b8063097a058c1718f3f0f1a00048f488d101561dc4121835b03562c240464063804e015c5e6808523ea1f4a004c057004e186c221800909962f3423a808506ea00be8e487e08013015c013801d005e10b45f990c52436461c03480cd00c6207c035815f000e196c8c4807701da34fc6e58e811d060022035cbf3022202b4587406380ae0074017842d17e6486c12190c5019a01ac8c3806300fe009c22184ab08ce023602b8bc9003a2fcc04280270c3647241c981b7174a0d1430889cb1272082c0468ea91aaa3b040d68428811b2e1c5d282f50d5239fc78d40879e3615242a58aad063a2dba03fc2ed17e625642c6881e80c7009c2218062805f009c221802f00c72f34057802700ae186c0ca87d50eca3e02017c419004e110c02b861b005e25f4308881f0282018c1ad830905c64c0c65e91751ec62bfc03b81ab068a107c21280450842154449c87e9042602da031c34f04a6030c1718cbd22ea3d8c57f8077007b10840b4402f804e015c017834f04a6030c16e809b0bca041c93c8149019205da017c05708320d6c08290c5230e03347b48b8f10520ad4017813f007a0bd43548f1b1cfe119c7b340579422009c02b84d30002035202bc01d14221ab401384430cbe17ec78e918723a20b742f2898505c6015c309881f02821474489859f1932090c3008707097e064c01b8c9f0ee5015e35684b3096a1844617850d0f4d009e00e8057004e284435684cd099e0ffc06a840105ba0b2c3e382e30c221e9c0f1850c804f015c031818523a20b742f585e503aa133c03f804b069e009a03fc2dd23a2041c989806300ae0d6c16e85eb23a217940ea84cf099a0b8c2f8815706da18443e38a3906f60dbc40e854e80af018c012854e803b007402b8063a3a2023202bc01d030a0b7417185e500ae009406b81bb037a01fc45986130ba60d4422b87c71e8a13340698d9f1bce3bc42cb405785ba17942f582cd23a2061400e81d5099a133c02b804b069e31cc22e802706ea1ab43e380a90395015e02b801d05ba4744166815680af007416e85eb23a217940ea84cf099a17c4166836d0c224c0c21e847314721ab41fa878900c606a41ad91d7057a16cc1d7907500ed007600e82dd059a0b8c2f280570772009404381a906b6028401091370cb632f41b64087803a015c1dc82dd0bca17c43c087290202009417189fd0c36037c24c881101920e6c26983450b82021a02bc01d00ae03ce0dd81bd00fe073a02bc01d00ee0b8c16e82cb00ae037c090835b01e6130a090c02116c103ce16e85e50be21e041a784c923d216cc3088bd681bf007416e82cb030a2f343568dc30d3a0324025834f03560d1463981f91c7626ac17480f305e1032616e835b036e008459e80df09a6072c0a881ce80af007403b82dd0bca186c1e981fb0292070402b86ad0b6606a409a875c80af0fc42d9401d8222032402b801d0d5a176c15789a6803b048402b80c90222186c25e8fab249a022c2ed8dc3032e0074415412180ae03240888a11179a3eac2ed924c80af03241a8811102520b74166909106b2015c090816a80af04441a8909100ad032606481ef02620054071c8111432134c61680e28263182422481110f02131c1a88138819339a400a84490c12186c0be80c90d3e2bfc1c9813105ba0b34048808b06920d3c0bb86130a72432414d40c98222036401c8309009200047328c5b02b9009e3ea8067109e032200fc027003d0756508884f1799071e2858e708087186c02141b3882e49520d6c8fb1dca0ec47704193835a2bea0b4c0cb09be1374571414f910a288208ec489090e049c080410383da01f2080c61b097a202a062c11100fa05d4042808b1881014e023861b002a044403e84190176176c93a810701f625f40eb82dd0a1e0d5401d81dd008900761a681748003007400083e8803b000400a84bd001e0074029801502d2186c304839280a711e400a81110c36106434f8349043618241c9817d010a)) (q (ReplayFast.packedGroup 6 0xd3c97e4017868a0d6c15981c100ee445c0db828f01f61724145801707f210b2007c077000a445c004800b001e0d141ad82b30572007400d8613036e0a3425c8017802e16ca010c0010079005e0d28017020500760e08291002330740c1400f800a445c0c28009001e00440a68c1d03822fc436281831366184431b84b305960074010834f05761c72010c43109660d6c0259333015210d200ecbf1185e44d4410401ba166290c30d86c480230014004800f222e06c40c2800900220d6c0258cb3001e01dc00281c50c26006c16b8049003a007c5ea8bd1186617a421f844f0fb9007604183f107e6043c02f89450be5006e002800900220d6c88b81850096003c969826a8023003c0048005222e0d3c0c7400f800a445c0048011219a0704309846d001e0f2426684d30c3600741ff85f300420152008c005030a002400580110036003c8be91e90c260f34891801f86b6012c02a857314a9006e0c2814d038239b400d835b0096007c65984c2803f03ec47080670e3615cc0e9401b87960aec40a87ab01a21742008c00900160014008801b029a070473684b3025a0014004814d1cda07042ac87811f01006e0088077000a445c004800f22fa29dc30988990786006c30d85f3133a1544522801d0486007c1ad80450356297c46984bf016e21ea00fc02105760464269401d830a012c0db835b0f0e056a00dc011001600148be861300ce481a008c00501f6445c0c280090016004400785c906ce040447084cf12b6169402581568023001407d8077222e0024005814d038239b42ac8611096600441658715262500463e6808501162084745840d05760d3c4dc842101a602d42ee89e4801700240058011245602e400d40118016002430e800502221a8406c801105921c243de8069003a4084407800f249100760058011059213e2008c1110072004418480148023002c004861d000a0e440e08015101e003e2328bf68017002400285e50c12181c307860d0dba445c53b801100de01a40ff801b022200e400e834f062601640078233207e269c5c3829f15fa033c4eb800b142e0eec17481470f15007600486090bca1b7400d81110c0e004403781ff00d2183c00291170c1a01948108787238a2e1c0679241005a06ca008c5e50dba1824004801100370d0c07b4011800a002400d8e6d10ba007c306860f003a18240e0846d222e179436e861d022200e41a78011170e371c0678033036500460088c5b17ad007e3b8835b068601944af8fb32435006e3588014801f044461285db1645002e7038b411cd500261a8800502960d640048185004a035c0de803f00ee002c00f800f0c3a2ebc0c8931d024627f42de82c91ed60674463920b088a17cc2bb869504da25f43038521106a0c7c124874516ea3b3a007c005029600240de8025007e003c30384570c25003e004802501ae06f40058005029600fc00f800f00ee006c88680270062137c271819e806329f426e8a6c805f293c26f8a58804f001401384cb24160e22013c42d004e00dc5d8401b8012009406b81bd001600140a5803f003e003c30d860d07ca1d1c236802f21c2006a017c009037a002c01280d7000a052c01f801f001e186c30687471f660f94080844c80532a6426f8a7a804f099c5d8831d0325007e00e8457043a3d140e482da803b184c0b68c36801f001403b810d1096003c133831d003a200c5ad401d8e8a01da007c00f063a1d2439a867302fe056453a84df1509003e5418a9909d629ea005c009000a0d6406b81bd004a00fc03b800b003a106400780130371003e0a5819d241601847d980e7046a10340078cb9003d0076012803f037a035c0a5801d033a482c7d980e7046a003c7b082db186e32e44a3401d8296025c0098acf003a43ac7d980e7046a003c444801f9ec230da00ec013029603f407f805101d63cbc10b800f852e042a005c009000a003c216800a801f00240128077000a00fc0de80d702960d6421080cb003a06441b8813b001e482c1b2849d140e3bda007c00f221a30dc5bc846e803b10840658deb1d9a3c1423f85c5093a3bf47838161001f3eec22b919e8017009403b803f06b2035c0c283fb1e0237c4771817b1e290026002814b06b2044435090590d223c640948009003a1a7c005800f104e086c780401d97020442007c00502960d6482c8c050d223c6408881290012003c3778aff0d3e482c005816f104e0a1410d842106e2007481c84ab00e500761c287a11dd60c64059400f8d42044486f87af18660a7410d83b50d3e07e477580d303490026002814b1e321a4435081110012007400784cb2416300200ec189002900260888129000a052c78c8691180a1a841ac8043099e134c2218009023e00740188c01155e183420f80550205007608f84d308da1bbc29580430db6133c0888129019a052c78c8691180a416435083590d3e038c005815501ea209c01681f9170e059c77c8bb11d723bfc1d982fa8013134c08b86a1022200ec09e80570842300434f816b001605c2002c027000a002408886ef02520b7417185f1003a079400f802f0052162423984cb05260e1202bc37103421fba014c11102520b742f885e50f020b341ac802909a60a4c22e40298222131c28c927504de00a2017c0050012007c00e8111025207bc01390590dde0d640398c2d0fb2) (ReplayFast.packedGroup 6 0x4626f89e912ee293a007c321064e0c5c2dd81a313c226244d1812f127500260068077000a0d5c190832706aa001c0a98009060a3604725818d002237140db877b01c212e486e8e6f070e120402d813714f6293c18084128013003403b800506420c9c0038153062e002400885bb04f2165431287330e561a3437a8f39001e073416f92790a860fac03a93310ff500460028355001a069c1ab8327231201a48e280cf00de001c0a08077064209dc88f829704d20e1c20d860d0fe607dc29a81e711ba21a426180450aa2008427884be8013003403b800506ae0c841938007062e20bc0db800905be0b3416592790512055c2a1801100b6104c01485950c4a1ccc37a83eb1912005c22b823b0042171a00bc0bf029d004620d9029017e115a004c00506ae003419083270022184c3038f45001a0014193832106ae0044309860705a60734003814100ee0d5418b820b00b6104c2ca80290c4a00243998035024a1a3437e83ad0132005c984854b1eea43742a84009800a0c9c003800d06ae01dc0db805b08260d5419080110416184c303910d039a20bc0c28153062e164431287330e5600d434686fd1e72003c13b80bf0a9e08ec02e80090042045400b82ab074e050478d862f0f161adc36385511cba0cfc90083c5198a138c08980e91b81005e3df93210f91003e2dd81c3001d004600282d3039a01dc0a983170a86183400b85bb04f21654312872b1e72004200bd34f036e01dc05f84b91fae211460840118b760274007c7fb037e08ac37989f6801b044401c869f02de1ee40028355000e0d5c006851716be1cbc7d582051fce05040378609089202444488827177e24e410d8e4b1a7614444b884291c7900360028357022200e40b780bb24ea04240298b95038d002e1558412800f00141908005064e0d5416a80fb021a054c18b80070c1220344298357069a150c470817300ce022c0059157028a1d9c32d8269143600343888011001e10640778457073d00462ca859104be2742007c7850b8d0036338817e801703ec00282d5000e1824429816f069a0d5c0ab4007800a445c1ab834d000e002c05d8110801700141a68357222e06dc003c005069a0d5c88b800701f649d40ab80770016110c25e8e6d10d23042005c00506ae445c1a681570c3601dc193916b06aa0b6416a897d0012009c02281dd001613c4209400b8aa20c141738dca801332346084007800a159c2ac917d168a00fc60e81d6800b003c00280070012002c00a86a102221ee407d8a6524ea00440e0866d1cd2156430786110c6e2304123834f00aa1ff4006401181f649d453286a1022242cc53b924d248a02ec920834f06922b2c13b80a2801f001c00a8005000e1a84088800b001203ec0b7927508921824924801b2471001e004800b000a003c3048011003a001c00b8bfd22ae184c2a1801f14320a8c03887711d1610340c980370ee60c74099401fa2ae2ff40c2835b068a19d40d58899099a20f200bc01d0022003c30481850012002c00281190956110404d848f0786007c04288e1002e19d415d835a803f123c1e181990a86061400f82a3069e0aec0158ca100da0c12015ce6304f21e1432e40078022003c3048009001600148668613079200ac08c846d000e06641a782bb01b500ae30490cd0c2600b428e82db0be201ec247401d801e06140048005003a1824255803b01350076008800510d239b2008c00f0c120614004800507720044309802b006200741e6803b10ca43945f8403b879a0464220804f0df2007a018c5850d8a00c4815844b0ecd00c62c286c50afa15d40c2915710ca1ef45f8801300d202240d7890f002e0d3c1ed845c8057003c304800500120ee40088613030a00ac1ad804b000e21940168c1d17e21e8428d80790f7a15fc2e74007830a0d6c02586090232110408b846d003e08d4003848e8057003c304800500120ee40088613044600ac016811908da174c0728bf0805b455c88d86d70e9900ae1e4851d00562194038402b823211b40738c2f17e100760078609000a00241dc80110c2600c40959157028a110481584cf003a00b4015870905b615ec2c38f4500760d6c10080e504ba0a8406080aa80770614025904d1436027a015c0050012002c00783b90022455c81584cf0802114c0a2812b0c12184c2a184790bd60b5c1658f270ea64e0c01d80a720be1f5c2e080c7071a1eec12b81b504062c24194803d008601445228801139a00ac0a1908880a31fec18e8a490df62902021c19b0c6500f62d9863303d61e6401e8d5b1d6609fc764403d8952395a01dc1850067012c63a402d830a007c20382230d323d7200ec18508ae007419a8211196600b43844031801e0024018844110ca4b4c5f84031801e1824002800907720044249402d802e0c1a00ec0a5017a0252008c4ab1486004200bc04b222a0d6a007c1850012002c002800f0bbe178c303860f10d63d140e08017003a0d6c0258cb3005a133c266811708da10c422e836724021704170402d801606140048005001e177c2f186070c1e21ac00e835b009632cc0e0802d0712045c1df402d801606140048005001e177c303860f10d600741ad804b04863d1400b81c1222e29dc03b80fb0b9206ac2e08259140a033c0138551008a13f443d84be804f21a421684cb023500767a28017222e))) (q (q (ReplayFast.packedGroup 5 0x2c4e1401580220004006800900ee00141a682ff000e0b7c1aa8f7d064e1e5c0eb860f0c2215ec2c3861b009213347908f6119b60a6413e82f880230d5c002400d800a0d5c006400f809606d2006c009030a000401983270009001e00481850002001418b85eb0bca0b4c16a82c905960d54193804b06ae003c0038077002245ac13a81af001a240c93c843d00de01a42a183e5016240fc12d802108020ffc41385a91ce2149c13c8c63086d0046003800500120614193804b06ae0b542f285eb000200441e98611035e194428440118012001c03b800f000a0614193804b06ae0b540009279002200845938869097207ec38940118012001416a800106ae001c03b800f099a133c23983f50045001e007800506aa0d5c16a82d3000211e40018865077244dc0a08453099e10f41fa8817164e06045cb83b7000d003e0028009030a0c9c025835705aa000463a8796801b17942f5856707a500260008014800f1bac2524001800a0d34002832702a60c5c1908357000e20342a180090002104c00682611342265c2c8934d0c490036193841306420c5c4f089a3025e26bc31282c30b5e107c8404001800a0c5c2ca8001001a1894399872b0dea3ce46448a6d26622aca006c59515ba2a645968531266100062ca8005062e00040068a570456003c9798a6a801f1c44357830305821f8c26c8a82801b0e642718ab0800316540028003062e189439986f51912223c9738419001a0e641b88c1100024ce2006ca4d0c4a1cac79c822b09b20c0c16087e314c50026002800706420c9c0a98317001200345298a8f151a08ac84c872b1e720c0c16087e314fd0036002831702a60c9c006832100121654003880d0a86000c00785ad04c2061c84c8aab09de07443ff8ac2801f0c5c0fa856116d90026209822d1335001e002800d00ee001c004835706aa0c8418b800f005201d400882a50a5a10447258e530002076a007c005064e0d5c0068077000e0024190835502a60c5c00787fb109616c411482a51c96093c729827906722134000852c801f165413093310d6a1cdc312817901f10026193800f0825001e0048611000a0d5c1aa860f1792003403b8321064e001c0a98317036e4d3c8b580bf0a9e19447eb815f1042143c2e48845097a040416082d30596400c00b801b0002132c2d08e4f003e007420983ef04c226ba00ec01f003a0bac2e192c52662062c35a84dd0e6e1d24215401fa67610ba00ec029075a17d4204802e8037134c1ea85a6802f153c0028523002e134c1c581cb010209ea00bc3270002132c203889501260da427481fd175a104c01483ad17ba17d42a284091559) (ReplayFast.packedGroup 3 0x940048001001a00140c28327009606d400880050016000c00386090be6123c3bd810e8023001400080090016000c00386090be601241aa8327030a012c63a8865041e026c229880f08f200441e680150fbe09a405f8434802b3964647804d188500462c3857b060e0dec23686530a3d0036003800b0c1217cc60e8009004a002e0028357000a002c000834d222e063a005c0070002001400680110f2e0d541a68019064e3df416f818105fe084c00a8141102e0bd4355800b0e9618344be80490c362e0c266847314720dec1fa855b26aa2c7459390f9041a18ea005c81703022f2c30986071e8a00d466d804105ca)) (q (ReplayFast.packedGroup 1 0x1dc1ab800b221a063c4818069222e06d48b584b90045002e2f185e907a6063a003c00300120004002844110ca004c0c28327004a003a001c0090016) (ReplayFast.packedGroup 0 0x1f40238009000e000c2f185e90002001419381850096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25571 : (runProg 6 (evenMask 217) (s25571,get4 s25571 0) p25571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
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
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h46 h47 h64 h78 h90 h91 h96 h103 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u92 := (R u124 (R u96 (R u90 Z1433 90) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s25571 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4533 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u91 91),(R Z5228 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1970,(R Z6298 u16 16),Z1970,Z1970⟩,⟨(R u57 Z3013 57),(R Z7301 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4767 u78 78) u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1137,(R (R Z5484 u91 91) u120 120),Z1137,Z1137⟩,⟨(R u47 Z2207 47),(R Z6553 u46 46),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3500,(R Z7468 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1471,(R (R Z5704 u120 120) u127 127),Z1471,Z1471⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6852 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3793,(R Z7783 u46 46),Z3793,Z3793⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z5065,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1755,Z5958,Z1755,Z1755⟩,⟨(R u117 Z2747 117),(R Z7073 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4161 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4613 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R (R Z5267 u103 103) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2044,Z6361,Z2044,Z2044⟩,⟨(R Z3180 u64 64),Z7368,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z251,(R (R (R Z4806 u78 78) u91 91) u112 112),Z251,Z251⟩,⟨Z1181,(R Z5525 u112 112),Z1181,Z1181⟩,⟨Z2264,Z6632,Z2264,Z2264⟩,⟨Z3579,Z7569,Z3579,Z3579⟩⟩,⟨⟨Z514,Z4931,Z514,Z514⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R (R Z5736 u103 103) u112 112) u126 126),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R Z2607 u122 122),Z6915,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3841⟩,⟨⟨Z736,(R Z5113 u126 126),Z736,Z736⟩,⟨Z1815,Z6022,Z1815,Z1815⟩,⟨(R u117 Z2785 117),Z7139,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4200⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4673,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,(R Z5305 u126 126),Z1070,Z1070⟩,⟨(R u121 Z2112 121),Z6458,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3357,(R Z7418 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z321,(R (R Z4845 u78 78) u120 120),Z321,Z321⟩,⟨Z1235,(R Z5558 u127 127),Z1235,Z1235⟩,⟨(R Z2342 u111 111),Z6739,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3635,(R Z7637 u92 92),Z3635,Z3635⟩⟩,⟨⟨(R u4 Z561 4),(R Z5001 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1581 96),(R Z5794 u126 126),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2665,(R Z6941 u16 16),Z2665,Z2665⟩,Z3884⟩,⟨⟨Z811,(R Z5164 u127 127),Z811,Z811⟩,⟨(R u68 Z1853 68),Z6140,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R Z7191 u16 16) u92 92),(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩,(R (R Z4354 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4737 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1116,(R (R Z5455 u91 91) u103 103),Z1116,Z1116⟩,⟨Z2164,(R (R Z6520 u46 46) u92 92),Z2164,Z2164⟩,⟨Z3420,(R (R Z7442 u16 16) u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z367 68),(R Z4868 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5661 u103 103) u126 126),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u47 Z2408 47),(R Z6787 u16 16),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3710,(R Z7710 u92 92),Z3710,Z3710⟩⟩,⟨⟨Z639,(R Z5032 u120 120),Z639,Z639⟩,⟨(R u65 Z1694 65),(R (R Z5842 u112 112) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2724 53),(R Z7005 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R (R Z4046 u78 78) u127 127)⟩,⟨⟨Z903,(R (R Z5192 u126 126) u127 127),Z903,Z903⟩,⟨(R u117 Z1914 117),(R Z6220 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2936 121),(R (R Z7244 u46 46) u92 92),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4414 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4552 u103 103) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R Z5234 u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1974,(R Z6310 u16 16),Z1974,Z1974⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7316 u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4773 u78 78) u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1155,(R (R Z5489 u91 91) u112 112),Z1155,Z1155⟩,⟨Z2225,Z6570,Z2225,Z2225⟩,⟨Z3527,(R Z7474 u16 16),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,(R Z5717 u103 103),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6870 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3801,Z7803,Z3801,Z3801⟩⟩,⟨⟨Z717,(R Z5072 u127 127),Z717,Z717⟩,⟨Z1763,(R Z5970 u16 16),Z1763,Z1763⟩,⟨(R u117 Z2751 117),(R Z7077 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4169⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4629,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z5278 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2053,Z6410,Z2053,Z2053⟩,⟨(R Z3233 u64 64),(R Z7388 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z270,(R Z4814 u78 78),Z270,Z270⟩,⟨Z1192,(R Z5534 u103 103),Z1192,Z1192⟩,⟨(R Z2268 u60 60),Z6656,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3585,(R Z7582 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z526,(R (R Z4955 u91 91) u103 103),Z526,Z526⟩,⟨Z1553,(R (R (R Z5748 u103 103) u120 120) u126 126),Z1553,Z1553⟩,⟨Z2613,Z6923,Z2613,Z2613⟩,Z3868⟩,⟨⟨Z743,(R Z5136 u126 126),Z743,Z743⟩,⟨(R u4 Z1822 4),(R Z6058 u92 92),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2806,Z7146,Z2806,Z2806⟩,Z4233⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4693 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R (R Z5312 u126 126) u127 127),Z1090,Z1090⟩,⟨(R u121 Z2121 121),Z6470,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3375,(R Z7424 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R Z332 u103 103),(R (R Z4850 u78 78) u103 103),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5566 u112 112),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2347 u111 111),(R Z6749 u16 16),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3644,Z7647,Z3644,Z3644⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z5005 u103 103) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5801 u112 112) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2672,(R Z6967 u46 46),Z2672,Z2672⟩,(R Z3984 u78 78)⟩,⟨⟨(R u65 Z851 65),(R Z5170 u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R Z6154 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2881 u64 64),(R Z7195 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4367 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4750 u78 78) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1122,(R (R (R Z5460 u91 91) u103 103) u120 120),Z1122,Z1122⟩,⟨Z2175,Z6536,Z2175,Z2175⟩,⟨Z3427,(R (R Z7449 u16 16) u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4872 u78 78) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1349,(R Z5668 u120 120),Z1349,Z1349⟩,⟨(R u47 Z2412 47),Z6806,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3729,Z7735,Z3729,Z3729⟩⟩,⟨⟨Z645,(R (R Z5040 u112 112) u126 126),Z645,Z645⟩,⟨Z1712,(R (R (R Z5848 u112 112) u120 120) u126 126),Z1712,Z1712⟩,⟨(R u53 Z2732 53),(R Z7038 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4096 u112 112)⟩,⟨⟨Z917,(R Z5213 u91 91),Z917,Z917⟩,⟨(R Z1945 u46 46),Z6254,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2940 121),Z7259,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4469 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4569,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),Z5252,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1984,(R Z6326 u16 16),Z1984,Z1984⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7334,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4777 u78 78) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1165,(R (R Z5498 u91 91) u127 127),Z1165,Z1165⟩,⟨(R Z2237 u111 111),(R Z6586 u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3534,(R Z7481 u16 16),Z3534,Z3534⟩⟩,⟨⟨Z462,(R Z4914 u112 112),Z462,Z462⟩,⟨Z1497,(R (R Z5721 u103 103) u120 120),Z1497,Z1497⟩,⟨Z2560,(R Z6897 u46 46),Z2560,Z2560⟩,⟨Z3827,(R Z7819 u46 46),Z3827,Z3827⟩⟩,⟨⟨(R u47 Z721 47),(R Z5096 u91 91),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1787,(R Z5986 u92 92),Z1787,Z1787⟩,⟨(R u53 Z2755 53),(R Z7091 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4181 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4657 u112 112) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5288 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6422,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3331,(R Z7403 u16 16),Z3331,Z3331⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4819 u78 78) u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1209,(R (R Z5540 u103 103) u126 126),Z1209,Z1209⟩,⟨(R u124 Z2278 124),(R Z6674 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3593,Z7591,Z3593,Z3593⟩⟩,⟨⟨(R Z543 u91 91),(R Z4968 u103 103),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1567,(R Z5767 u127 127),Z1567,Z1567⟩,⟨Z2639,(R Z6932 u16 16),Z2639,Z2639⟩,Z3876⟩,⟨⟨(R Z753 u111 111),Z5149,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u4 Z1831 4),Z6080,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2810 53),Z7176,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4713 u120 120) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1101,(R Z5423 u91 91),Z1101,Z1101⟩,⟨(R u121 Z2128 121),(R Z6480 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,(R Z7429 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4854 u78 78) u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R (R Z5571 u112 112) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2399 u78 78) u126 126),Z6770,(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨Z3651,(R Z7674 u46 46),Z3651,Z3651⟩⟩,⟨⟨(R Z595 u92 92),Z5013,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5821 u112 112) u126 126),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u124 Z2694 124),(R Z6978 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,(R Z4004 u78 78)⟩,⟨⟨Z887,(R (R Z5176 u112 112) u126 126),Z887,Z887⟩,⟨Z1871,Z6182,Z1871,Z1871⟩,⟨(R u57 Z2916 57),(R Z7200 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4378 u103 103)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4757 u78 78) u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,(R (R Z5466 u91 91) u112 112),Z1126,Z1126⟩,⟨(R Z2185 u122 122),Z6541,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3452,(R Z7455 u16 16),Z3452,Z3452⟩⟩,⟨⟨Z387,(R Z4877 u78 78),Z387,Z387⟩,⟨(R (R (R Z1417 u26 26) u32 32) u60 60),(R Z5673 u112 112),(R (R (R Z1417 u26 26) u32 32) u60 60),(R (R (R Z1417 u26 26) u32 32) u60 60)⟩,⟨(R u47 Z2416 47),Z6821,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3763,(R Z7744 u46 46),Z3763,Z3763⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z5052 u120 120) u126 126),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1736,(R Z5856 u127 127),Z1736,Z1736⟩,⟨(R u117 Z2738 117),(R Z7053 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z4122⟩,⟨⟨Z941,(R Z5217 u91 91),Z941,Z941⟩,⟨(R Z1950 u46 46),Z6270,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2944 121),(R Z7279 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4594 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R (R Z5261 u103 103) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2030,(R Z6332 u16 16),Z2030,Z2030⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7353,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z242,(R (R Z4801 u78 78) u91 91),Z242,Z242⟩,⟨Z1177,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1177,Z1177⟩,⟨(R Z2241 u111 111),Z6610,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3547,(R Z7535 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R u90 Z482 90),(R Z4922 u91 91),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1508,(R (R Z5728 u103 103) u120 120),Z1508,Z1508⟩,⟨Z2585,Z6905,Z2585,Z2585⟩,Z3832⟩,⟨⟨(R u47 Z725 47),Z5106,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1799,Z6006,Z1799,Z1799⟩,⟨(R u53 Z2759 53),(R Z7119 u92 92),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4668 u112 112) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5296 u112 112) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨Z3351,(R (R Z7412 u16 16) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z304,(R (R Z4838 u78 78) u103 103),Z304,Z304⟩,⟨(R u96 Z1216 96),(R Z5547 u120 120),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u47 Z2310 47),(R Z6727 u46 46),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3613,Z7599,Z3613,Z3613⟩⟩,⟨⟨(R u4 Z548 4),(R Z4991 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1571,(R (R Z5773 u112 112) u127 127),Z1571,Z1571⟩,⟨Z2649,(R Z6936 u16 16),Z2649,Z2649⟩,Z3880⟩,⟨⟨(R Z757 u111 111),Z5157,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u4 Z1837 4),Z6129,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2820 53),(R Z7184 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4326 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4720 u120 120) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1108,(R (R Z5430 u91 91) u127 127),Z1108,Z1108⟩,⟨(R Z2159 u46 46),(R Z6496 u92 92),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3413,(R (R Z7435 u16 16) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z353 4),(R Z4860 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u90 Z1331 90),(R (R Z5582 u120 120) u126 126),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u47 Z2404 47),(R (R Z6782 u16 16) u92 92),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3684,(R (R Z7693 u46 46) u92 92),Z3684,Z3684⟩⟩,⟨⟨Z609,Z5021,Z609,Z609⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5834 u120 120) u127 127),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u124 Z2707 124),Z6995,(R u124 Z2707 124),(R u124 Z2707 124)⟩,(R Z4020 u78 78)⟩,⟨⟨(R u90 Z895 90),(R Z5182 u127 127),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u53 Z1891 53),Z6206,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2922 57),Z7229,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4761 u78 78) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1131,(R Z5476 u91 91),Z1131,Z1131⟩,⟨Z2189,Z6546,Z2189,Z2189⟩,⟨Z3491,(R Z7462 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4883 u78 78) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1450,(R (R Z5689 u112 112) u120 120),Z1450,Z1450⟩,⟨(R u47 Z2420 47),Z6839,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3786,Z7770,Z3786,Z3786⟩⟩,⟨⟨Z658,Z5059,Z658,Z658⟩,⟨Z1746,(R (R Z5868 u126 126) u127 127),Z1746,Z1746⟩,⟨(R u117 Z2742 117),(R Z7069 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z4134⟩,⟨⟨(R Z964 u91 91),Z5223,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1964,(R Z6278 u46 46),Z1964,Z1964⟩,⟨(R u57 Z2954 57),(R Z7295 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4520 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4538 u103 103) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z970,Z5229,Z970,Z970⟩,⟨Z1971,(R Z6302 u16 16),Z1971,Z1971⟩,⟨(R u57 Z3014 57),(R Z7302 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4769 u78 78) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1138,(R (R Z5486 u91 91) u126 126),Z1138,Z1138⟩,⟨Z2217,(R Z6554 u46 46),Z2217,Z2217⟩,⟨Z3501,(R Z7469 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4890 u78 78) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1472,(R Z5708 u103 103),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6854,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3795,Z7785,Z3795,Z3795⟩⟩,⟨⟨(R Z677 u46 46),(R Z5066 u112 112),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1760,Z5960,Z1760,Z1760⟩,⟨(R u117 Z2748 117),(R Z7074 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4618 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),Z5269,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2047,Z6402,Z2047,Z2047⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7373 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z257,(R (R Z4807 u78 78) u91 91),Z257,Z257⟩,⟨Z1182,(R Z5528 u120 120),Z1182,Z1182⟩,⟨(R Z2265 u60 60),Z6634,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3581,(R Z7574 u46 46),Z3581,Z3581⟩⟩,⟨⟨Z515,(R Z4935 u126 126),Z515,Z515⟩,⟨(R u96 Z1528 96),(R (R (R Z5737 u103 103) u112 112) u127 127),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2608 u122 122),(R Z6917 u16 16),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3854⟩,⟨⟨Z737,(R Z5114 u127 127),Z737,Z737⟩,⟨(R Z1816 u103 103),(R Z6042 u16 16),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2786 117),Z7140,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4206⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4678 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R Z5306 u127 127),Z1076,Z1076⟩,⟨(R u121 Z2115 121),Z6460,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,(R (R Z7419 u16 16) u46 46),Z3359,Z3359⟩⟩,⟨⟨Z328,(R (R Z4847 u78 78) u126 126),Z328,Z328⟩,⟨(R u57 Z1248 57),(R Z5559 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2344 u111 111),Z6740,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3639,(R Z7641 u92 92),Z3639,Z3639⟩⟩,⟨⟨(R u4 Z566 4),(R Z5002 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1582 96),(R Z5795 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2666,(R (R Z6942 u16 16) u46 46),Z2666,Z2666⟩,Z3886⟩,⟨⟨(R u1 Z814 1),(R Z5165 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),Z6142,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2866,(R Z7192 u16 16),Z2866,Z2866⟩,(R (R Z4361 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4740 u78 78) u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,(R (R Z5456 u91 91) u103 103),Z1118,Z1118⟩,⟨Z2166,(R Z6526 u92 92),Z2166,Z2166⟩,⟨Z3422,(R Z7444 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4869 u78 78) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R Z5662 u103 103) u127 127),(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨(R u47 Z2409 47),(R Z6788 u16 16),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3725,(R (R Z7719 u46 46) u92 92),Z3725,Z3725⟩⟩,⟨⟨Z640,(R Z5035 u127 127),Z640,Z640⟩,⟨(R u65 Z1698 65),(R (R Z5843 u112 112) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),Z7007,(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R u90 Z905 90),(R Z5208 u91 91),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u117 Z1917 117),(R Z6234 u16 16),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2937 121),Z7248,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4417 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4562 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R Z5247 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1975,(R Z6314 u16 16),Z1975,Z1975⟩,⟨(R u121 Z3039 121),Z7322,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4774 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1158,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1158,Z1158⟩,⟨Z2230,Z6578,Z2230,Z2230⟩,⟨Z3530,(R (R Z7475 u16 16) u46 46),Z3530,Z3530⟩⟩,⟨⟨Z436,(R (R (R Z4900 u78 78) u120 120) u127 127),Z436,Z436⟩,⟨Z1487,(R (R Z5718 u103 103) u112 112),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6886 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3806,(R Z7804 u46 46),Z3806,Z3806⟩⟩,⟨⟨(R u47 Z718 47),(R Z5088 u91 91),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1764,Z5974,Z1764,Z1764⟩,⟨(R u117 Z2752 117),(R (R Z7078 u16 16) u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4170⟩⟩,⟨⟨⟨Z35,(R Z4641 u126 126),Z35,Z35⟩,⟨(R u53 Z1032 53),(R Z5284 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2055,Z6412,Z2055,Z2055⟩,⟨Z3317,(R Z7399 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4815 u78 78) u103 103),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1198,(R (R Z5535 u103 103) u112 112),Z1198,Z1198⟩,⟨(R u124 Z2271 124),(R Z6657 u46 46),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3586,(R (R Z7584 u46 46) u92 92),Z3586,Z3586⟩⟩,⟨⟨Z532,(R (R Z4959 u91 91) u112 112),Z532,Z532⟩,⟨Z1564,(R (R (R Z5749 u103 103) u120 120) u127 127),Z1564,Z1564⟩,⟨Z2623,Z6926,Z2623,Z2623⟩,Z3873⟩,⟨⟨Z745,(R Z5142 u103 103),Z745,Z745⟩,⟨(R u4 Z1825 4),Z6061,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2807 53),(R Z7148 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4701 u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1097,(R Z5419 u91 91),Z1097,Z1097⟩,⟨(R u121 Z2123 121),Z6472,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3382,(R Z7425 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4851 u78 78) u103 103),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5567 u112 112),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2379,Z6755,Z2379,Z2379⟩,⟨Z3645,(R Z7648 u46 46),Z3645,Z3645⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5008 u103 103) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1635 96),(R (R Z5813 u120 120) u127 127),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2678,Z6972,Z2678,Z2678⟩,(R (R Z3989 u78 78) u91 91)⟩,⟨⟨Z859,(R Z5171 u127 127),Z859,Z859⟩,⟨(R u68 Z1862 68),(R Z6156 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2883 u64 64),(R Z7196 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4373⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4751 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1123,(R (R (R Z5462 u91 91) u103 103) u126 126),Z1123,Z1123⟩,⟨Z2177,Z6537,Z2177,Z2177⟩,⟨Z3428,(R Z7451 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4874 u78 78) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1358,(R Z5670 u126 126),Z1358,Z1358⟩,⟨(R u47 Z2413 47),Z6809,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3730,(R Z7737 u46 46),Z3730,Z3730⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z5041 u112 112) u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1729,(R (R (R Z5849 u112 112) u120 120) u127 127),Z1729,Z1729⟩,⟨(R u53 Z2735 53),Z7043,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z4101⟩,⟨⟨Z935,(R Z5214 u91 91),Z935,Z935⟩,⟨(R Z1946 u46 46),Z6260,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2941 121),(R Z7261 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4574 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R Z5257 u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u47 Z1986 47),(R Z6328 u16 16),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u124 (R (R Z3102 u92 92) u122 122) 124),(R Z7339 u46 46),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4778 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1169,(R (R Z5502 u91 91) u127 127),Z1169,Z1169⟩,⟨(R Z2238 u111 111),(R Z6588 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3540,(R (R Z7484 u16 16) u46 46),Z3540,Z3540⟩⟩,⟨⟨(R Z464 u26 26),Z4915,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1498,(R (R Z5723 u103 103) u126 126),Z1498,Z1498⟩,⟨Z2576,Z6901,Z2576,Z2576⟩,⟨Z3828,(R Z7823 u46 46),Z3828,Z3828⟩⟩,⟨⟨Z722,(R (R Z5100 u91 91) u126 126),Z722,Z722⟩,⟨Z1788,Z5989,Z1788,Z1788⟩,⟨(R u53 Z2756 53),Z7097,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4182 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4658 u112 112) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5291 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z6426,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨Z3337,(R Z7405 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z281,(R (R Z4822 u78 78) u120 120),Z281,Z281⟩,⟨(R u96 Z1210 96),(R (R Z5541 u103 103) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u124 Z2282 124),(R Z6694 u46 46),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3594,Z7592,Z3594,Z3594⟩⟩,⟨⟨(R Z544 u91 91),(R Z4972 u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1568,(R Z5768 u112 112),Z1568,Z1568⟩,⟨Z2645,(R Z6933 u16 16),Z2645,Z2645⟩,Z3877⟩,⟨⟨(R Z754 u111 111),(R Z5150 u112 112),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u4 Z1833 4),(R Z6088 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2817 53),Z7178,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4714 u120 120) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1102,(R (R Z5424 u91 91) u112 112),Z1102,Z1102⟩,⟨Z2136,Z6486,Z2136,Z2136⟩,⟨Z3388,(R (R Z7430 u16 16) u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u90 Z1319 90),(R Z5575 u126 126),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),(R Z6775 u46 46),(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3671,(R Z7678 u46 46),Z3671,Z3671⟩⟩,⟨⟨Z599,(R Z5014 u112 112),Z599,Z599⟩,⟨(R u96 Z1646 96),(R (R Z5822 u112 112) u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u124 Z2700 124),(R Z6983 u92 92),(R u124 Z2700 124),(R u124 Z2700 124)⟩,(R (R Z4008 u78 78) u103 103)⟩,⟨⟨(R Z888 u26 26),(R (R Z5177 u112 112) u127 127),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u53 Z1874 53),Z6193,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2917 57),Z7217,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4382⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4758 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,(R (R Z5469 u91 91) u120 120),Z1127,Z1127⟩,⟨(R Z2186 u122 122),Z6542,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3456,(R Z7456 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4879 u78 78) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5678 u126 126),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u47 Z2417 47),(R Z6825 u46 46),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3776,(R Z7750 u46 46),Z3776,Z3776⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z5053 u120 120) u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1737,(R (R Z5859 u120 120) u127 127),Z1737,Z1737⟩,⟨(R u117 Z2739 117),Z7059,(R u117 Z2739 117),(R u117 Z2739 117)⟩,(R Z4129 u91 91)⟩,⟨⟨Z944,(R (R Z5218 u91 91) u120 120),Z944,Z944⟩,⟨Z1959,Z6272,Z1959,Z1959⟩,⟨(R (R u121 Z2945 121) u122 122),Z7281,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩,(R Z4512 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4596 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R Z5262 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2032,(R (R Z6334 u16 16) u46 46),Z2032,Z2032⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7358 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z248,(R (R (R Z4802 u78 78) u91 91) u103 103),Z248,Z248⟩,⟨Z1178,(R Z5521 u103 103),Z1178,Z1178⟩,⟨Z2242,(R Z6614 u46 46),Z2242,Z2242⟩,⟨Z3550,(R Z7553 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R Z488 u78 78),Z4923,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1509,(R (R Z5730 u103 103) u126 126),Z1509,Z1509⟩,⟨Z2598,Z6908,Z2598,Z2598⟩,Z3833⟩,⟨⟨Z732,(R Z5108 u112 112),Z732,Z732⟩,⟨Z1805,Z6010,Z1805,Z1805⟩,⟨(R u53 Z2761 53),(R (R Z7124 u46 46) u92 92),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4670 u112 112) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5297 u112 112) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2086 57),Z6453,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3352,(R Z7413 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z306,(R Z4839 u78 78),Z306,Z306⟩,⟨(R u96 Z1219 96),Z5551,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2326,(R Z6733 u16 16),Z2326,Z2326⟩,⟨Z3620,(R Z7601 u46 46),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z554 4),Z4993,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1572,(R (R Z5785 u120 120) u127 127),Z1572,Z1572⟩,⟨Z2660,(R Z6937 u16 16),Z2660,Z2660⟩,Z3881⟩,⟨⟨(R u96 Z790 96),(R Z5158 u112 112),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u4 Z1838 4),Z6130,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2821 53),Z7186,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4730 u126 126) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1110,(R Z5444 u91 91),Z1110,Z1110⟩,⟨(R Z2161 u46 46),(R Z6502 u92 92),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3415,(R (R Z7438 u16 16) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4861 u78 78) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R Z5583 u120 120) u127 127),(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨(R u47 Z2405 47),(R Z6783 u16 16),(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3689,(R Z7699 u92 92),Z3689,Z3689⟩⟩,⟨⟨Z615,(R Z5022 u112 112),Z615,Z615⟩,⟨(R u96 (R Z1653 u92 92) 96),(R (R Z5837 u126 126) u127 127),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨(R Z2715 u120 120),Z6996,(R Z2715 u120 120),(R Z2715 u120 120)⟩,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨Z897,(R Z5186 u127 127),Z897,Z897⟩,⟨(R u117 Z1903 117),Z6212,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2927 57),(R Z7238 u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4398⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4762 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1132,(R (R Z5479 u91 91) u126 126),Z1132,Z1132⟩,⟨(R u47 Z2194 47),Z6548,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3495,(R Z7463 u16 16),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4884 u78 78) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R (R Z5691 u112 112) u126 126),Z1461,Z1461⟩,⟨(R u47 Z2421 47),(R Z6844 u46 46),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3787,(R Z7772 u46 46),Z3787,Z3787⟩⟩,⟨⟨Z660,Z5061,Z660,Z660⟩,⟨Z1749,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1749,Z1749⟩,⟨(R u117 Z2743 117),(R Z7070 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z4141⟩,⟨⟨Z966,(R Z5224 u103 103),Z966,Z966⟩,⟨Z1965,(R Z6280 u46 46),Z1965,Z1965⟩,⟨(R u57 Z3010 57),(R (R Z7296 u16 16) u92 92),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4522 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4546 u103 103) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R Z5231 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1972,(R (R Z6306 u16 16) u92 92),Z1972,Z1972⟩,⟨(R u57 Z3015 57),(R (R Z7303 u16 16) u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4770 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1146,(R (R Z5487 u91 91) u127 127),Z1146,Z1146⟩,⟨Z2223,(R Z6556 u46 46),Z2223,Z2223⟩,⟨Z3503,(R (R Z7470 u16 16) u46 46),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4893 u78 78) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1473,(R (R Z5710 u103 103) u112 112),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6857,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3799,(R Z7787 u46 46),Z3799,Z3799⟩⟩,⟨⟨Z705,Z5067,Z705,Z705⟩,⟨Z1761,Z5962,Z1761,Z1761⟩,⟨(R u117 Z2749 117),(R Z7075 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4620 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1018 u92 92),Z5271,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2050,(R Z6406 u92 92),Z2050,Z2050⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7379 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z258,(R (R (R Z4811 u78 78) u91 91) u126 126),Z258,Z258⟩,⟨Z1186,(R Z5531 u127 127),Z1186,Z1186⟩,⟨(R Z2266 u60 60),(R Z6638 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3582,Z7576,Z3582,Z3582⟩⟩,⟨⟨Z517,(R Z4936 u127 127),Z517,Z517⟩,⟨(R u90 Z1531 90),(R (R Z5743 u103 103) u120 120),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R Z2610 u122 122),Z6919,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3861⟩,⟨⟨Z739,Z5128,Z739,Z739⟩,⟨(R Z1817 u103 103),Z6050,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2789 117),(R Z7141 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4214⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4690 u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,(R (R Z5308 u120 120) u126 126),Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z6462,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,(R Z7421 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4848 u78 78) u127 127),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u57 Z1253 57),(R Z5562 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2345 u111 111),Z6742,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3641,Z7643,Z3641,Z3641⟩⟩,⟨⟨(R u68 Z574 68),(R Z5003 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1587 96),(R (R Z5798 u112 112) u120 120),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2667,(R Z6944 u16 16),Z2667,Z2667⟩,(R Z3977 u78 78)⟩,⟨⟨(R u65 Z840 65),Z5166,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),Z6146,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2878,(R Z7193 u16 16),Z2878,Z2878⟩,(R (R Z4362 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4743 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1119,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1119,Z1119⟩,⟨Z2169,Z6533,Z2169,Z2169⟩,⟨Z3424,(R Z7447 u16 16),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z372 68),(R Z4870 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1346,Z5666,Z1346,Z1346⟩,⟨(R u47 Z2410 47),(R (R Z6789 u16 16) u46 46),(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3726,(R Z7721 u92 92),Z3726,Z3726⟩⟩,⟨⟨Z641,(R Z5036 u112 112),Z641,Z641⟩,⟨(R u65 Z1700 65),(R (R Z5845 u112 112) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2726 53),(R Z7018 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R Z4080 u103 103)⟩,⟨⟨(R u90 Z908 90),(R Z5210 u91 91),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1924,Z6242,Z1924,Z1924⟩,⟨(R u121 Z2938 121),Z7251,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4418 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4564 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),Z5248,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1976,(R Z6318 u16 16),Z1976,Z1976⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7323,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4775 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1161,Z1161⟩,⟨Z2235,Z6580,Z2235,Z2235⟩,⟨Z3531,(R Z7477 u16 16),Z3531,Z3531⟩⟩,⟨⟨Z440,(R (R (R Z4903 u78 78) u126 126) u127 127),Z440,Z440⟩,⟨Z1495,(R Z5719 u103 103),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6891,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3823,Z7806,Z3823,Z3823⟩⟩,⟨⟨Z719,(R (R Z5091 u91 91) u103 103),Z719,Z719⟩,⟨Z1765,Z5978,Z1765,Z1765⟩,⟨Z2753,(R Z7080 u16 16),Z2753,Z2753⟩,(R Z4173 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4646 u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5285 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6414,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z3319,(R (R Z7400 u16 16) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R Z276 u78 78),(R Z4817 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1203 u32 32),(R Z5537 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2272,(R Z6658 u46 46),Z2272,Z2272⟩,⟨Z3589,(R Z7586 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4962 u91 91) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1565,(R (R (R Z5752 u103 103) u126 126) u127 127),Z1565,Z1565⟩,⟨Z2634,(R Z6928 u46 46),Z2634,Z2634⟩,Z3874⟩,⟨⟨Z748,(R (R Z5146 u103 103) u126 126),Z748,Z748⟩,⟨(R u4 Z1827 4),Z6066,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2808 53),(R Z7159 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4705 u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1098,(R (R Z5420 u91 91) u103 103),Z1098,Z1098⟩,⟨(R u121 Z2125 121),Z6476,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3384,(R Z7427 u16 16),Z3384,Z3384⟩⟩,⟨⟨Z334,(R (R (R Z4852 u78 78) u103 103) u112 112),Z334,Z334⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5568 u112 112) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),(R Z6760 u46 46),(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3647,(R Z7656 u46 46),Z3647,Z3647⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5010 u103 103) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5816 u126 126) u127 127),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R Z2690 u60 60),Z6973,(R Z2690 u60 60),(R Z2690 u60 60)⟩,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨Z864,(R Z5172 u112 112),Z864,Z864⟩,⟨(R u68 Z1863 68),Z6170,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2885 u64 64),(R Z7197 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4374⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4753 u78 78) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1124,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1124,Z1124⟩,⟨Z2180,Z6538,Z2180,Z2180⟩,⟨Z3430,(R Z7453 u16 16),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4875 u78 78) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1367,(R Z5671 u127 127),Z1367,Z1367⟩,⟨(R u47 Z2414 47),(R Z6814 u46 46),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3756,Z7739,Z3756,Z3756⟩⟩,⟨⟨(R Z647 u78 78),(R Z5046 u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1734,(R (R (R Z5852 u112 112) u126 126) u127 127),Z1734,Z1734⟩,⟨(R u53 Z2736 53),Z7044,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z4108 u120 120)⟩,⟨⟨Z938,(R (R Z5215 u91 91) u112 112),Z938,Z938⟩,⟨(R Z1948 u46 46),Z6262,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2942 121),Z7263,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4498 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4581 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z5259 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u47 Z1995 47),(R Z6329 u16 16),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7343 u92 92),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z225,(R (R Z4783 u78 78) u127 127),Z225,Z225⟩,⟨Z1175,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1175,Z1175⟩,⟨Z2239,Z6602,Z2239,Z2239⟩,⟨Z3543,(R Z7490 u92 92),Z3543,Z3543⟩⟩,⟨⟨(R Z466 u26 26),(R Z4919 u126 126),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1499,(R (R Z5724 u103 103) u127 127),Z1499,Z1499⟩,⟨Z2581,(R Z6902 u16 16),Z2581,Z2581⟩,⟨Z3829,(R Z7833 u46 46),Z3829,Z3829⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z5101 u91 91) u127 127),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1789,Z5990,Z1789,Z1789⟩,⟨(R u53 Z2757 53),Z7108,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4185 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4665 u112 112) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5292 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6430,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨Z3339,(R (R Z7407 u16 16) u46 46),Z3339,Z3339⟩⟩,⟨⟨Z302,(R (R Z4824 u78 78) u126 126),Z302,Z302⟩,⟨Z1211,Z5543,Z1211,Z1211⟩,⟨(R u124 Z2284 124),(R Z6716 u16 16),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3596,(R Z7593 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R Z545 u91 91),(R Z4977 u126 126),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1569,(R (R Z5770 u112 112) u120 120),Z1569,Z1569⟩,⟨Z2646,(R Z6934 u16 16),Z2646,Z2646⟩,Z3878⟩,⟨⟨(R Z755 u111 111),Z5151,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u4 Z1834 4),Z6106,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2818 53),Z7179,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4716 u120 120) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1103,(R (R Z5427 u91 91) u120 120),Z1103,Z1103⟩,⟨Z2151,(R Z6493 u92 92),Z2151,Z2151⟩,⟨Z3390,(R Z7432 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4857 u78 78) u103 103) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1320 90),(R Z5576 u127 127),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u47 Z2402 47),(R Z6780 u16 16),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3675,(R Z7688 u92 92),Z3675,Z3675⟩⟩,⟨⟨Z602,(R Z5017 u120 120),Z602,Z602⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5824 u120 120),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u124 Z2701 124),(R Z6986 u92 92),(R u124 Z2701 124),(R u124 Z2701 124)⟩,(R Z4010 u78 78)⟩,⟨⟨Z891,(R Z5179 u120 120),Z891,Z891⟩,⟨(R u53 Z1885 53),Z6196,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2918 57),Z7221,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4393 u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4759 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1128,(R Z5473 u91 91),Z1128,Z1128⟩,⟨(R Z2187 u122 122),Z6544,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3488,(R (R Z7457 u16 16) u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4881 u78 78) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),(R Z5679 u127 127),(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨(R u47 Z2418 47),(R Z6830 u92 92),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3778,(R Z7755 u46 46),Z3778,Z3778⟩⟩,⟨⟨Z651,(R (R Z5056 u126 126) u127 127),Z651,Z651⟩,⟨Z1743,(R (R Z5862 u126 126) u127 127),Z1743,Z1743⟩,⟨(R u117 Z2740 117),(R Z7064 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4130 u91 91)⟩,⟨⟨Z950,(R (R Z5220 u91 91) u126 126),Z950,Z950⟩,⟨Z1961,Z6274,Z1961,Z1961⟩,⟨(R u57 Z2951 57),(R Z7283 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4514 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4601,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z5263 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2033,(R (R Z6336 u16 16) u46 46),Z2033,Z2033⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7364,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z249,(R (R Z4804 u78 78) u91 91),Z249,Z249⟩,⟨Z1179,Z5522,Z1179,Z1179⟩,⟨Z2243,(R Z6616 u46 46),Z2243,Z2243⟩,⟨Z3574,(R Z7567 u92 92),Z3574,Z3574⟩⟩,⟨⟨Z493,(R Z4926 u103 103),Z493,Z493⟩,⟨Z1510,(R (R Z5731 u103 103) u127 127),Z1510,Z1510⟩,⟨Z2602,Z6911,Z2602,Z2602⟩,Z3835⟩,⟨⟨Z733,Z5109,Z733,Z733⟩,⟨(R Z1813 u103 103),(R Z6014 u46 46),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2762 53),Z7128,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z4198⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4671 u112 112) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5301 u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2089 57),Z6454,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3353,(R Z7414 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z309,(R Z4840 u78 78),Z309,Z309⟩,⟨(R u96 Z1222 96),(R Z5552 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2328,Z6734,Z2328,Z2328⟩,⟨Z3632,(R Z7619 u46 46),Z3632,Z3632⟩⟩,⟨⟨(R u4 Z555 4),(R Z4995 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1573,(R Z5789 u112 112),Z1573,Z1573⟩,⟨Z2661,(R Z6938 u16 16),Z2661,Z2661⟩,Z3882⟩,⟨⟨(R u96 Z792 96),Z5159,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u68 Z1848 68),Z6132,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2822 53),(R Z7189 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4734 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R Z5445 u91 91),Z1114,Z1114⟩,⟨(R Z2162 u46 46),(R Z6512 u92 92),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3417,(R (R Z7439 u16 16) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4864 u78 78) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R Z5586 u126 126) u127 127),(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨(R u47 Z2406 47),(R Z6784 u16 16),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3691,(R (R Z7701 u46 46) u92 92),Z3691,Z3691⟩⟩,⟨⟨Z637,(R Z5028 u127 127),Z637,Z637⟩,⟨(R u1 Z1663 1),(R (R Z5839 u112 112) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2721 53),(R Z6997 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R Z4029 u78 78)⟩,⟨⟨(R u90 Z899 90),(R (R Z5188 u120 120) u126 126),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1905 117),Z6214,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2929 57),(R Z7239 u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4764 u78 78) u120 120),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1134,(R (R Z5480 u91 91) u127 127),Z1134,Z1134⟩,⟨(R u47 Z2196 47),Z6549,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3496,(R (R Z7464 u16 16) u46 46),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1469,(R (R Z5692 u112 112) u127 127),Z1469,Z1469⟩,⟨(R u47 Z2459 47),Z6850,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3789,(R Z7778 u46 46),Z3789,Z3789⟩⟩,⟨⟨Z669,Z5063,Z669,Z669⟩,⟨Z1750,Z5903,Z1750,Z1750⟩,⟨(R u117 Z2744 117),(R (R Z7071 u16 16) u92 92),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z4142⟩,⟨⟨(R Z967 u91 91),Z5225,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1967,Z6286,Z1967,Z1967⟩,⟨(R u57 Z3011 57),(R Z7297 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4526 u103 103) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4550 u103 103) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R Z5233 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1973,(R Z6309 u16 16),Z1973,Z1973⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7305 u16 16),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4772 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1151,(R (R Z5488 u91 91) u112 112),Z1151,Z1151⟩,⟨Z2224,Z6561,Z2224,Z2224⟩,⟨Z3505,(R Z7472 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4897 u78 78) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1479,(R (R Z5716 u103 103) u127 127),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6861,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3800,(R Z7792 u46 46),Z3800,Z3800⟩⟩,⟨⟨Z716,(R Z5071 u126 126),Z716,Z716⟩,⟨Z1762,Z5966,Z1762,Z1762⟩,⟨(R u117 Z2750 117),(R Z7076 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4622 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5277,Z1023,Z1023⟩,⟨Z2052,Z6409,Z2052,Z2052⟩,⟨(R Z3183 u46 46),(R Z7384 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z264,(R (R (R Z4812 u78 78) u91 91) u127 127),Z264,Z264⟩,⟨Z1189,(R Z5533 u103 103),Z1189,Z1189⟩,⟨(R Z2267 u60 60),Z6646,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3583,(R Z7578 u92 92),Z3583,Z3583⟩⟩,⟨⟨Z518,(R Z4952 u91 91),Z518,Z518⟩,⟨(R u96 (R u90 Z1537 90) 96),(R (R Z5746 u103 103) u127 127),(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨(R Z2611 u122 122),Z6920,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3866⟩,⟨⟨Z742,(R Z5134 u120 120),Z742,Z742⟩,⟨Z1818,Z6054,Z1818,Z1818⟩,⟨(R (R Z2805 u120 120) u126 126),Z7143,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩,Z4232⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4692 u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R (R Z5309 u120 120) u127 127),Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z6466,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,(R (R Z7423 u16 16) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4849 u78 78) u103 103),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u57 Z1254 57),(R Z5565 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2346,(R Z6744 u46 46),Z2346,Z2346⟩,⟨Z3642,Z7646,Z3642,Z3642⟩⟩,⟨⟨(R u68 Z577 68),(R Z5004 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1593,(R (R Z5800 u112 112) u126 126),Z1593,Z1593⟩,⟨Z2670,Z6961,Z2670,Z2670⟩,(R Z3982 u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z5168 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),Z6152,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2880 u64 64),(R Z7194 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4366 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4744 u78 78) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1121,(R (R Z5458 u91 91) u103 103),Z1121,Z1121⟩,⟨Z2173,Z6534,Z2173,Z2173⟩,⟨Z3425,(R Z7448 u16 16),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z373 68),(R Z4871 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1347,Z5667,Z1347,Z1347⟩,⟨(R u47 Z2411 47),(R Z6791 u16 16),(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3727,Z7734,Z3727,Z3727⟩⟩,⟨⟨Z644,(R (R Z5038 u112 112) u120 120),Z644,Z644⟩,⟨Z1706,(R (R Z5846 u112 112) u127 127),Z1706,Z1706⟩,⟨(R u53 Z2729 53),(R Z7023 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z4088⟩,⟨⟨Z913,(R (R Z5211 u91 91) u103 103),Z913,Z913⟩,⟨Z1937,Z6253,Z1937,Z1937⟩,⟨(R u121 Z2939 121),(R Z7253 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4419 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),(R Z5251 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u47 Z1982 47),(R Z6322 u16 16),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7328 u46 46),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4776 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1163,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1163,Z1163⟩,⟨(R Z2236 u111 111),Z6584,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3533,(R (R Z7479 u16 16) u46 46),Z3533,Z3533⟩⟩,⟨⟨(R Z461 u26 26),Z4907,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1496,(R Z5720 u103 103),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6892,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3826,Z7810,Z3826,Z3826⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z5095 u91 91) u112 112),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1782,Z5982,Z1782,Z1782⟩,⟨(R u53 Z2754 53),Z7087,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4653 u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),Z5286,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6418,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z3327,(R Z7402 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R Z279 u78 78),(R Z4818 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1208 u32 32),(R (R Z5538 u103 103) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u124 Z2276 124),Z6666,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3591,Z7588,Z3591,Z3591⟩⟩,⟨⟨Z541,(R (R Z4965 u91 91) u127 127),Z541,Z541⟩,⟨Z1566,(R Z5766 u126 126),Z1566,Z1566⟩,⟨Z2635,Z6930,Z2635,Z2635⟩,Z3875⟩,⟨⟨Z752,(R (R Z5147 u103 103) u127 127),Z752,Z752⟩,⟨(R u4 Z1828 4),Z6070,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2809 53),(R Z7173 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4708 u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1100,(R Z5422 u91 91),Z1100,Z1100⟩,⟨(R u121 Z2126 121),(R Z6478 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,(R Z7428 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4853 u78 78) u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R (R Z5570 u112 112) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R Z6764 u16 16),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3649,Z7658,Z3649,Z3649⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5011 u103 103) u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5819 u112 112) u120 120),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2692 u60 60),Z6976,(R Z2692 u60 60),(R Z2692 u60 60)⟩,(R Z3994 u78 78)⟩,⟨⟨(R Z885 u26 26),(R (R Z5174 u112 112) u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1864 68),(R Z6174 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2914 57),(R (R Z7198 u16 16) u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4377 u103 103)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4756 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,(R Z5465 u91 91),Z1125,Z1125⟩,⟨(R Z2183 u122 122),Z6540,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3451,(R Z7454 u16 16),Z3451,Z3451⟩⟩,⟨⟨Z384,(R (R Z4876 u78 78) u112 112),Z384,Z384⟩,⟨(R (R Z1415 u26 26) u32 32),Z5672,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u47 Z2415 47),Z6820,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3762,Z7743,Z3762,Z3762⟩⟩,⟨⟨(R Z648 u78 78),(R Z5050 u127 127),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1735,(R Z5855 u126 126),Z1735,Z1735⟩,⟨(R u117 Z2737 117),(R Z7049 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4120 u127 127)⟩,⟨⟨Z940,(R Z5216 u91 91),Z940,Z940⟩,⟨(R Z1949 u46 46),Z6266,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2943 121),(R Z7274 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4505 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4586 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z5260 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2000,(R Z6330 u16 16),Z2000,Z2000⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7349 u46 46) u92 92),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z228,(R (R Z4799 u78 78) u91 91),Z228,Z228⟩,⟨Z1176,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1176,Z1176⟩,⟨(R Z2240 u111 111),Z6606,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3546,Z7492,Z3546,Z3546⟩⟩,⟨⟨(R u90 Z476 90),(R Z4920 u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1500,(R (R Z5725 u103 103) u112 112),Z1500,Z1500⟩,⟨Z2582,Z6904,Z2582,Z2582⟩,⟨Z3830,Z7835,Z3830,Z3830⟩⟩,⟨⟨(R u47 Z724 47),(R Z5104 u103 103),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1793,Z5998,Z1793,Z1793⟩,⟨(R u53 Z2758 53),Z7109,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4186 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4666 u112 112) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5294 u112 112) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6434 u46 46),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3341,(R Z7409 u16 16),Z3341,Z3341⟩⟩,⟨⟨Z303,(R (R Z4825 u78 78) u127 127),Z303,Z303⟩,⟨(R u96 Z1213 96),(R Z5544 u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2290 u112 112),Z6722,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3610,Z7595,Z3610,Z3610⟩⟩,⟨⟨Z546,(R Z4978 u127 127),Z546,Z546⟩,⟨Z1570,(R (R Z5772 u112 112) u126 126),Z1570,Z1570⟩,⟨Z2647,(R (R Z6935 u16 16) u92 92),Z2647,Z2647⟩,Z3879⟩,⟨⟨(R Z756 u111 111),(R Z5153 u120 120),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u4 Z1836 4),(R Z6110 u16 16),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2819 53),Z7182,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4718 u120 120) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1105,(R (R Z5429 u91 91) u126 126),Z1105,Z1105⟩,⟨(R Z2158 u46 46),(R Z6494 u92 92),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3412,(R (R Z7434 u16 16) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u90 Z1322 90),(R Z5580 u127 127),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u47 Z2403 47),(R Z6781 u16 16),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3677,(R Z7691 u92 92),Z3677,Z3677⟩⟩,⟨⟨Z603,(R Z5020 u127 127),Z603,Z603⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5833 u120 120) u126 126),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u124 Z2706 124),Z6992,(R u124 Z2706 124),(R u124 Z2706 124)⟩,(R Z4016 u78 78)⟩,⟨⟨(R u90 Z892 90),(R Z5181 u126 126),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u53 Z1888 53),Z6202,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2920 57),(R Z7223 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4394 u112 112)⟩⟩,⟨⟨⟨Z175,(R Z4760 u78 78),Z175,Z175⟩,⟨Z1129,(R (R Z5474 u91 91) u112 112),Z1129,Z1129⟩,⟨(R Z2188 u122 122),Z6545,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3489,(R Z7459 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4882 u78 78) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z5683 u120 120),Z1447,Z1447⟩,⟨(R u47 Z2419 47),(R (R Z6835 u46 46) u92 92),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3780,(R Z7759 u46 46),Z3780,Z3780⟩⟩,⟨⟨Z657,(R Z5058 u91 91),Z657,Z657⟩,⟨Z1744,(R (R Z5865 u120 120) u127 127),Z1744,Z1744⟩,⟨(R u117 Z2741 117),(R Z7068 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z4133⟩,⟨⟨Z956,(R (R Z5221 u91 91) u127 127),Z956,Z956⟩,⟨Z1963,Z6276,Z1963,Z1963⟩,⟨(R u57 Z2952 57),(R Z7294 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4518 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4606 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R Z5264 u103 103) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2038,(R Z6342 u16 16),Z2038,Z2038⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7366 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z250,(R (R Z4805 u78 78) u91 91),Z250,Z250⟩,⟨Z1180,Z5523,Z1180,Z1180⟩,⟨(R Z2263 u60 60),Z6630,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3575,Z7568,Z3575,Z3575⟩⟩,⟨⟨Z512,(R Z4930 u112 112),Z512,Z512⟩,⟨Z1520,(R (R (R Z5734 u103 103) u112 112) u120 120),Z1520,Z1520⟩,⟨Z2605,(R Z6913 u46 46),Z2605,Z2605⟩,Z3837⟩,⟨⟨Z734,(R Z5111 u120 120),Z734,Z734⟩,⟨(R Z1814 u103 103),(R Z6016 u46 46),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2763 53),(R Z7133 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4199⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4672 u112 112) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5302 u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2095 57),Z6456,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3355,(R Z7417 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z315,(R (R Z4842 u78 78) u112 112),Z315,Z315⟩,⟨(R Z1231 u120 120),(R Z5555 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2330,Z6736,Z2330,Z2330⟩,⟨Z3633,(R Z7634 u92 92),Z3633,Z3633⟩⟩,⟨⟨(R u4 Z560 4),(R Z4998 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1578 u32 32),(R Z5792 u120 120),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2663,(R Z6940 u16 16),Z2663,Z2663⟩,Z3883⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z5163 u126 126),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u68 Z1851 68),Z6138,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2845 117),(R Z7190 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4351 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4736 u78 78) u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,(R (R Z5453 u91 91) u127 127),Z1115,Z1115⟩,⟨Z2163,(R Z6516 u92 92),Z2163,Z2163⟩,⟨Z3418,(R (R (R Z7440 u16 16) u46 46) u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4867 u78 78) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z5653 u103 103),(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R u47 Z2407 47),(R Z6785 u16 16),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3696,(R Z7706 u92 92),Z3696,Z3696⟩⟩,⟨⟨Z638,(R Z5029 u112 112),Z638,Z638⟩,⟨(R u65 Z1689 65),(R (R Z5841 u112 112) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2722 53),Z7003,(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R (R Z4041 u78 78) u126 126)⟩,⟨⟨(R u90 Z901 90),(R (R Z5189 u120 120) u127 127),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u117 Z1907 117),(R Z6218 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2935 121),(R Z7242 u92 92),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4413 u126 126)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4766 u78 78) u126 126),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1135,(R (R Z5481 u91 91) u112 112),Z1135,Z1135⟩,⟨Z2198,Z6552,Z2198,Z2198⟩,⟨Z3498,(R Z7466 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1470,(R Z5696 u126 126),Z1470,Z1470⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6851,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3792,Z7782,Z3792,Z3792⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z5064,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1752,Z5914,Z1752,Z1752⟩,⟨(R u117 Z2745 117),(R Z7072 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4146 u103 103)⟩,⟨⟨(R Z968 u91 91),Z5227,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1968,(R Z6294 u16 16),Z1968,Z1968⟩,⟨(R u57 Z3012 57),(R Z7298 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4528 u103 103) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25571 ok25571)
