import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s39287 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17249067261) (lf 7674701303260138422298) (lf 90117)) (node (lf 127005338427555) (lf 139647037456436) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 963883575726948406) (lf 5973286983) (lf 5973286983)) (node (lf 130307766132933) (lf 104466221916222) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624369291) (lf 3244337) (lf 8191210142822503530532) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 16644104312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 9298140911126400680014) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056431) (lf 846759202713157644) (lf 2056431) (lf 2056431))) (node (node (lf 10604437638) (lf 3195229) (lf 1153025970560024632) (lf 10604437638)) (node (lf 93696104730989123407855654) (lf 9371729710346070769708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810629) (lf 1044959917515800588) (lf 1810629) (lf 1810629)) (node (lf 1153051262549885104) (lf 7231844330904412749838) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 52231030431759) (lf 783713199668314119) (lf 8560226107782356140102) (lf 52231030431759)) (node (lf 69823216672815) (lf 119858445107246) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245066907) (lf 1022435873407041568) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543863466164280) (lf 8560009908611962896406) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597579) (lf 3293449) (lf 6789194540624220913696) (lf 1597579)) (node (lf 7046897705) (lf 963872583899070522) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 16643981366) (lf 15638077641) (lf 15638077641)) (node (lf 135805189808295) (lf 124809469460574) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 43433863667727) (lf 3506491) (lf 7674674288259443916838) (lf 43433863667727)) (node (lf 97318524510351) (lf 1144052852877934716) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439695047) (lf 139652339056726) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941733) (lf 7010591487311040937996) (lf 1941733) (lf 1941733))) (node (node (lf 12550660251) (lf 3457383) (lf 1153043562746331192) (lf 12550660251)) (node (lf 16644513960) (lf 9371783753541599313964) (lf 16644513960) (lf 16644513960)) (node (lf 103367511432038939215151126) (lf 1022425976594284558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007219) (lf 846777894545326094) (lf 2007219) (lf 2007219))) (node (node (lf 105014032031887) (lf 783720902222528556) (lf 1153049062452035672) (lf 105014032031887)) (node (lf 3825606689) (lf 138546787041332) (lf 3825606689) (lf 3825606689)) (node (lf 14832853197) (lf 1022438072698765348) (lf 14832853197) (lf 14832853197)) (node (lf 141303956054201) (lf 8191183113528157863958) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 335879) (lf 3227927) (lf 1044938478381236256) (lf 335879)) (node (lf 11745468587) (lf 1026932871938015239) (lf 11745468587) (lf 11745468587)) (node (lf 14698504331) (lf 117660227125306) (lf 14698504331) (lf 14698504331)) (node (lf 128108608659625) (lf 1022438074846249028) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7600842263877932630150) (lf 3211591) (lf 846777896827027504) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 1116979577059983390) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396576851988690042896) (lf 136354877866086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7449731119) (lf 1153030365653811212) (lf 7449731119) (lf 7449731119))) (node (node (lf 14832328845) (lf 3391859) (lf 972891881338503248) (lf 14832328845)) (node (lf 103916399583387) (lf 9298140892434703007788) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076770979996205891734) (lf 1022424877619511318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 8191246159524894654478) (lf 8389566565) (lf 8389566565))) (node (node (lf 1297054836638023696) (lf 1135001673158066220) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 42336097181763) (lf 14362001460) (lf 42336097181763) (lf 42336097181763)) (node (lf 69825364353055) (lf 140754334040102) (lf 69825364353055) (lf 69825364353055)) (node (lf 2056379) (lf 8191246163922941165590) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384593) (lf 3195173) (lf 8560289137286418513952) (lf 1384593)) (node (lf 11068532859376786243596) (lf 14362402902) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510062301381) (lf 125358016593996) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007725) (lf 140754334384208) (lf 1007725) (lf 1007725))) (node (node (lf 11879456911) (lf 3424599) (lf 8191291214212866113584) (lf 11879456911)) (node (lf 3691421747) (lf 9371909846634584522782) (lf 3691421747) (lf 3691421747)) (node (lf 1761491) (lf 1022401787203895308) (lf 1761491) (lf 1761491)) (node (lf 16040730801) (lf 8191029986742780477454) (lf 16040730801) (lf 16040730801))) (node (node (lf 52229017165851) (lf 3416479) (lf 1153030369009254462) (lf 52229017165851)) (node (lf 4228341807) (lf 981880382318624814) (lf 4228341807) (lf 4228341807)) (node (lf 136354006221000) (lf 1022425977399590938) (lf 136354006221000) (lf 136354006221000)) (node (lf 8523800631) (lf 7231817313704694988822) (lf 8523800631) (lf 8523800631))) (node (node (lf 88255274414891845003001860) (lf 1135002772669693998) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 1117019159478976564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144036915530023070) (lf 103366441852984) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 14093884496544902529086) (lf 7674566195271317061658) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 548871) (lf 3162371) (lf 1153025968546758682) (lf 548871)) (node (lf 1035923583082487942) (lf 113258757996598) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028805) (lf 1144027563506122806) (lf 7047028805) (lf 7047028805)) (node (lf 9003074085041039229092) (lf 124807724630084) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9887797105876965343236) (lf 3424565) (lf 8191327236412815376420) (lf 9887797105876965343236)) (node (lf 34637904994343) (lf 17046683655) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465414) (lf 136353267253326) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859755) (lf 8191048000041778364428) (lf 1859755) (lf 1859755))) (node (node (lf 3825410071) (lf 3244383) (lf 7969885253729721565240) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 1135001672419278892) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 1022401787338113038) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 8191075022739054264334) (lf 958515) (lf 958515))) (node (node (lf 88521357615247) (lf 837756396002066439) (lf 1153040265150922822) (lf 88521357615247)) (node (lf 140200551866543) (lf 138550143057966) (lf 140200551866543) (lf 140200551866543)) (node (lf 9224371956933029609626) (lf 1044959918857977888) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956299961) (lf 846767999477399574) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 303109) (lf 3244301) (lf 1153018272367902752) (lf 303109)) (node (lf 15637749927) (lf 12483354682) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 1117018059967332406) (lf 5302231115) (lf 5302231115)) (node (lf 9076843046387410583718) (lf 17181728956) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044590043142) (lf 3408193) (lf 1044938478783889446) (lf 81605370723245044590043142)) (node (lf 131404458762415) (lf 9371720695450234617886) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405532684431) (lf 125358956118106) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484325) (lf 1153022669072302092) (lf 16980484325) (lf 16980484325))) (node (node (lf 14698373275) (lf 3228009) (lf 972881985733853246) (lf 14698373275)) (node (lf 34638576050203) (lf 9150503889449974857772) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804653084887) (lf 1022439170734014478) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023603) (lf 8117396132835138928654) (lf 2023603) (lf 2023603))) (node (node (lf 122606218043535) (lf 837764097751072812) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441185969377509408) (lf 1144016568389681204) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 2072797) (lf 828753599156125734) (lf 2072797) (lf 2072797)) (node (lf 9445854497302812229816) (lf 936852086653059094) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 335877) (lf 3162395) (lf 8117423164328507850784) (lf 335877)) (node (lf 11745452195) (lf 1135019265344110668) (lf 11745452195) (lf 11745452195)) (node (lf 51132458688581) (lf 125356808634426) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835915977) (lf 140754334285892) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140973581) (lf 3342663) (lf 1153022671488221232) (lf 1140973581)) (node (lf 3288719401) (lf 112160789856286) (lf 3288719401) (lf 3288719401)) (node (lf 1513254010118275088) (lf 139654620758136) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1958063) (lf 8191345237617185357836) (lf 1958063) (lf 1958063))) (node (node (lf 1810593) (lf 3539315) (lf 990910677894529112) (lf 1810593)) (node (lf 102816351084699) (lf 136350985551916) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882121) (lf 1022439171270885398) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712114405) (lf 8191327224318187470862) (lf 16712114405) (lf 16712114405))) (node (node (lf 2617548835) (lf 95661135872007) (lf 2617548835) (lf 2617548835)) (node (lf 13490495683) (lf 14630469684) (lf 13490495683) (lf 13490495683)) (node (lf 140202699612375) (lf 1022421580829409328) (lf 140202699612375) (lf 140202699612375)) (node (lf 1711436586065756252) (lf 8117540252421261557782) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1138699) (lf 3211559) (lf 846773497975144484) (lf 1138699)) (node (lf 103915460059277) (lf 1135024762902249558) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 139651667968076) (lf 130306155323533) (lf 130306155323533)) (node (lf 909387) (lf 140754334449752) (lf 909387) (lf 909387))) (node (node (lf 14026940557) (lf 3178841) (lf 1153043562209460272) (lf 14026940557)) (node (lf 12483715234) (lf 126454441230366) (lf 12483715234) (lf 12483715234)) (node (lf 14430134467) (lf 1022413881831981068) (lf 14430134467) (lf 14430134467)) (node (lf 17248919761) (lf 6789095451536813932558) (lf 17248919761) (lf 17248919761))) (node (node (lf 34636831121423) (lf 3539325) (lf 8191345265104976052286) (lf 34636831121423)) (node (lf 4228309023) (lf 1144009971319881774) (lf 4228309023) (lf 4228309023)) (node (lf 52232909905947) (lf 1022439171539320858) (lf 52232909905947) (lf 52232909905947)) (node (lf 17114800375) (lf 8191048005539336503318) (lf 17114800375) (lf 17114800375))) (node (node (lf 1026915284316102818) (lf 102263641554996) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 127007486189767) (lf 1144052852273938484) (lf 127007486189767) (lf 127007486189767)) (node (lf 811075) (lf 1022424879901212728) (lf 811075) (lf 811075)) (node (lf 141304358953199) (lf 8560009910810986151962) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 6789140497428692369440) (lf 286739)) (node (lf 3288670247) (lf 125353386082358) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 1117010363385823286) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 114361826566224) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13758472331) (lf 3408183) (lf 1153049058962374692) (lf 13758472331)) (node (lf 61026184060943) (lf 1117018060974129252) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858300615) (lf 9372081009808703979598) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224444023323630321834) (lf 1153009474932572172) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5973155865) (lf 3375461) (lf 8191291218610912624696) (lf 5973155865)) (node (lf 3825655849) (lf 1144008871808253996) (lf 3825655849) (lf 3825655849)) (node (lf 65427317923927) (lf 1022413881966198798) (lf 65427317923927) (lf 65427317923927)) (node (lf 811091) (lf 8191093037137563779086) (lf 811091) (lf 811091))) (node (node (lf 105014166282391) (lf 963857190736281630) (lf 1153049061244076102) (lf 105014166282391)) (node (lf 139650796044462) (lf 9298276001523035996206) (lf 139650796044462) (lf 139650796044462)) (node (lf 68725718605901) (lf 1022413883442593828) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956283625) (lf 846773497035620374) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 188423) (lf 3162383) (lf 7969822190140798730272) (lf 188423)) (node (lf 12416589993) (lf 1135009369739460666) (lf 12416589993) (lf 12416589993)) (node (lf 13893214411) (lf 1135043453861691446) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755017) (lf 1022425979815510078) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113810124972175) (lf 3424579) (lf 8191210143922015158310) (lf 113810124972175)) (node (lf 105015105904783) (lf 9297942726354516951070) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781587041621250719886) (lf 139652607492186) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484269) (lf 972880883000999948) (lf 16980484269) (lf 16980484269))) (node (node (lf 1319067) (lf 3359083) (lf 140750240579646) (lf 1319067)) (node (lf 11585104751532957843482) (lf 9371873825534146887724) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122609976631495) (lf 1022405086409916438) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 936852086116188174) (lf 1859795) (lf 1859795))) (node (node (lf 8191075032088930599054) (lf 963864887317676076) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97322144410151951708749891) (lf 1026932871938015284) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69825364451415) (lf 1130507971215212582) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056315) (lf 140750106050582) (lf 2056315) (lf 2056315)))) (node (node (node (lf 598033) (lf 3408159) (lf 8191246169420499304480) (lf 598033)) (node (lf 12550758539) (lf 13825531982) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 139650460008506) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 1044959921408114758) (lf 15638241449) (lf 15638241449))) (node (node (lf 2214731789) (lf 3490127) (lf 999902483181191216) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 113260301500446) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448465) (lf 9372081021903331885156) (lf 14027448465) (lf 14027448465)) (node (lf 17114718415) (lf 5903633721598635327502) (lf 17114718415) (lf 17114718415))) (node (node (lf 1810573) (lf 3424633) (lf 1044956072446328924) (lf 1810573)) (node (lf 9224218816401005428890) (lf 9298194935630231552044) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1549304248486510616) (lf 140754333909014) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2007269) (lf 8560289127390813863950) (lf 2007269) (lf 2007269))) (node (node (lf 11476983971) (lf 918829990555516974) (lf 11476983971) (lf 11476983971)) (node (lf 13758963909) (lf 1135026961187029044) (lf 13758963909) (lf 13758963909)) (node (lf 140202699612319) (lf 1022435874480783408) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224522429) (lf 8560289131788860375062) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9597722763) (lf 3375405) (lf 7305739405685070168100) (lf 9597722763)) (node (lf 130304007577741) (lf 14630838362) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 9372081008709192351820) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 614443) (lf 140752723886174) (lf 614443) (lf 614443))) (node (node (lf 7674638256168252850316) (lf 3293529) (lf 936852088934760504) (lf 7674638256168252850316)) (node (lf 1387172460663054386) (lf 8486529181489698734110) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14832787653) (lf 138001326899212) (lf 14832787653) (lf 14832787653)) (node (lf 17248886961) (lf 7674539167076483022862) (lf 17248886961) (lf 17248886961))) (node (node (lf 34636696870935) (lf 3441023) (lf 1153030369411907652) (lf 34636696870935)) (node (lf 8523341855) (lf 7600977388355065577518) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357895706) (lf 1022413883174158368) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17114783959) (lf 6789122477532624715798) (lf 17114783959) (lf 17114783959))) (node (node (lf 1368103) (lf 425991) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 1144016568389681206) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859779) (lf 1022438074040942648) (lf 1859779) (lf 1859779)) (node (lf 140204310388927) (lf 1153018271965249562) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 846768000148488224) (lf 1138823)) (node (lf 3825541157) (lf 138547525812278) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 1035947767908483126) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777095) (lf 120958896332892) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13758734477) (lf 3359035) (lf 1153018272770555942) (lf 13758734477)) (node (lf 91277957943850287122169870) (lf 1135033558995271782) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967751) (lf 125358687682646) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693613) (lf 846773496364531724) (lf 7315693613) (lf 7315693613))) (node (node (lf 10404368998033136959498) (lf 3539301) (lf 8191345261806441168952) (lf 10404368998033136959498)) (node (lf 66524279119897) (lf 8043618180232095678508) (lf 66524279119897) (lf 66524279119897)) (node (lf 47834326425623) (lf 138001326915598) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023669) (lf 1153012773601722382) (lf 2023669) (lf 2023669))) (node (node (lf 122608365609119) (lf 1035914784774340638) (lf 1153049061915164752) (lf 122608365609119)) (node (lf 1144019321196232862) (lf 117653515976756) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 191323345494092) (lf 1022424878559035428) (lf 191323345494092) (lf 191323345494092)) (node (lf 136905641238713) (lf 7010591492808599076886) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1237127) (lf 3293455) (lf 882808891795603488) (lf 1237127)) (node (lf 1400875) (lf 981896878013235276) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 8412634134196832010298) (lf 13893198019) (lf 13893198019)) (node (lf 13282196222757367775272) (lf 1044959920871243838) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 113811198697611) (lf 3260741) (lf 1153035864956862502) (lf 113811198697611)) (node (lf 7010555477762724118670) (lf 10603626526) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 126459138850916) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 8191210129628363997196) (lf 7449927759) (lf 7449927759))) (node (node (lf 1269901) (lf 3539307) (lf 140750643232836) (lf 1269901)) (node (lf 105016045559979) (lf 9371909854331165917228) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804116066455) (lf 828744801452490774) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 8117423154432903200782) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 1026915279751708679) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14161600707) (lf 13825065012) (lf 14161600707) (lf 14161600707)) (node (lf 69825364451359) (lf 1022435873809694758) (lf 69825364451359) (lf 69825364451359)) (node (lf 1007675) (lf 8191210135125922136086) (lf 1007675) (lf 1007675)))) (node (node (node (lf 79791760605869320014184452) (lf 3244321) (lf 8191327234213792120864) (lf 79791760605869320014184452)) (node (lf 11068262641749675245580) (lf 1144027564110495822) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51132458639373) (lf 9298086866831360507980) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712016041) (lf 1022435876628267088) (lf 16712016041) (lf 16712016041))) (node (node (lf 5436088337) (lf 3260753) (lf 8191210149419573297200) (lf 5436088337)) (node (lf 11879686313) (lf 9298086841542593069086) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 124805710831654) (lf 1728595) (lf 1728595)) (node (lf 16040927441) (lf 7231799294908138962958) (lf 16040927441) (lf 16040927441))) (node (node (lf 1302559) (lf 3187075) (lf 140753059151976) (lf 1302559)) (node (lf 16980091053) (lf 9372080991117006307372) (lf 16980091053) (lf 16980091053)) (node (lf 14564384969) (lf 1022418280818081818) (lf 14564384969) (lf 14564384969)) (node (lf 8121147479) (lf 6493947550754970746902) (lf 8121147479) (lf 8121147479))) (node (node (lf 1351717) (lf 11678048302) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 16643981364) (lf 1630279) (lf 1630279)) (node (lf 140202699514015) (lf 140749300326448) (lf 140202699514015) (lf 140202699514015)) (node (lf 9445872513899808129212) (lf 6789122479731647971354) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10403045515) (lf 3408175) (lf 882808892064038948) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 1144034161180262490) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 9298122896727891165262) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 8190993956846249820172) (lf 2056429) (lf 2056429))) (node (node (lf 84022336846697872777953286) (lf 3440987) (lf 140750106329144) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 7895990184446622285868) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810649) (lf 1022431474018287628) (lf 1810649) (lf 1810649)) (node (lf 1153052362330144944) (lf 6493974567954688507918) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 52231030431771) (lf 9060139013) (lf 8191327254005001420868) (lf 52231030431771)) (node (lf 34638576082975) (lf 113261375242286) (lf 34638576082975) (lf 34638576082975)) (node (lf 122610379350219) (lf 1022421579755667488) (lf 122610379350219) (lf 122610379350219)) (node (lf 66528440295513) (lf 7674566193072293806102) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 88859811120682653817520134) (lf 136347495333895) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 1035940071326974006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731139018789) (lf 140749837197368) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445881521099734106302) (lf 1153022670011826202) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 155653) (lf 17249067257) (lf 7969849208440028119066) (lf 155653)) (node (lf 783718705347707014) (lf 102258474139655) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028807) (lf 981897974504865846) (lf 7047028807) (lf 7047028807)) (node (lf 134705812644005) (lf 124807321976894) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7453250302387237781643) (lf 3309873) (lf 1153030367264423972) (lf 7453250302387237781643)) (node (lf 1433647) (lf 16912449541) (lf 1433647) (lf 1433647)) (node (lf 61029271347279) (lf 9371927887421373104206) (lf 61029271347279) (lf 61029271347279)) (node (lf 1958091) (lf 8191029985643268849676) (lf 1958091) (lf 1958091))) (node (node (lf 14362534022) (lf 3244381) (lf 7674728341350577111096) (lf 14362534022)) (node (lf 93696104730989123407855638) (lf 918828887084269612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2007261) (lf 140752723214348) (lf 2007261) (lf 2007261)) (node (lf 974965) (lf 7674566188674247294990) (lf 974965) (lf 974965))) (node (node (lf 86441664369572614550798350) (lf 783713205641134110) (lf 1153035867104346182) (lf 86441664369572614550798350)) (node (lf 69823216672799) (lf 125356003328046) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610245001371) (lf 1022438072430329888) (lf 122610245001371) (lf 122610245001371)) (node (lf 13872496543863466033208) (lf 1153009475603660822) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597603) (lf 3326217) (lf 846773497706709024) (lf 1597603)) (node (lf 11342766245) (lf 981886982408585274) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 16912449590) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394310) (lf 127555966140515) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81604190059559036492267526) (lf 3522875) (lf 8191183122324250886182) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 6420241643651337650206) (lf 105015240155303) (lf 105015240155303)) (node (lf 113813078204559) (lf 9371972927815693402198) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072813) (lf 7231952416195958210572) (lf 2072813) (lf 2072813))) (node (node (lf 14698143899) (lf 3506535) (lf 882809993186279486) (lf 14698143899)) (node (lf 16644513960) (lf 7600977387255553949740) (lf 16644513960) (lf 16644513960)) (node (lf 103367511432038389123694614) (lf 1022431474152505358) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056439) (lf 7010591488410552565774) (lf 2056439) (lf 2056439))) (node (node (lf 122606218076303) (lf 94567060111404) (lf 1153043565162250332) (lf 122606218076303)) (node (lf 175926021652528) (lf 139646432886836) (lf 175926021652528) (lf 175926021652528)) (node (lf 16980353243) (lf 1044959919126413348) (lf 16980353243) (lf 16980353243)) (node (lf 136904835801273) (lf 1153022669743390742) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 598023) (lf 3277079) (lf 140750106132512) (lf 598023)) (node (lf 11611234467) (lf 1026932874287022156) (lf 11611234467) (lf 11611234467)) (node (lf 8043708269824413548682) (lf 9150548933142830039098) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712016103) (lf 1022439174357893188) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842271574581174406) (lf 3227975) (lf 7010591507102250238000) (lf 7600842271574581174406)) (node (lf 8781505959233624260750) (lf 8043618172535514284062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396576851988690042896) (lf 138553901154406) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958119) (lf 8191291194421656813580) (lf 1958119) (lf 1958119))) (node (node (lf 14832607387) (lf 3424627) (lf 990906279848018000) (lf 14832607387)) (node (lf 105015911276715) (lf 9371927868729675431980) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002144061472918) (lf 1022425977131155478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566517) (lf 1153030365788028942) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805829777) (lf 1144008871808172037) (lf 10805829777) (lf 10805829777)) (node (lf 11953832472922519257092) (lf 1117010363385823284) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 12913148743045081579550) (lf 1022418282294476848) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 2072701) (lf 1153030366324899862) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646737) (lf 3227941) (lf 1153043561135718432) (lf 1646737)) (node (lf 103915728511147) (lf 1026938371845161046) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323589) (lf 126457528238156) (lf 130306155323589) (lf 130306155323589)) (node (lf 893003) (lf 1022439175700070488) (lf 893003) (lf 893003))) (node (node (lf 14026940559) (lf 3473751) (lf 1153035865627951152) (lf 14026940559)) (node (lf 3959857203) (lf 119857371365406) (lf 3959857203) (lf 3959857203)) (node (lf 1794259) (lf 1022405085738827788) (lf 1794259) (lf 1794259)) (node (lf 17248919785) (lf 8559964868217642598414) (lf 17248919785) (lf 17248919785))) (node (node (lf 18144022421519) (lf 3441021) (lf 8191291221909447508030) (lf 18144022421519)) (node (lf 4228341791) (lf 11677384750) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 1022431474957811738) (lf 1794139) (lf 1794139)) (node (lf 7986798679) (lf 7674539171474529533974) (lf 7986798679) (lf 7986798679))) (node (node (lf 125905692565667) (lf 1144009971319816199) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 1144040757645852724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144036915261587614) (lf 124807187726392) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 14093884496544902398014) (lf 7969714100451206758426) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 155659) (lf 3195139) (lf 1153042461221421082) (lf 155659)) (node (lf 1035923583015338118) (lf 117656804573238) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 981902372551442486) (lf 5973352521) (lf 5973352521)) (node (lf 9003056068993060733092) (lf 138001864163396) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9887797121270128132100) (lf 3473717) (lf 8191345250811324891172) (lf 9887797121270128132100)) (node (lf 26941189316623) (lf 17046757502) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 138552290541646) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2056395) (lf 6789122472035066576908) (lf 2056395) (lf 2056395))) (node (node (lf 5972893719) (lf 3277151) (lf 8191246182614638837816) (lf 5972893719)) (node (lf 1515577) (lf 1144008871808237612) (lf 1515577) (lf 1515577)) (node (lf 52232775721043) (lf 1022405085873045518) (lf 52232775721043) (lf 52232775721043)) (node (lf 974947) (lf 8560009904213916385294) (lf 974947) (lf 974947))) (node (node (lf 105014166282395) (lf 837756401169678366) (lf 8191345269503022563398) (lf 105014166282395)) (node (lf 140200551866527) (lf 139649654702126) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224362949183415074970) (lf 140752723378208) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905775456473) (lf 7674593214670058078230) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 565253) (lf 3260685) (lf 846777895753285664) (lf 565253)) (node (lf 11879653541) (lf 1026922978682372154) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 1144039658134208566) (lf 6107537483) (lf 6107537483)) (node (lf 9076870067985174806694) (lf 17181409403) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044522893318) (lf 3440961) (lf 140750106181670) (lf 81605370723245044522893318)) (node (lf 131403519221903) (lf 783713200071098398) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491791) (lf 126458467762266) (lf 131406606491791) (lf 131406606491791)) (node (lf 15906676941) (lf 855787292689154060) (lf 15906676941) (lf 15906676941))) (node (node (lf 102815008776331) (lf 3260777) (lf 990896384243367998) (lf 102815008776331)) (node (lf 32439015923739) (lf 9298077842039919706156) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610110881943) (lf 1044959917650018318) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056419) (lf 8191183109130111352846) (lf 2056419) (lf 2056419))) (node (node (lf 122608365592727) (lf 918828887084204039) (lf 122608365592727) (lf 122608365592727)) (node (lf 175925618933792) (lf 927853678659469364) (lf 175925618933792) (lf 175925618933792)) (node (lf 16980353229) (lf 103365233893414) (lf 16980353229) (lf 16980353229)) (node (lf 9187586568371679461560) (lf 972880883672088598) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 598021) (lf 3195163) (lf 8191210140623480274976) (lf 598021)) (node (lf 12550791339) (lf 1144026464598868044) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 126456320278586) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 1022431477910601798) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2214731791) (lf 3408207) (lf 855787295105073200) (lf 2214731791)) (node (lf 3288719377) (lf 9298077834343338311710) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 139654889193596) (lf 14027448525) (lf 14027448525)) (node (lf 17114718439) (lf 1153043559793541132) (lf 17114718439) (lf 17114718439))) (node (node (lf 12684894349) (lf 3252619) (lf 999917877149286488) (lf 12684894349)) (node (lf 9224227824150620029098) (lf 138550008840236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426882073) (lf 1130525562327777302) (lf 66526426882073) (lf 66526426882073)) (node (lf 2040053) (lf 1153040261392826382) (lf 2040053) (lf 2040053))) (node (node (lf 11208532131) (lf 95666571755566) (lf 11208532131) (lf 11208532131)) (node (lf 13758931139) (lf 1026940568519524404) (lf 13758931139) (lf 13758931139)) (node (lf 122610245099679) (lf 1022424879364341808) (lf 122610245099679) (lf 122610245099679)) (node (lf 1711436586065690716) (lf 8191327228716233981974) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1006739467) (lf 3227943) (lf 1153018272636338212) (lf 1006739467)) (node (lf 103915728511141) (lf 1144031962157006934) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793800333) (lf 8486529206778466173004) (lf 121509793800333) (lf 121509793800333)) (node (lf 909355) (lf 1044959922884509788) (lf 909355) (lf 909355))) (node (node (lf 11879587985) (lf 3211609) (lf 1153049059767681072) (lf 11879587985)) (node (lf 31339638579237) (lf 136350046027806) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569923) (lf 1022418279878557708) (lf 14698569923) (lf 14698569923)) (node (lf 17248919729) (lf 846761401870663694) (lf 17248919729) (lf 17248919729))) (node (node (lf 52229017165839) (lf 3359103) (lf 8560280146579838173246) (lf 52229017165839)) (node (lf 8523341879) (lf 7527109347266800336942) (lf 8523341879) (lf 8523341879)) (node (lf 52232909840411) (lf 1044959918455324698) (lf 52232909840411) (lf 52232909840411)) (node (lf 16712130791) (lf 8559982887014198624278) (lf 16712130791) (lf 16712130791))) (node (node (lf 125355601207458) (lf 112159246352436) (lf 125355601207458) (lf 125355601207458)) (node (lf 118211393151171) (lf 963872580610506806) (lf 118211393151171) (lf 118211393151171)) (node (lf 811043) (lf 1022425979412856888) (lf 811043) (lf 811043)) (node (lf 141304358953183) (lf 1153009475872096282) (lf 141304358953183) (lf 141304358953183))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 846766900636844064) (lf 548883)) (node (lf 3825541159) (lf 126452897726518) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 1135024762163740726) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798918) (lf 124808529936464) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552835723) (lf 3424567) (lf 6789194543922755797030) (lf 112711552835723)) (node (lf 25841409253391) (lf 1135032459483644004) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609573945547) (lf 119861129461846) (lf 122609573945547) (lf 122609573945547)) (node (lf 1941613) (lf 846766899294666764) (lf 1941613) (lf 1941613))) (node (node (lf 1269787) (lf 3391845) (lf 1153035866164822072) (lf 1269787)) (node (lf 8120639543) (lf 7527109346167288709164) (lf 8120639543) (lf 8120639543)) (node (lf 52232775720983) (lf 1022418280012775438) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 1153011674090078222) (lf 811059) (lf 811059))) (node (node (lf 122606352326807) (lf 981871589245796382) (lf 8560262142076933308496) (lf 122606352326807)) (node (lf 139650796044446) (lf 9372080992216517935150) (lf 139650796044446) (lf 139650796044446)) (node (lf 191321265094732) (lf 1022418281489170468) (lf 191321265094732) (lf 191321265094732)) (node (lf 141303956283609) (lf 8191147084731138834454) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 319495) (lf 3211535) (lf 8191183119025716002848) (lf 319495)) (node (lf 15637815465) (lf 1144016568389681159) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 1144050653250650166) (lf 13758980291) (lf 13758980291)) (node (lf 66527500754985) (lf 1022431477373730878) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 113811198713999) (lf 3178821) (lf 1153025969352065062) (lf 113811198713999)) (node (lf 105015105872015) (lf 9371729702649489375262) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297806) (lf 9371981937213971415130) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906480301) (lf 990895281510514700) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805797005) (lf 3391851) (lf 936856487249707076) (lf 10805797005)) (node (lf 11585104749883086422042) (lf 117659287601196) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 118211661586583) (lf 1022407285433204758) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859763) (lf 990895281644732430) (lf 1859763) (lf 1859763))) (node (node (lf 8191210140627843104918) (lf 11543085061) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13356277955) (lf 1144026463994478644) (lf 13356277955) (lf 13356277955)) (node (lf 52232909938719) (lf 1022424878693253158) (lf 52232909938719) (lf 52232909938719)) (node (lf 1024123) (lf 7674701301061115166742) (lf 1024123) (lf 1024123)))) (node (node (node (lf 335897) (lf 3490079) (lf 1153030366995988512) (lf 335897)) (node (lf 6862972516324592599178) (lf 1026933973798649934) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140365) (lf 9371972912422530613306) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835899593) (lf 140750776721478) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288473613) (lf 3178833) (lf 1044938479454978096) (lf 3288473613)) (node (lf 11879702701) (lf 8412643126002923978782) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 9298276032309361573990) (lf 14027432137) (lf 14027432137)) (node (lf 17114718383) (lf 6789077437138304417806) (lf 17114718383) (lf 17114718383))) (node (node (lf 1810621) (lf 3449251) (lf 140752253845596) (lf 1810621)) (node (lf 9224227823600260169882) (lf 9371981911925203976236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691900403601495359512) (lf 1022405086678351898) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023543) (lf 1153043559927758862) (lf 2023543) (lf 2023543))) (node (node (lf 12013854883) (lf 927837189810274350) (lf 12013854883) (lf 12013854883)) (node (lf 15369576645) (lf 1144034160575987764) (lf 15369576645) (lf 15369576645)) (node (lf 140202699579599) (lf 1022438073504071728) (lf 140202699579599) (lf 140202699579599)) (node (lf 9445872513900345131228) (lf 1153043560464629782) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10403029131) (lf 3391789) (lf 8117396144929766834212) (lf 10403029131)) (node (lf 130303739076749) (lf 1026940570868416602) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 8043744299713359953998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 109412288176133264657432618) (lf 140754334498910) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812127763) (lf 3342681) (lf 972880885953790008) (lf 1812127763)) (node (lf 1387172460461703204) (lf 9371972897029367824414) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1810643) (lf 1022421578413490188) (lf 1810643) (lf 1810643)) (node (lf 15638077617) (lf 8117261024846317568014) (lf 15638077617) (lf 15638077617))) (node (node (lf 52228882915351) (lf 3473791) (lf 7969930296323065118788) (lf 52228882915351)) (node (lf 34638576148527) (lf 112161863598126) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584816600607743361050) (lf 1022418281220735008) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16577781975) (lf 846764700942467094) (lf 16577781975) (lf 16577781975))) (node (node (lf 56628540203047) (lf 1105972) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 927853678659469366) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859747) (lf 999900278990553144) (lf 1859747) (lf 1859747)) (node (lf 140204310257855) (lf 846777895350632474) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 7969741125347505913888) (lf 1335431)) (node (lf 7046766629) (lf 139646432886791) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 1117012562409111606) (lf 14564270277) (lf 14564270277)) (node (lf 135805324288167) (lf 124809335242844) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 918828891648401546) (lf 3391803) (lf 846777896155938854) (lf 918828891648401546)) (node (lf 91277957943849737030778894) (lf 1144040758250029158) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858267791) (lf 126458199326806) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501005) (lf 8191147079233580695564) (lf 8389501005) (lf 8389501005))) (node (node (lf 10404369013426501148690) (lf 3359079) (lf 8560280143281303289912) (lf 10404369013426501148690)) (node (lf 8120639513) (lf 102266124582956) (lf 8120639513) (lf 8120639513)) (node (lf 52232641372183) (lf 855762001170251790) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 846773496498749454) (lf 2056437) (lf 2056437))) (node (node (lf 87421577519247) (lf 1116979578067157022) (lf 8191345279398627213400) (lf 87421577519247)) (node (lf 4228325425) (lf 119852807667764) (lf 4228325425) (lf 4228325425)) (node (lf 14832853197) (lf 1022425978070679588) (lf 14832853197) (lf 14832853197)) (node (lf 136905641107641) (lf 7305739397988488773654) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1368199) (lf 3326223) (lf 972880884343177248) (lf 1368199)) (node (lf 3154485291) (lf 13690830853) (lf 3154485291) (lf 3154485291)) (node (lf 14698537163) (lf 9298077849736501100602) (lf 14698537163) (lf 14698537163)) (node (lf 13282196222757233557544) (lf 140754334236734) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 113811198828687) (lf 3293509) (lf 1153040263003439142) (lf 113811198828687)) (node (lf 8781505959783715651750) (lf 1116979577059967006) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523156041) (lf 136354743648356) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449927727) (lf 1153025967607234572) (lf 7449927727) (lf 7449927727))) (node (node (lf 1548443) (lf 3285391) (lf 972886383780364358) (lf 1548443)) (node (lf 105016045559963) (lf 119858310889516) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798002144061571270) (lf 1022418280549646358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389599349) (lf 8191210130727875624974) (lf 8389599349) (lf 8389599349))) (node (node (lf 1318945) (lf 1035922481355735084) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1026933971449659444) (lf 14161633475) (lf 14161633475)) (node (lf 69825364418639) (lf 1022439172344627238) (lf 69825364418639) (lf 69825364418639)) (node (lf 2072827) (lf 1153025968278323222) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1187975) (lf 3277089) (lf 8560262115688654241824) (lf 1187975)) (node (lf 11068532859376786292772) (lf 981902375571374166) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 59929625468941) (lf 117661435084876) (lf 59929625468941) (lf 59929625468941)) (node (lf 9150634525732254580904) (lf 1022438075651555408) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5436219409) (lf 3342673) (lf 1153025970023153712) (lf 5436219409)) (node (lf 11879686289) (lf 9371873817837565493278) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 16845865059) (lf 6107619411) (lf 6107619411)) (node (lf 16040927409) (lf 7674521152677973508110) (lf 16040927409) (lf 16040927409))) (node (node (lf 18144022454295) (lf 3219847) (lf 1153029269497610302) (lf 18144022454295)) (node (lf 138551150198956) (lf 95661135921198) (lf 138551150198956) (lf 138551150198956)) (node (lf 16711885015) (lf 103364428587034) (lf 16711885015) (lf 16711885015)) (node (lf 8121147447) (lf 6789095455934860443670) (lf 8121147447) (lf 8121147447))) (node (node (lf 55528894341157) (lf 1026916381612605486) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834058006599) (lf 16912449588) (lf 47834058006599) (lf 47834058006599)) (node (lf 1144036915530088654) (lf 140752723509296) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 9335178535360133824700) (lf 846764701210902554) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11476787339) (lf 3440943) (lf 990895283121127460) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 15301927012) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784587) (lf 9371909873022863589454) (lf 52232238784587) (lf 52232238784587)) (node (lf 1941707) (lf 1152999579327774732) (lf 1941707) (lf 1941707))) (node (node (lf 84023517438318590189256710) (lf 3473755) (lf 7305766438277950718008) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 95669054717996) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443449541) (lf 1022435872064864268) (lf 16443449541) (lf 16443449541)) (node (lf 1071986469257216176) (lf 6789122473134578204686) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 34636696838159) (lf 117656804573189) (lf 8560262135479863541828) (lf 34636696838159)) (node (lf 69823216705583) (lf 8486430111093989425198) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610379350171) (lf 1022424878290599968) (lf 122610379350171) (lf 122610379350171)) (node (lf 66528305946681) (lf 7969714098252183502870) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 88859811120685952419553286) (lf 138547525812276) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1646665) (lf 1117004865827602486) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 140752723574840) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445881521099733975230) (lf 855787293628678170) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 548869) (lf 17249050873) (lf 8117423161029972967450) (lf 548869)) (node (lf 8486285992611741450374) (lf 102263641554998) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 13825065014) (lf 5436416069) (lf 5436416069)) (node (lf 128108474179749) (lf 138001461510206) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155085) (lf 3375413) (lf 8191291207615796346916) (lf 1155085)) (node (lf 26941189349415) (lf 16912449543) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232238784527) (lf 125358150811726) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958059) (lf 5903651734897633214476) (lf 1958059) (lf 1958059))) (node (node (lf 117658348609670) (lf 3342685) (lf 8117450199120411656248) (lf 117658348609670)) (node (lf 93696104703966975552176150) (lf 981879282806980652) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2007237) (lf 140754333827084) (lf 2007237) (lf 2007237)) (node (lf 958563) (lf 7969714093854136991758) (lf 958563) (lf 958563))) (node (node (lf 86441664369572064459407374) (lf 86870478716958) (lf 8117540278809540624454) (lf 86441664369572064459407374)) (node (lf 69823216607263) (lf 126455514972206) (lf 69823216607263) (lf 69823216607263)) (node (lf 9224371956933029675210) (lf 1022439171941974048) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956300009) (lf 8191093041535610290198) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 106663500660870) (lf 3178765) (lf 7674638256163890004000) (lf 106663500660870)) (node (lf 11879653543) (lf 12482723845) (lf 11879653543) (lf 11879653543)) (node (lf 8560262142083443769540) (lf 17046683702) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266394278) (lf 127558584074344) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370651179753903570950) (lf 3350935) (lf 1153022670817132582) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 94568603549726) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 9298194958719975735382) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941709) (lf 7674674273965792755724) (lf 1941709) (lf 1941709))) (node (node (lf 12550627467) (lf 3178857) (lf 891817192441036862) (lf 12550627467)) (node (lf 16644513960) (lf 112161729380396) (lf 16644513960) (lf 16644513960)) (node (lf 122610110882003) (lf 1022435872199081998) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 7305739393590442262542) (lf 2023651) (lf 2023651))) (node (node (lf 122608365592731) (lf 837764092583575557) (lf 1153049062720471132) (lf 122608365592731)) (node (lf 175926021652512) (lf 12482723892) (lf 175926021652512) (lf 175926021652512)) (node (lf 16980353229) (lf 1022413883576811558) (lf 16980353229) (lf 16980353229)) (node (lf 9445854497302812360920) (lf 855787293360242710) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 139269) (lf 3293463) (lf 7674701306558673305632) (lf 139269)) (node (lf 12550774955) (lf 1035940073541779532) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 119859250413626) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 1044959921273897028) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600842271574514024582) (lf 3260743) (lf 7674674293757002055728) (lf 7600842271574514024582)) (node (lf 1450033) (lf 102265185058846) (lf 1450033) (lf 1450033)) (node (lf 1513254010252525584) (lf 139653412798566) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2089199) (lf 1153035863212032012) (lf 2089199) (lf 2089199))) (node (node (lf 1319053) (lf 3473779) (lf 999913479102775376) (lf 1319053)) (node (lf 105015911276699) (lf 125355869110316) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798001593970114710) (lf 1022431474689376278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 8191291195521168441358) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805821584) (lf 1144008872412823596) (lf 10805821584) (lf 10805821584)) (node (lf 97926681079912863791333380) (lf 1135024762163740724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12913288357382309134366) (lf 103365904982064) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 14020088513050675347548) (lf 8191291199919214952470) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1646761) (lf 3309861) (lf 6789149506826970382372) (lf 1646761)) (node (lf 97318390292621) (lf 1035945571099918422) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 136353133035596) (lf 114912724033677) (lf 114912724033677)) (node (lf 892971) (lf 1044959922616074328) (lf 892971) (lf 892971))) (node (node (lf 10805715085) (lf 3490135) (lf 1153040263674527792) (lf 10805715085)) (node (lf 3959873587) (lf 9371927861033094037534) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 1022407284762116108) (lf 1728707) (lf 1728707)) (node (lf 15906709713) (lf 1153003977508569102) (lf 15906709713) (lf 15906709713))) (node (node (lf 34636831121431) (lf 3473789) (lf 1153035866567475262) (lf 34636831121431)) (node (lf 8523341883) (lf 1116988373153005614) (lf 8523341883) (lf 8523341883)) (node (lf 52233044189211) (lf 1022435873004388378) (lf 52233044189211) (lf 52233044189211)) (node (lf 7986798647) (lf 7969687076654419230742) (lf 7986798647) (lf 7986798647))) (node (node (lf 125905692598437) (lf 1144009971924451374) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 1135043453861691444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827491) (lf 855785090914435128) (lf 827491) (lf 827491)) (node (lf 14093884496544365527102) (lf 8117288053041151606810) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 286731) (lf 3227907) (lf 8560289133987883630618) (lf 286731)) (node (lf 1384489) (lf 119855827861558) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 14362001462) (lf 7047094345) (lf 7047094345)) (node (lf 9003074083391570215076) (lf 108864268427334) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9887797121270329483268) (lf 3522869) (lf 8560280132286187012132) (lf 9887797121270329483268)) (node (lf 61026184060967) (lf 1035953267681312868) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 139651802185806) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056363) (lf 846764700271378444) (lf 2056363) (lf 2056363))) (node (node (lf 3825475609) (lf 3318163) (lf 1153030368606601272) (lf 3825475609)) (node (lf 3825655861) (lf 918828887084285996) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587159) (lf 1022407284896333838) (lf 48934106587159) (lf 48934106587159)) (node (lf 974931) (lf 1153009475066789902) (lf 974931) (lf 974931))) (node (node (lf 122606352326811) (lf 918821194462494750) (lf 1153042464174211142) (lf 122606352326811)) (node (lf 140200551768223) (lf 8486529190285791756334) (lf 140200551768223) (lf 140200551768223)) (node (lf 9224371956382669815962) (lf 140754333990944) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456441) (lf 8191102048734865047574) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1105927) (lf 3293453) (lf 7010591498306157215776) (lf 1105927)) (node (lf 12416524453) (lf 1035930177937129530) (lf 12416524453) (lf 12416524453)) (node (lf 5302214723) (lf 1117019159478976566) (lf 5302214723) (lf 5302214723)) (node (lf 1908841) (lf 17181925564) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 3522881) (lf 7674701309857208188966) (lf 87420906365067)) (node (lf 105015105904807) (lf 95668115193886) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125297862) (lf 136354072559706) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 882808890453426188) (lf 15906676909) (lf 15906676909))) (node (node (lf 120409073901723) (lf 3309929) (lf 999903583498125374) (lf 120409073901723)) (node (lf 11585104751532957909034) (lf 9371864818334892130348) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 119311441649815) (lf 140752723230734) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 1153022669206519822) (lf 2056403) (lf 2056403))) (node (node (lf 122608365592719) (lf 918828891043889196) (lf 122608365592719) (lf 122608365592719)) (node (lf 1597507) (lf 981896874993221684) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 124807187578918) (lf 1826911) (lf 1826911)) (node (lf 9445854497302006923448) (lf 990895282181603350) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 204817) (lf 3244315) (lf 1153025968949411872) (lf 204817)) (node (lf 11745452171) (lf 963883579015348302) (lf 11745452171) (lf 11745452171)) (node (lf 51132458688525) (lf 136351925076026) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712016101) (lf 1022435875957178438) (lf 16712016101) (lf 16712016101))) (node (node (lf 3288473615) (lf 3440975) (lf 972880885416919088) (lf 3288473615)) (node (lf 3288703017) (lf 7896134291938117009438) (lf 3288703017) (lf 3288703017)) (node (lf 114912858316945) (lf 9150621013826612281444) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911055) (lf 1153049057351761932) (lf 16040911055) (lf 16040911055))) (node (node (lf 14832607393) (lf 3375481) (lf 140751985410136) (lf 14832607393)) (node (lf 9224227824150620029082) (lf 139649520484396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1549304248486510664) (lf 1044959918186889238) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16980549861) (lf 8191345238716696985614) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476967587) (lf 837765192095219719) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 1035947767908483124) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699612367) (lf 1022425978875985968) (lf 140202699612367) (lf 140202699612367)) (node (lf 14020088513050675347548) (lf 8191345243114743496726) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1812045835) (lf 3260711) (lf 846777896021721124) (lf 1812045835)) (node (lf 97318390243469) (lf 14630469637) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 9371972922318135263308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811083) (lf 140752723869788) (lf 811083) (lf 811083))) (node (node (lf 14027071633) (lf 3227993) (lf 855787295641944120) (lf 14027071633)) (node (lf 1387139475112869924) (lf 138549069316126) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14564352197) (lf 103363489062924) (lf 14564352197) (lf 14564352197)) (node (lf 15906513073) (lf 7010456380421731205134) (lf 15906513073) (lf 15906513073))) (node (node (lf 52231030448159) (lf 3383707) (lf 1153042463637340222) (lf 52231030448159)) (node (lf 4228243487) (lf 102266258800686) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608357357961290) (lf 1022407286104293408) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130775) (lf 1153006177068728342) (lf 16712130775) (lf 16712130775))) (node (node (lf 125355869642914) (lf 119855827861556) (lf 125355869642914) (lf 125355869642914)) (node (lf 127007486173379) (lf 12482723894) (lf 127007486173379) (lf 127007486173379)) (node (lf 1876195) (lf 1022431476971077688) (lf 1876195) (lf 1876195)) (node (lf 141304358953151) (lf 8191102050933888303130) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 8191093047033168429088) (lf 548899)) (node (lf 7046766631) (lf 136347495350279) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 1144031961552699446) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 118759873077336) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11611021453) (lf 3473719) (lf 846773498109362214) (lf 11611021453)) (node (lf 34637770711055) (lf 1144039658738401380) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 9298140915524447191126) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501029) (lf 7231862344203410636812) (lf 8389501029) (lf 8389501029))) (node (node (lf 50031738740763) (lf 3424613) (lf 8191327247407931654200) (lf 50031738740763)) (node (lf 66524279136281) (lf 7600896322462261133356) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106488855) (lf 103363623280654) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 846767998940528654) (lf 679987) (lf 679987))) (node (node (lf 105014166282383) (lf 10604306462) (lf 8191345275000580702288) (lf 105014166282383)) (node (lf 1144019321196232862) (lf 112155286749236) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 191323345494106) (lf 103365099675684) (lf 191323345494106) (lf 191323345494106)) (node (lf 141303956283577) (lf 1153018271696814102) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 581639) (lf 3244303) (lf 1153022670414479392) (lf 581639)) (node (lf 15637881001) (lf 1144016568994218042) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 1144052852273938486) (lf 14698520779) (lf 14698520779)) (node (lf 13282128667113555558440) (lf 1130524465500487742) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96217938911371) (lf 3195205) (lf 8191246172719034187814) (lf 96217938911371)) (node (lf 131403384938639) (lf 86865042898974) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 9298276025712291807322) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 999902480765272076) (lf 1957999) (lf 1957999))) (node (node (lf 12684894363) (lf 3457387) (lf 990899682778251332) (lf 12684894363)) (node (lf 94905178124557991190806554) (lf 9150548925446248644652) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804653068487) (lf 1022408384944848918) (lf 135804653068487) (lf 135804653068487)) (node (lf 1728691) (lf 999902480899489806) (lf 1728691) (lf 1728691))) (node (node (lf 8191210140627843104910) (lf 11543085063) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13624713411) (lf 963883575726948404) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451407) (lf 1022425978204897318) (lf 69825364451407) (lf 69825364451407)) (node (lf 1040507) (lf 7969849206241004863510) (lf 1040507) (lf 1040507)))) (node (node (node (lf 598041) (lf 3178785) (lf 8191291205416773091360) (lf 598041)) (node (lf 1417261) (lf 1117005966346223694) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 9372080998813587701818) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899561) (lf 140752723689542) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5435957261) (lf 3211601) (lf 140750106263600) (lf 5435957261)) (node (lf 11879702697) (lf 8486430102297896402974) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 9372081023002843512934) (lf 14027432081) (lf 14027432081)) (node (lf 16040714415) (lf 846759202847375374) (lf 16040714415) (lf 16040714415))) (node (node (lf 14832607373) (lf 3473785) (lf 1044957171957956702) (lf 14832607373)) (node (lf 12685107373) (lf 9298276000423524368428) (lf 12685107373) (lf 12685107373)) (node (lf 12691900403601495359512) (lf 1022407285701640218) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523817079) (lf 1153049057485979662) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013887651) (lf 963865986829303854) (lf 12013887651) (lf 12013887651)) (node (lf 15369609413) (lf 15301640244) (lf 15369609413) (lf 15369609413)) (node (lf 122609976598687) (lf 1022439173015715888) (lf 122609976598687) (lf 122609976598687)) (node (lf 9445872513900345131196) (lf 1153049058022850582) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11476770955) (lf 3457325) (lf 1153022670682914852) (lf 11476770955)) (node (lf 130304812884109) (lf 1035947770123173978) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854107422429315212) (lf 117661569302606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958125) (lf 140753059471464) (lf 1958125) (lf 1958125))) (node (node (lf 1237015) (lf 3359067) (lf 990895284463304760) (lf 1237015)) (node (lf 1387172460663054372) (lf 6862972516317008347180) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1728709) (lf 1022424876948422668) (lf 1728709) (lf 1728709)) (node (lf 17248690353) (lf 8191048001141289992206) (lf 17248690353) (lf 17248690353))) (node (node (lf 34636696870927) (lf 3506559) (lf 8191291225207982391364) (lf 34636696870927)) (node (lf 34638576148511) (lf 9298077843139431333934) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825607806998102042) (lf 103364831240224) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1144050661371723990) (lf 7010483406417541988374) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 88858040197222780681601030) (lf 125353386082356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 981896874993221686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 1022439173552586808) (lf 1876069) (lf 1876069)) (node (lf 140203773386943) (lf 7010591495007622332442) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 8191102054232423186464) (lf 1597575)) (node (lf 3825606697) (lf 139647037456438) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 15301640246) (lf 15638012101) (lf 15638012101)) (node (lf 128108608413863) (lf 138003474776156) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1171471) (lf 3440955) (lf 7010591501604692099110) (lf 1171471)) (node (lf 97318524510375) (lf 1135043454599921784) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609573945487) (lf 136353804124246) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389500973) (lf 1153018271025725452) (lf 8389500973) (lf 8389500973))) (node (node (lf 10404369013426501148682) (lf 3408231) (lf 1153042463234687032) (lf 10404369013426501148682)) (node (lf 1515688) (lf 8486340038001930223660) (lf 1515688) (lf 1515688)) (node (lf 65427317907479) (lf 1022421578547707918) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007267) (lf 7674638246268285353998) (lf 2007267) (lf 2007267))) (node (node (lf 105014032031895) (lf 1134993976576671774) (lf 1153042465382170712) (lf 105014032031895)) (node (lf 4228325409) (lf 442420) (lf 4228325409) (lf 4228325409)) (node (lf 16980353243) (lf 1022431475628900388) (lf 16980353243) (lf 16980353243)) (node (lf 141303956185305) (lf 7674674279463350894614) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1630343) (lf 3162391) (lf 990895282852692000) (lf 1630343)) (node (lf 3959791659) (lf 13690830855) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 9371864826031473524794) (lf 13893197963) (lf 13893197963)) (node (lf 15638257893) (lf 1022425980218163268) (lf 15638257893) (lf 15638257893))) (node (node (lf 6420178585566483398790) (lf 3342661) (lf 1153042462026727462) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 1144001175226843166) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523155985) (lf 138553766936676) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523735119) (lf 8191237151226128269324) (lf 8523735119) (lf 8523735119))) (node (node (lf 1810587) (lf 3482023) (lf 999907981544636486) (lf 1810587)) (node (lf 103916399648939) (lf 8486484153190006341676) (lf 103916399648939) (lf 103916399648939)) (node (lf 8191327264458147414166) (lf 103364160151574) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131109) (lf 1153025967741452302) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214846489) (lf 1116987273641295879) (lf 2214846489) (lf 2214846489)) (node (lf 8338874188302428700867) (lf 1117005965339246644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232641437727) (lf 1044959919260631078) (lf 52232641437727) (lf 52232641437727)) (node (lf 2089211) (lf 8191237156723686408214) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1384583) (lf 3326241) (lf 8191345248612301635616) (lf 1384583)) (node (lf 11068532859376786292748) (lf 14362001413) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724082829) (lf 119860458373196) (lf 114912724082829) (lf 114912724082829)) (node (lf 909421) (lf 1022439175163199568) (lf 909421) (lf 909421))) (node (node (lf 9731956877) (lf 3359063) (lf 1153029268558086192) (lf 9731956877)) (node (lf 797232803100295312) (lf 8043744273325080887326) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839151171) (lf 1022395190134030348) (lf 5839151171) (lf 5839151171)) (node (lf 17248936145) (lf 7969669057857863204878) (lf 17248936145) (lf 17248936145))) (node (node (lf 18144022454287) (lf 3375485) (lf 8117459209618201296958) (lf 18144022454287)) (node (lf 1564735) (lf 11677368366) (lf 1564735) (lf 1564735)) (node (lf 136903762043081) (lf 124807187480602) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800679) (lf 846761402407534614) (lf 8523800679) (lf 8523800679))) (node (node (lf 88253503491431971867082756) (lf 1035923580867362862) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630151028807) (lf 17046683700) (lf 56630151028807) (lf 56630151028807)) (node (lf 1004422578034032798) (lf 140749300523056) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 2089087) (lf 7010483408616565243930) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13624270987) (lf 3457327) (lf 999902482375884836) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 15435874309) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523139599) (lf 119860592590926) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941675) (lf 5682272791614206427148) (lf 1941675) (lf 1941675))) (node (node (lf 84023517546404981246148614) (lf 3490139) (lf 7674701319752812838968) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 9150368781461153497132) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777861) (lf 1022438071088152588) (lf 1777861) (lf 1777861)) (node (lf 1153052362329948336) (lf 846764700405596174) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 52228882882575) (lf 125353386082309) (lf 8191345268403510935620) (lf 52228882882575)) (node (lf 69823216705567) (lf 117659421818926) (lf 69823216705567) (lf 69823216705567)) (node (lf 121510733439131) (lf 1022425977802244128) (lf 121510733439131) (lf 121510733439131)) (node (lf 66527500640313) (lf 8117288050842128351254) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 96218610196643) (lf 139646432870405) (lf 96218610196643) (lf 96218610196643)) (node (lf 4899528773) (lf 1135019264605519926) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280612) (lf 140749837393976) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445881521099197104318) (lf 999902481704796186) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 90119) (lf 141304291885304) (lf 8191210137324945391642) (lf 90119)) (node (lf 1035920284480454790) (lf 112159246352438) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 1117005965339246646) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229124) (lf 107764756799556) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9887652990688889487364) (lf 3391797) (lf 1153035864822644772) (lf 9887652990688889487364)) (node (lf 26941189349391) (lf 16912539772) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104501263) (lf 126457662455886) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859787) (lf 6493947545257412608012) (lf 1859787) (lf 1859787))) (node (node (lf 2214797335) (lf 3162463) (lf 7674737348549831868472) (lf 2214797335)) (node (lf 93696104730989123407757334) (lf 11543150636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269854691524) (lf 1022399588314824718) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 958547) (lf 8117288046444081840142) (lf 958547) (lf 958547))) (node (node (lf 88521357615255) (lf 86870478733342) (lf 8560262136579375169606) (lf 88521357615255)) (node (lf 105015911243935) (lf 136351119769646) (lf 105015911243935) (lf 105015911243935)) (node (lf 9224371956933029675162) (lf 1130525562998865952) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956299993) (lf 6789149499130388987926) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 106501) (lf 3195149) (lf 8191147090228696973344) (lf 106501)) (node (lf 12416524455) (lf 12482723847) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 1035953265466703926) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 17181409379) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81605370723237347941498886) (lf 3375425) (lf 855787294433984550) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 9297933719155262193694) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609439662223) (lf 9372081014206750490710) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941677) (lf 8117396131735627300876) (lf 1941677) (lf 1941677))) (node (node (lf 14698111115) (lf 3211625) (lf 936853188714823742) (lf 14698111115)) (node (lf 1531963) (lf 8486421102795223040044) (lf 1531963) (lf 1531963)) (node (lf 122610110881991) (lf 1022438071222370318) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023635) (lf 7674674275065304383502) (lf 2023635) (lf 2023635))) (node (node (lf 105014031999119) (lf 837764092583575559) (lf 1153049062854688862) (lf 105014031999119)) (node (lf 175926021586976) (lf 1116994970222805044) (lf 175926021586976) (lf 175926021586976)) (node (lf 1810637) (lf 1022418281623388198) (lf 1810637) (lf 1810637)) (node (lf 9445854497302812360888) (lf 891816090379272214) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 204805) (lf 3326231) (lf 7969849211738563002400) (lf 204805)) (node (lf 11611234443) (lf 1117004866834595916) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921869) (lf 9298140900131284402234) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257833) (lf 140752723673156) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 3293511) (lf 8191183127821809025072) (lf 1187857)) (node (lf 3288719405) (lf 9371783745845017919518) (lf 3288719405) (lf 3288719405)) (node (lf 1513254010252492816) (lf 138555109113976) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1958095) (lf 1153040261258608652) (lf 1958095) (lf 1958095))) (node (node (lf 1548449) (lf 3506547) (lf 140751448539216) (lf 1548449)) (node (lf 105015911211163) (lf 126455380754476) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 1022435872735952918) (lf 1777753) (lf 1777753)) (node (lf 16980582645) (lf 1153035863346249742) (lf 16980582645) (lf 16980582645))) (node (node (lf 1335331) (lf 95666571739182) (lf 1335331) (lf 1335331)) (node (lf 11953940559313576148996) (lf 1144031961552699444) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 122610245099727) (lf 124807187660848) (lf 122610245099727) (lf 122610245099727)) (node (lf 1711436586065756268) (lf 1153035863883120662) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 109962438246534) (lf 3162407) (lf 1153012775078117412) (lf 109962438246534)) (node (lf 95119232770189) (lf 1117010364392734806) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 138552156323916) (lf 121510062301325) (lf 121510062301325)) (node (lf 909411) (lf 140752723837016) (lf 909411) (lf 909411))) (node (node (lf 11879456909) (lf 3539287) (lf 1153042462697816112) (lf 11879456909)) (node (lf 12550824099) (lf 125354929586206) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 1022408384273760268) (lf 14698602707) (lf 14698602707)) (node (lf 15906709681) (lf 5903651735997144842254) (lf 15906709681) (lf 15906709681))) (node (node (lf 52229017165847) (lf 3506557) (lf 1153040264614051902) (lf 52229017165847)) (node (lf 4228309039) (lf 1135002771930923054) (lf 4228309039) (lf 4228309039)) (node (lf 51133398278171) (lf 1022438072027676698) (lf 51133398278171) (lf 51133398278171)) (node (lf 7986667575) (lf 8117261029244364079126) (lf 7986667575) (lf 7986667575))) (node (node (lf 94569275629730) (lf 9060139060) (lf 94569275629730) (lf 94569275629730)) (node (lf 98531217821735768226848774) (lf 1144050653250650164) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 843875) (lf 1022421581366280248) (lf 843875) (lf 843875)) (node (lf 115457101795695841518534718) (lf 8191075029336124031002) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 1153043560733065242) (lf 548875)) (node (lf 2751782949) (lf 1105974) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 1035945568885194806) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 124807858847814) (lf 1892455) (lf 1892455))) (node (node (lf 11610988683) (lf 3359031) (lf 1153043561404153892) (lf 11610988683)) (node (lf 34637904994319) (lf 1117018059967332359) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644899552838074382) (lf 9371972923417646891086) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1663147) (lf 8191075021639542636556) (lf 1663147) (lf 1663147))) (node (node (lf 5972959257) (lf 3514795) (lf 8117504242315940200504) (lf 5972959257)) (node (lf 66524279136309) (lf 11543167020) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232775721031) (lf 1022408384407977998) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 846766899428884494) (lf 974899) (lf 974899))) (node (node (lf 88521357582479) (lf 927828393717252126) (lf 1153043563685855302) (lf 88521357582479)) (node (lf 105015844126878) (lf 9371972905825460846638) (lf 105015844126878) (lf 105015844126878)) (node (lf 1810525) (lf 1022408385884373028) (lf 1810525) (lf 1810525)) (node (lf 136905775325369) (lf 1153012774138593302) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 122887) (lf 3326221) (lf 7674674284960909033504) (lf 122887)) (node (lf 15637749925) (lf 1116994971229945914) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 1144040757645852726) (lf 6107553867) (lf 6107553867)) (node (lf 66527500755045) (lf 1022424880303865918) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 96217938927759) (lf 3547567) (lf 8117423167627042734118) (lf 96217938927759)) (node (lf 96218744414351) (lf 8412499010814847860766) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191291231262545068174) (lf 138553095848026) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484301) (lf 936852085981970444) (lf 16980484301) (lf 16980484301))) (node (node (lf 981886983952621706) (lf 3342697) (lf 1044939579771912254) (lf 981886983952621706)) (node (lf 11585104751532957909018) (lf 113261241024556) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 135804250415255) (lf 140754333843470) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056371) (lf 855787292823371790) (lf 2056371) (lf 2056371))) (node (node (lf 7010483411371519295630) (lf 927836090298646572) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4765294659) (lf 13690830900) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938767) (lf 1022421580158320678) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445854496202495295672) (lf 999902481436360726) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 335889) (lf 3277083) (lf 7969885240535582031904) (lf 335889)) (node (lf 12550758563) (lf 981897977524863054) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140421) (lf 138550948364346) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638241481) (lf 1022439174492110918) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957263) (lf 3457359) (lf 990895283926433840) (lf 5435957263)) (node (lf 3288702993) (lf 8043708244528061857822) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 9371981942711529554020) (lf 14027448521) (lf 14027448521)) (node (lf 16040911023) (lf 5682272792713718054926) (lf 16040911023) (lf 16040911023))) (node (node (lf 1548429) (lf 3408249) (lf 999920076172542044) (lf 1548429)) (node (lf 9224227824150619963546) (lf 9371972904725949218860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1549287205854838808) (lf 140752723296278) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2072821) (lf 1153042460416114702) (lf 2072821) (lf 2072821))) (node (node (lf 12013838499) (lf 837765197262700590) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 1117012562409111604) (lf 15369543875) (lf 15369543875)) (node (lf 122610245034143) (lf 1022431476434206768) (lf 122610245034143) (lf 122610245034143)) (node (lf 141304224653501) (lf 1153042460952985622) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1812062219) (lf 3309863) (lf 7010591500505180471332) (lf 1812062219)) (node (lf 130304812916909) (lf 14630469639) (lf 130304812916909) (lf 130304812916909)) (node (lf 8117504253868195217548) (lf 9298194953222417596492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811051) (lf 140754334482524) (lf 811051) (lf 811051))) (node (node (lf 14027202705) (lf 3277145) (lf 891816092660973624) (lf 14027202705)) (node (lf 11363716797751741530148) (lf 139648580960286) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1777875) (lf 124807187365900) (lf 1777875) (lf 1777875)) (node (lf 17248886993) (lf 7231817309306648477710) (lf 17248886993) (lf 17248886993))) (node (node (lf 17044242358287) (lf 3408255) (lf 1153043563148984382) (lf 17044242358287)) (node (lf 8523341871) (lf 9371783754641110941742) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961242) (lf 1022408385615937568) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114783975) (lf 6493974572352735019030) (lf 17114783975) (lf 17114783975))) (node (node (lf 125355869667493) (lf 425989) (lf 125355869667493) (lf 125355869667493)) (node (lf 127008023109831) (lf 1135009369000722486) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892579) (lf 1022435875017654328) (lf 1892579) (lf 1892579)) (node (lf 141304358756543) (lf 8191147086930162090010) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 6789149504627947126816) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 136348502523958) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 14630469686) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563297027211302) (lf 124809066807384) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13758505101) (lf 3522871) (lf 8191147093527231856678) (lf 13758505101)) (node (lf 91277957943850287122169894) (lf 1117019160485757030) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945543) (lf 9371927891819419615318) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315693645) (lf 1153011673955860492) (lf 7315693645) (lf 7315693645))) (node (node (lf 10404224882845061103626) (lf 3457381) (lf 1153040264211398712) (lf 10404224882845061103626)) (node (lf 8120639541) (lf 7896044227642150830124) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470487) (lf 124807187382286) (lf 52232641470487) (lf 52232641470487)) (node (lf 111830139851395718072385586) (lf 8191102044336818536462) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606352326799) (lf 1026907585519583262) (lf 1153043564356943952) (lf 122606352326799)) (node (lf 139650795946142) (lf 113254932594740) (lf 139650795946142) (lf 139650795946142)) (node (lf 1567320846287716428) (lf 124807187562532) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 136905641238745) (lf 846777895082197014) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1171591) (lf 3260687) (lf 855787294031331360) (lf 1171591)) (node (lf 8560118009301034123428) (lf 927853682484691020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980235) (lf 112162668904506) (lf 13758980235) (lf 13758980235)) (node (lf 108807751456828358694338600) (lf 1130525565012131902) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113810124955787) (lf 3227973) (lf 1153030367398641702) (lf 113810124955787)) (node (lf 131404458745999) (lf 927828389891833886) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092016033906830) (lf 9372081016405773746266) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735143) (lf 140750105968652) (lf 8523735143) (lf 8523735143))) (node (node (lf 14832378011) (lf 3506539) (lf 999906882033008708) (lf 14832378011)) (node (lf 105016045559987) (lf 9298122878036193493036) (lf 105016045559987) (lf 105016045559987)) (node (lf 122609976533143) (lf 1022413882503069718) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 140750105985038) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8191210140627843072142) (lf 11543830572) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13624729795) (lf 981897974504865844) (lf 13624729795) (lf 13624729795)) (node (lf 52232909873183) (lf 1022431475763118118) (lf 52232909873183) (lf 52232909873183)) (node (lf 1007707) (lf 8117423158830949711894) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598057) (lf 3211553) (lf 1153035864554209312) (lf 598057)) (node (lf 26941055082509) (lf 1135020364855738446) (lf 26941055082509) (lf 26941055082509)) (node (lf 59929625468997) (lf 113263388508236) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712016073) (lf 140754334302278) (lf 16712016073) (lf 16712016073))) (node (node (lf 3288604689) (lf 3244369) (lf 7674701315354766327856) (lf 3288604689)) (node (lf 11879702673) (lf 9150512888952648220702) (lf 11879702673) (lf 11879702673)) (node (lf 941365585509941392) (lf 9372081032898448162936) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17248936169) (lf 7010438366023221690382) (lf 17248936169) (lf 17248936169))) (node (node (lf 990895282853200012) (lf 3506553) (lf 140752388063326) (lf 990895282853200012)) (node (lf 16980091067) (lf 9372062976718496792620) (lf 16980091067) (lf 16980091067)) (node (lf 1549304248486395928) (lf 1022408385213284378) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 8121147495) (lf 5903651740395191353366) (lf 8121147495) (lf 8121147495))) (node (node (lf 8338730055520019054755) (lf 981880385338818606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878649893058) (lf 15435874356) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 140202699579551) (lf 1044959919931719728) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345000124) (lf 6493974574551758274586) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13624254603) (lf 3522861) (lf 855787294299766820) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 1117012563415990362) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 9150548944137946316878) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941731) (lf 140754334580840) (lf 1941731) (lf 1941731))) (node (node (lf 47832447049751) (lf 3391835) (lf 999902483718062136) (lf 47832447049751)) (node (lf 34638441930791) (lf 7527055302971760164908) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832836805) (lf 1022425976460066828) (lf 14832836805) (lf 14832836805)) (node (lf 1153052362330144976) (lf 1153006176531857422) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 52228882915343) (lf 3539327) (lf 8560226106682844512324) (lf 52228882915343)) (node (lf 69823216705591) (lf 9371864819434403758126) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610379350227) (lf 124807187529760) (lf 122610379350227) (lf 122610379350227)) (node (lf 2039929) (lf 7231844335302459260950) (lf 2039929) (lf 2039929))) (node (node (lf 88859811084653856798556166) (lf 126452897726516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093574) (lf 13690830902) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 64328477483045) (lf 1044959920468590648) (lf 64328477483045) (lf 64328477483045)) (node (lf 9445881521099734106334) (lf 8191183115727181119514) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1335435) (lf 3260681) (lf 1153012774809681952) (lf 1335435)) (node (lf 7046832169) (lf 927843786880041018) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 15435874358) (lf 14564335817) (lf 14564335817)) (node (lf 131407143297191) (lf 122058407960670) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 43432789811215) (lf 3473723) (lf 7305739406784581795878) (lf 43432789811215)) (node (lf 105015240155307) (lf 1144050653854679160) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967695) (lf 138552827412566) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315497005) (lf 846777894411108364) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671579275) (lf 3424615) (lf 8560289150480558047288) (lf 10671579275)) (node (lf 2031801) (lf 9150422824656682041388) (lf 2031801) (lf 2031801)) (node (lf 103367511432038939215151174) (lf 1022424877082640398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007251) (lf 1153018271159943182) (lf 2007251) (lf 2007251))) (node (node (lf 122606218076311) (lf 1144001175831429150) (lf 8560289168072744091736) (lf 122606218076311)) (node (lf 4228259873) (lf 136347495350324) (lf 4228259873) (lf 4228259873)) (node (lf 1810651) (lf 1022435873675477028) (lf 1810651) (lf 1810651)) (node (lf 141303956185273) (lf 7969822184643240591382) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 204807) (lf 3211543) (lf 999902482107449376) (lf 204807)) (node (lf 3959808043) (lf 13691314252) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 113262180548666) (lf 14698504387) (lf 14698504387)) (node (lf 136904835916005) (lf 1022431477776384068) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7600770206283894702214) (lf 3162439) (lf 1153043561538371622) (lf 7600770206283894702214)) (node (lf 8781505959783715651726) (lf 10603642910) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1513254010252525640) (lf 139653278580836) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 8523735087) (lf 1153029266142167052) (lf 8523735087) (lf 8523735087))) (node (node (lf 12684845197) (lf 3359091) (lf 140750777450566) (lf 12684845197)) (node (lf 103916399648923) (lf 9150566939844758159404) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002144061571222) (lf 124807187447830) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131061) (lf 1153029266276384782) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214846481) (lf 1116987274648551468) (lf 2214846481) (lf 2214846481)) (node (lf 1613893) (lf 1144027563506122804) (lf 1613893) (lf 1613893)) (node (lf 69825364418591) (lf 140752723427366) (lf 69825364418591) (lf 69825364418591)) (node (lf 2056411) (lf 8117459187627968741398) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1646727) (lf 3178789) (lf 1153042461624074272) (lf 1646727)) (node (lf 11068532857727317475340) (lf 14362001415) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 112713566560397) (lf 9298140910026889052236) (lf 112713566560397) (lf 112713566560397)) (node (lf 893027) (lf 1044959922079203408) (lf 893027) (lf 893027))) (node (node (lf 10805715087) (lf 3408215) (lf 1153030368069730352) (lf 10805715087)) (node (lf 1466419) (lf 117658348077086) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 1022399588180606988) (lf 6107586579) (lf 6107586579)) (node (lf 17248936113) (lf 8117243010447808053262) (lf 17248936113) (lf 17248936113))) (node (node (lf 34636831121435) (lf 3391869) (lf 8191246185913173721150) (lf 34636831121435)) (node (lf 4228341815) (lf 1144009971319865390) (lf 4228341815) (lf 4228341815)) (node (lf 16711885001) (lf 1022424877887946778) (lf 16711885001) (lf 16711885001)) (node (lf 8523800663) (lf 7010456384819777716246) (lf 8523800663) (lf 8523800663))) (node (node (lf 88255274378863047984037892) (lf 1116988374160179246) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 1144039658134208564) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144036915530088606) (lf 140754334122032) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 14093884496544902529118) (lf 7231844337501482516506) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11476885643) (lf 3522863) (lf 140750106165284) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 15436144742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 8412697195586731589710) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958115) (lf 5903633720499123699724) (lf 1958115) (lf 1958115))) (node (node (lf 84023517546408279848181766) (lf 3539291) (lf 8191210153817619808312) (lf 84023517546408279848181766)) (node (lf 93694038668630720082395158) (lf 9297942734051098345516) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2007257) (lf 1022439170599796748) (lf 2007257) (lf 2007257)) (node (lf 1153052362061512880) (lf 7010483402019495477262) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 52231030431767) (lf 774706006386376734) (lf 7969930297422576746566) (lf 52231030431767)) (node (lf 34638307647519) (lf 9298122879135705120814) (lf 34638307647519) (lf 34638307647519)) (node (lf 121510733373595) (lf 1022431475360464928) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872496543863466164312) (lf 8191075027137100775446) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 127005338443943) (lf 139646432870407) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416071) (lf 1144026463994478646) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076771388835266596) (lf 140754334187576) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9408965512754617893054) (lf 140750106083354) (lf 9408965512754617893054) (lf 9408965512754617893054)))))))
set_option maxRecDepth 524288 in
private def p39287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cac34087c10e36193437c860904d60d6a995c0e300cd4ca68dc83a2a64f16d463c5325847a0cc2991c2d326431b2415f531f8f7616a48d948a38662228c2ba531d89ce0ee41f852f78f7e16242c3868325ed4c6e974858b0d2213ac98cc247262f090c012531587720ecc283531381da0712988c12123930d548e4530f85ce4a1a94cc7bd0da64a62451c8a3115e23fa986c7bd0ede1b2c3fc530b8f720ddc95652e78ece4b9a92cc7bf0b3a49628e9c7bb0e9e474a984c0eb03894b2e96587f891c3254c47051a989c646a2468c90f11a14c1e118930581de019a981c8af11454c0644a8921927a248243ec67310fa227a92ec7b906ee497297fc2c705314bf63dc82e506ea0cb297dc3ef0c4525ae4b588990fc31ed43f0870f06594be6903895ca5ef1c9c3ff52f58f720d7c92e52178f720d8c08a92f3065e19c490b52f386c646f2978c7c107121b4c3488583088210fc9758352a4cb179c93252ef8eba1adc3ef52ed81c202fa975c2e700494ba634387310b154b9e07b8308a5cb0f7c30952e38e420b9c970c50725bf0f2c01252dd84620c9296dc4cb09610e9e16383a6a5b3107403352d7886a138c2cd858aa5ab1f048d7835123620b9c94552d386ae1f042d486a3236521264ac8848a5a3492402c51af8f821a3c1278251235d4b3e26d8520a59b1a9437b52cb8e520d2a49ac9350ce54b2636287f6a58f1a9c21d92a4a58b1b2415d52c38ee21fda960c7b30ebe1f8a944c7c10e6a0b9c944858c92bf1f042c3873506a5203e407895ea4f71edc215869b24f5205e40b895d0f8d4afe1258690a57b10c495dc0bb09654ade35992b6a57309141aa92b7813209f247ac96d11e91f963da87e4a56b1af43f251f78f8247da959c6c50ff94ac61d392af92be258445452ad8ec21f8a90cc7b312d625bc40b880f12ba23dc90c52ab89ca0092954c7c107161ffa2a1c23305b914f62a187270a794a9e35f87b50ec20e043f052a58d8e1a42951c43d08720092950c87f253f1ed43ae86b70fc1185e2f38616a53b17bc36683ef0ee618aa93ec43124f94a6e40087f8a5330e243fc52978452088c30452958bde17cc1025293a38e1f7a498c817126219ca499c673052e24cc4b08878a38319cc4ae896d126123f62f687212382487c11486089027204c47e52918d3616442da87b5251e1f144ae881711ea25ac8f6528f8b6a10bc35e87b50e061c1c3ef92030ad94a364b088f6a5171104944c43f00494a1e21b84330049480e90188f6877702041dd8024a4d349a44b852858be217cc01252838ebe16ec3ef52818256009293fc4e10a8149f63599230a4f725bc40788f712d6205c4ae85910f8a1c1c2b652798f6a1f8293bc5ed0e9a1aa430452558f82495293ac1d3041549ce05d824b070e0afa938c24b057d49be04e84b0a4db17b43569230a4d7026413d487fa4a225aa40ac81510fd20463da8810a4d3254c48f5267847e0a5a8e2d1c50ce549961ef8616902308ec1b78810a4c71f9c9268296a4c319cc47d887d927a24d2408c7e712e6204443e82c7052d497e04c827ea4bb0b94196525b847e0b9419a47df8f6a1f7a92cc74f0fa5495e45f8924a4ab04841a9525391ea49464b6895ca49f24f443e524d90fa24f44b9524b84061b3c10352499276207a923c3b307e5491603b845f0135490e11181cb03d549064ad8856823b139c2c3411b823a002c08d45258a4a14a439b52258c3a105c912523f8bde187c348523d839607a291dc03d076e10c41f852398bda17c41eb5237844a088c13c523583a2094a919c411082611b2918c7c1048a1a42912c03b244948be01d822700cd48b61c786d3072548ae2c18690a45309043599227886a1a42912c20700460fd2911c03d082e019a910c5ef0f7a1dbc39b486192b6218290fc2230076072c103521d8076089410448bf92b222fa90dc7b3243615c419788f50e12205c4ae87cca4371ecc44c88a1102e204c4ae88fd243315bc2b887070cc61f320c1c3790142060a90bc7150ae548563da876107061f9a909c42100cd484690687cd241f257440b8899127e0cb43378716a41b197c3328717065a482e4a189531139482636a84b6a40f25b444c52058f6a0b943b0833523b61f82901c80f12dd46b68d6858ca40302ec15f51cf8bca1d1434c91cea3ff0c341d251d18f7647428fec7bb06b247428fdc1b3054e06c28fcc5ed0c0d47de1a6834f0e4219f43ed51f59082252c41a51f383b641ea8f8c2c504b947be3df84350b1547b63da86bd085e1f7c386856ca3d725dc1d388ad902a22b28f4c41b0f49479e08a8334a3cb1f2c332832ca3c71efc27385c7087616128f0c7bf09ce171c21d858ca3bf17b41ea860ca3bb1d0c34e87c6a3af1ed48ee489b8f6a475c40b895d239a226c407896f23bb1f8c3f287030cba1f1a8e6c32f0e1247328edc96f23b3258444d51d78f6a22644b5832f0e1e1f8a8eac2e30659474e2d487d2a3a316a43ed51cf83b617fa8e6c3310cca1f1a8e5c7b511ea23dc40b880f12ba25bc3e2865d0fbd4726122834ea38f19cc4b791c592c224ca8e1c73b0d361f1a8e0c2e7040d46fe39f83170f0546f63db8115066146ee16386bf06de0e8c3f091b9914e46de4b6896aa36b1a743e551b38e9e1f6a8d8c58b0e6a0d428d7c58b235b13ac01251ab876e0fe28d4c59d0b09) (ReplayFast.packedGroup 6 0x3f7e3a584e30e6d3dde02e801b03d53c067808f7702de3f7a9c5cfe51efa05bc78353898d8e132c37e53878d8e195c26786f6902f1ecc40b496b8f6625aa9c2c7410d2a1f1e3d987c6a6e717bc9b953838ed239a29c0c76925314dfe1b892a0a6fb222c43ac93d10e94dee4498962a6f31b1c37c51b9a3720e929bbc1f321394dd611f92f48f931ecc3e451d5847e47529b9c6430ed639829b8c64326df1b0c37c52518e961e9a2b7c4db0b6215ba4b5c7c724a225aa9b6d36d225d233e49e88cea6db17e489148998b621f7a40bc81711314dae4b488ad07454a863d992a10f8d4da60f882baa6c7076c9b1536785c60bba9b2c2e90e6d4d8e34c85e50e8a0b8418685fd05de245e48b893d11154d8611e92f49bff0b1c6ff535b85c20c3418053598d0a1bf299fd24f113d482e9058716a67b083c6de5337a6b60162739c2a1054e0d4a737c05926b60232734c6c50ff1398636186249caf175c9644e3ba40e229a6ffc23b052d36362f68d8c923f247c4a988cc9b1b1d2432686069a0b156c29d4c95927a245a516c6b70c2520764a5881d00b1217646d81c1114a2172476c4c70e374cdc02c468b992a4cf451686590d021c6c37e868b1cee363447687a31a0a019a6a8c91512a6258a682cdff021a398406c80e701c20b5c6828d2f00d600bc6a880a5106320c44ac8dc190aa07026a8c7bd0f8205640b483951c7523b67308e771b1a03643bb8e690816043c26388d7129623b42ab4c95a67a28b432c86810e361bf43458e770c861ddc23c8e611b1a036464a8e69021e37041fb8d509b833984734840b08f214242aa88ed1296235c2648dc11aa33544724c0e100cd37069238e4908a2113c68281511cdd32567308c9500ce03846978d51090a149c7394c959cc211e43df87bd07ee395c23f933e98730a8c102483d91d21c8e4ac883c8d171a043458037007a12c461c87a3192a3544391494192c2250438b4d519cc2395c2408d2e8e471cb401c803d0e4615045268e690a2a395a64ac0391aa130e601c8a0f1aa230e417d8dfe987300ec6e0471b945a196499e86f326b21c6c61c80669903070464a8840987339a46ef872d0e461a343408039006e00ec01e8d511a5e370415e8e570a820a2c28a89d48e374cf461c8a2d19024d64379862d018e03a407680e30e351f162c88c688f63101c2ab471b8e821a542f287b11bbe39a46c68d051a5e043c013806b005e1c6c3e28965127a245c2fe85fb042e095c203935f80b2021c9add34510351c6e3a086950bca1ec4396871b0b1e141c1df85fb122a254c4b187c6a6b31bcc3d1935901da37fc9ad8ddea6b31e8c379865926b14d762c88a3ea6b34d64033535b874236329acc681006e1a3401d82bd007237fc6ef8d511a5e370417d93578516272a9a1d343191a16bc65053438b6216d463a53419962324663e85bb192532065168659267a1a049a186fd19222a1c64080670e461c6c3d487bf0f7a13449a04c8199024906268806699031c8c38d87a90ab63202413d241104d4d561fa84b6992332443de87c117de315461ac35f18694d2e17182e5174136c64b8889392a6224a648ca2d2686190c32c933d1b621a049a186fd09a2038c02d8a2d0f46190c32c933d1c761ef439687230d1a1a043e0934b07260af4103802307e64d5429d8c90a6ab1efc3de872d0e4606ac2a085da9b631ef4346868100ce48bc01b8aa1057a36c29a9c7451287254c4a18716910f25844435351929623b29a7c855269b2564418532791da32564a58858992339cc640c7bf0f7a320465b8c910b5e329a640cc81264e3252640c5b10b7632029a5c7bd0f820e4471d4bef86ca0dac5f74db18f7a1f041c88a9913c228641b78db0a6930b5c03353438f7a4d0c665534791aa4d164ad8826a6871efc6578a2d0de6190c32c933d0d161a046618a8700ce03849a185ad0b6a12cc6455343950e019c16b8b8905b62d2c3ae86b7102207cc6114e7781d6019a516cc39267a1cac39186810e361be437b87a7046203bc5168067245e00f43128e77153128b6077871b0e461e9c11882c500ce48bc340872b0e46189401e87410d2a1c6c3d3830b0f7a1ec43e08e77145a2a6c1b283a3255e1f1a73bce771b82184472b4db183e636c299ec7230d021c6c32b86f7083e1e92996c0ed00cd30e661c8e2c98d7025413e4c39a67a1c6c3918c390f4e195c32c932d197a3634635868b0d021bf473080eb00ce488c01b8e57096234bc2408a52a67b1c6c3918c390f4e4cb43408dff267a1bf4391871b0f4e196432b87c114f6019c16d835aa67b1bcc1d08dde98d731ac99e53418ab64cfe2ed8e7294e729cc033533d94f6019a999d1d9112131ae3df87bd09a213546428cbf18c24a446544c39a6661e8c32b8235265a30e40a98c6aa493016492488ee98d71a0437e872d0d1a1f0438d850706b6053c13d81eb0046006c1eb84d500cd30e60a7932d26661bcc3d18e691cc20b14321830b0d161ddc68280d518d630e499e8472a66f4cdc40e533d888a4cec0a68d8ca677102c087855709924ce647693379296235a99ac2db00cd30e661c84530a0239ba40fc059103e24ec477855698731ef43e08c3898d7341473087bd0d161f042388e4908a230e66358c3918da0d94994929ea6671a0437c933184620c72997c0370585218e4a58862a65b)) (q (ReplayFast.packedGroup 6 0x4a3446888e50aea123c0b78522a7cf147c47088f8a7cb092c1a553c3a78615c2965c0790189416e35592caa037406c308905aa7374e6c87453e388764f8627193df8b3e161230ac221042618529eec4e30b360f5428353db901620ca07ec0fd0e4620329ecc07925d94f5e03c80bea7ab1da43fb53d3886a166c2c253d18b364f3e2718584a79b1b4c96153cb8da61ff29e4c69b0f994b9635592e4a73b1abc3a7939ca78f1cec9e2c69b0b224d549e1d2530f994f0607180c2a77f1b4496153b98d5e4e762d587d2a6ab136c2c8933b885615b2992cf0d02ca3b9298dc22b03dd4bc6217856ca5cb1d44965c3d523f14ab611f8334a5371da4931c6d10fed497e46688e10a3d496e07080c2a42308ec49744af8d0612ba85dd0bb0c224622906c3b307e94816317877e9cdf009c73751ed8f7e4c6a8f3c24b25e1228e3dc88a2a3cb1ed493151d58f6648428e6c7b323c946ee01b93b8a36b00649aa51ad8f7e46b2330c661241946c63d991cc9fbf1ed48dd46078bda181a739c0d92675395e3b192e498731ef496548118d7e2042516c7c1236125b62da91ec92c31ee48f3495b86ee481230ac5e70c2925663da939c92a71efc7ef49518f8239ca4a5c7b923a925262f38a2c928f1ef472b4945807630e249fc2311ced15be3da856e927b1ee4992493b8f6646d247ec03b11f924e6359925e926b1ef494d492b86e6496a494c7b525590cc63dc83308bf717942fd46138bce184a0efc02903bd078601481e083bb00a40ee43c580560f121e1c02b07850f1e01583c68117009c0454087804e021a044c02701110236013808c81fb00c407e40fb806203ea07fc03101fd03e601880f8814700bc05140a7805e029a052c02f014902ae01780aa815300bc05441f7806607da0fcc03303f107d601981f483f700cc0fd43e3806a0f8a1f2c03507c90f8601a83e087cf00d41f347e38f6a1f8a439c96110e5244e4b08912904725b4411491b92da246a46ec96d11b9223e4b6888e917324ec45c486d927621b2415c93b1055243e49d892a906f24ec41b48d992762362462c93b1189005e4a580169187252c49448b7929622da435c94b10d521064a58840915f252c4614897915e225a446c8af111921de457887691cb243c4724853921e214a497c93d12690ec64a983b0922b254c4a8488992a62222482c953122922964528904917b229445e492d914a24ba479c8a511e5236e45288da91932294464490d921a24b2441c90d110521be486886e90cb2434432480b92b6202a480c95b120122d64ad88b49097256c425480992b22022483c959120d219e4ac88668e2f252438b4937928e1c5a458c9450e2d208e49f87168ce724e43394821926e19ca1d8c8b10761016641180589037208402c481990360162406c81900b1005e40680169017202c00b53bd83b217fa9ddc5b906fa045419787150f6a0cc4338870f0cd61f9c47bc96f12c223dc2ba52b58f6a4ad2196c7b906590cd63dc8334865f1ee419743338f720cca3e6c7b30f991f2e3d987caa3871ecc8e147e78f6a1f9a2b8c7b70ae115d63db85748adb1edc2b645738f6e15ca2fec5e50bf917fe2f285fea75b00f49d64491807a12429d4c03727514e4e2f89392a7071ef49c14e698f7a39a2976c03725d939862f78e60a71f132c9c753898d4a4e2295cc6b325711a2e3dd868aa63b00f498e51c98f824722988c7c126214c8e1209322a5671ef495952c98f7a4b22961c7bd258549d601d9274a49700ec92551b38f7646ca94bc5ed252d491e01e9246a4e71b5493952838d7a4a0a08ec7bf023948f6111923ca44b08a491242038076080a102c03b0409081e01d8206841700ec10543f5807a0fd21fcc03d07f10fce01e83f287e300f41f843f7807a0fda8d5c03d23551fee3de87fa8ff31ef43fc47fd8f7a1ff23fbc7bd0fed1ffe3de87fe841300ec10445898f7e16222c3c7bf0b0d0d4e3e083528b1b1efc2c645858f7e16122c5c7bf0b1546a63df91a88faf1eec3eb41d78be6075a1dec5f10779030601b80c0818b00dc062462b8bde18aa081c0390205041601c8104818700dc06140bd806e02f205fc037017d040601c81008c1317b4304460b8bda182a314c5ef0c51189e2f786268c4b17bc31246238bde188a1a5c7c106950d363e0834c869f1f041a743518f820d428eec7b323b918362f6860c8fb71eec3ed47d98f761f623eac7bb0fa91f4e3dd87d2a75f00dc9d74c478f66311a65bc7b3196d4b5e3df92d69b1b1a846c652e98f7e4ba294ac03b252920264048016a77302f403d93b780fa1a429dad0eb21ca1df486443b987ea17c41dc8736a7671a24128824f0e6e4ec62748024a6c71a243438083250941c682190f907424352832c30d26c6076c838861120c9185635b8614a75f038c24a93a8892312449d6c3b707e54eae38e87250f494ea603e80bea74f00dc01d82bc988f1edc3dc8c46a7231d242f686090f4e08b49c853a58e9219343d253a38d32076c12d53a1995e16e45764cb78f6e1ed465b52fb8eda1b1c2f7864325f54e7e01e853ca73b1aec3ae87e6a73744841d09062a3d3322c2dd8c9e8c0f1d248f48606a7331db43a593978ab61ea29aac021087a4d523d7c55b0a791eb63d687190f5d4e5621e80b701054e4e20a841b07794e4618e87a6a71f1b1c9c6c4310965) (q (ReplayFast.packedGroup 6 0x1dcc29d48998ebe2262accc80f0f8d565e981897724f1477e3a891deab2b04b4a8855738d320c5c0ed9572ab270dac93c559184560b7248dc77f1236184aac7d2790cd60cb29b3c31726cd563631e86c30ded562e36292c2916324bc45854d5a9aa49e2ac4c31705c625044a78780a8c354241709460ab0f08bc0f7558585c2208aac1c41d07ad560608a94b8aaff0c4c1af93611c7738ec1d1557d847a0cb2abdc3d51b1955e61af9100aaef072c101542f8e6a555ca178350aaeb10d421f83d6aad70b14ab555738bfa1e04489c913129d55c68db92788ca71aac236847523f203a432a865300cd55be39387aaaadb46dc3ef556b83b209e2ab4c12925ad469630891a4aacf04a4ab2c4e72885558e32c80668f2f1e5c3c58736aac305bca91555f852a07d2aaec01300161204052955b87c220ee464883a88ef092410086cf057511be23b867b08dd556606c885d0981555e173824f06a1555630881f68c031ab43044321844e0c82231c60108c60f5aaa9c0df25b11b6637286d90d215546350865a896b232442344af895e12d2aa7c03500623f024f1c6cb0ffd273640d888305a127264f189cd06ee27228d0c3c3117a20ba85dd0bb2341004607c801103e95536271859f2a97048c2c35549882e0fda9c6c6d12719551e369838d0ff955169039543914e0e92aa0c403103954fe3a187c6aa7b19ec3478278aa771174234869089f70864014803102124b42276c4ed09f61cdaa82c0dd2a0954e60e781ea8c07180c0f555378a5a040aa9ac7a3064154ce432882caa6318140f5552f82b20402a96c63d07e554ae0058088aa530bec0e481f8aa4701aca915527a68a20caa91c0a52a4620caa92c0f3023203ec420884caa474d14044552180da021ca8fc1192a3b2124412551b80e2037405f47e1a36e481c3f055198f72545c497889f12e61f82a8bc70b0e26545693c9513a3b60cb2a88c43b0b9e1632a87c24527d60d54173827d04fe543611581eaa98f4a8ca63550b845a07a2a84c2e1061a0bbaa83c163020e53ac0798835108203ea476c40b01b223b2a82c0710135540e1c880bb0725540649d92f926c1255e4728956a9ff16c4a1c54fd81ba019aa7dc5b11951255639e87550f0225544a68c95236e17eca7cc65d24f153de3ad8759182553d63b382e523a953ce6a885faa9e31c3c19654ef81e603e2a76c0cd01964092a75c06f01493be606c80cf1df1131642080f8897f12fc02884c4a9d30acc1cb54e78816397aa72c20f2879538e7268db90c223992a70c2350645537e40d890d0c755376664862f197d536e3cf831ea9b31d5c39d878112aa253c490880f0c2619743e353b1a76214faa6bc75d253e49a44a4520d88224832a6ac91512e15336a66831ea9a707240ee54d184da07a2a66c79f2999533e15380e105b9533626586c70d4a532e99886faa87f0d44a1f834ca993037c06154c78d9a1a42a62c6bf0fcd530e0b78efea983222417854b186d252c2a5fd2af23fd52f610d92d0a9771cec3e454b985c60cbaa5bc24b06a552d696894aea9671d543f154b181ee1d9ca5554af91de154a9d9d3b3069552b634d87caa9570c34a54c2e10605529e1b6823b05315226125948927c9529612283550695528e4ba89670fca1f8c32e87030f99528607b8302a5e708fc97951e58d7e4792a4fc6cd0ee60fbc311549d83b61d142fe549b870624a2a4cc2e11285525e3388334a92b1c3c3f35493848209f2a48c241057d523e0ed82eea91b1b4c1c487fea91710bc360848ea913050c1a9548786261e0aa42d2a30d21205640a8672a9071f3443f87e2a82b1d24a0a54818cda15b2a3fc74328f551f60388024a8f71a743e6547987b2123aa3bc6bd242951d60f98296a6034c041805473a4321f8a908c6c1242151c63a187c8a8df08f497e429981421b0414c4fb582b6057c7da546d8cbe1f32a35c82312b951a617d8782a8cf1a3c13e52cf81ee1d9c9675465885e0284360848ca8c70b941975461911a1c5aa2fc4310bb951761138208a8b7018c0e254598ce215d2a2bc2c70745515628a918aa8a717041b892b4a7d70d549f54fcb90fe4b027a4cfcb02c63d22a28c6ad0c19513e09492d4a89b04a4a21544b8daa1a42a24c9151139511e19d8392a88b09141a55443886a16842c5544186c65032a1fc24b072d50f638d84c2a877204c4ba87e2a8731d5439d91caa86f1a543a087cca86b16ac3ed51f786ae47daa19c07b018950c6127942f84a24aaaa0ac76b28294f4621a93d0a85b1d0c8e5542b8ede1b2c3fb54298d66026423954278d3a1f1a8e5d1cb0ada198c33487cd10fe1f7aa12c2390669508e1b887e2a84319743ef541fa36e15b433487dea82b18fc31186290cea1b3c94b9415040550762a3877ea837138c283541990fe1f1aa0bc1cf03cd50560e58608a82707c41ec862aa8230b8ca0653dd87660fc282dd3dd20b6503e2118560a81b1f1ca05d2f9065d50260508f2ca80f1b2c3b784150846188aa02c4e10a0d414e82b905309023c32a01c4e10e6d50061148202a7ff4a342b653fd878622f402c53fb8d521d343e953f986ae0e4a48dc91b12994fde2d3846c8c0f194c30353f584960b0a9f9c07901794fc60808540a7df203c4a753b98e8e4ee29f6c73d0c5e1e029f5c24506a14fa63a587a4924710bc26d891d1246) (ReplayFast.packedGroup 6 0x222b77c41500cd59de0379676aac3114cab056ed82ea59da9cec1a927395bae3be8556add3104c24d83f0adcf232402c56e5a5a25b8e42d81c0adc3127407180bea343056c0e0428188a24684b67427784ee19f414056df8bea0f1ab6ec5150a9d5b6e302865a917322e42a756d987ca23041e356d78c3a081ab6ac1e72bb207aab69c19703895b4623284d6ad9f03542288088ad9b064c08256cb830e0402b64c06d01115b1e2279666ad8b1dc42e99664ad870ffc1f056c18aca2b8ab5fc10702b6320407d56bd846a019ab5dc59f2d73138c2c556b781be0712b5ac22706395ace0c38104ad6301ac06480a4ad5f05640e256ad8c9a5aae35086f8a707200c9c156a9882a0fc2b53c44f07855a9628d83e0ad47546c1c3961aad4308bc911569ba68a22d4b4d569f89c6161a4cfc99f00cd5a7636887fcad3711641e1800f0111550601a9540ad33073c17456978032019ab4ac3ff08fe1302b49c013001611648d08088ad231164044568f80c20c72b46c41f01da135ab45c3b507ad5a264a0891d0c2d5a1e01a83af27f95a1611a865aad073184654859119795a060b39604acff1b34312407580ea01dc348567d8c0a0f5ab3dc48502d60292b3cc2950145575611195d4acef1204052567582de0a2c051567382de53aab38c3af0c220f8ab37c1a127e559b63a787d6acd713842a25669892a127c348482baa4a0464026884f10560222b33c3fd075e0f841e188c1916a2302b32c6d10ffd598e1b0894aacc31cec3e3565f8ba652329dfc5d3277d128e3b0836b061a4ca493c42ab894612a434842a185420aac348419f833e0412b2ec51501f554ce074845d00ee026a130c08b2a66534a12cc2590cca0982b2dc4170c3a4eb2993c1c1264e153ab2cc52b0209595e01984030c22206c43781f8a97b00a40858031081e52f2b2ac10701e6056c64080f8aca712949d4565187ee0fe403180210181593e25383f0a8b7516c2b041e1841e07240f04005918a4b4400283e0ac9b135c3528474ac9701ec15080c0ac93104425393dca42703bc9095647854a081400f80c0ac8b00ac20392d0ac8701bc0515641873a380ab1fc5151a9958f61cf8dc6ac77371c1d08de2ac7301e494255078196541ab17c6892c5d58de1b2963586d62fb2b19c039250a047c08056318196348ab17c27f2c4e09f28fec6b10e3a47f2b12ca8d253e2a52b10d6211c8a101472f533dac4a4cf46d1562d81ba58ae03880bcac5303440368086ac4f17b42f9950cac4b086c10a8d8eac4700ac0148d98ac4310342048e3eac3f11e4af2561d81a2036467c561b80e20302b0cd6191bae08446de5619843e08546d255f7882a57dab06c0d100da5832b0bc061064958560328324ac2712f44de483d81f620f42a7561181924b42b07c0d100da056cb06c087104f209c0e0560b86262e72b04c5ed0be64922b03d2071109581608380faac0700d40188d42ac031c9439885ef0be2150429f849707e557fe73a8e670efa37eaafec0b1096557ee2f685f3045e07aa9cec49d2a3548e69ce9238abf3243440d55f78bde17c429383f4abeb1184af9c41907ad57c616c82350df157be17d8d30abdb107c2b055eb9b0637c41d08dd2abcf019c11895e6abd3490c15d55e7845a09eaaf2c0e909ad578632b86f6abbf219c40655dd8b762b42aedc5c118e9492611681ea9cc71d142fc82ee99231f749a18c909bb7362c6fd83a11bb5393e7278e630a2a35227aac2d30df13d2e11a831c9e7f23fc981832e9e2720049644d2f86b22a3e3a687da942b049c01249f98b623102020c03100823b924ded2490a9d188633a867d057d0c8646288ee808300d40198f431e32285430e86212bbe0104a9b87a4808300d47a195dd137a17d40198f1906423cb401a8f43142a18747aa860f008601043be8637121e23bcaed8102937b00cc78c83211e5a34b469780351e86285431095df0c3a3d549218f132bc23d2c79f877d13f22a3c0ed8f37137a13d41aa87372bc7074c17455e1806a54dc7a155df806a3d0c0198f19142a18747aa874b0ea20c849218f2d1e26577c27f8f4aabb31ab48fc4f3f9eaa3cfc789860b2bb128560198f19006a3d0c6978d2d142a081c0e995e10a66040aaf0c0351e8600cc78c8a152a6e3d2c90f8f130e961d441908f2d2bbe3d5420b865aabbf1d443a595d90a0a3cfa50ac0351e862854aeed5371e9528560198f19044e3cb41148f550a8e1df43d689f9061a2852aedc0351e8600fc02185090a5a154c7a555d98efa17e454748b9917223ba299c5330a721cdaaebc227040d57560e581e6aba70a5484a4629844a08cc31455d185ce093c1a555cf8c56500431155cd8c1a08bc8fc55cb8d6609faae4ceb520fa095c86855c781ce03bc23855c58f121e5439b55c38252168496a55c181be4fcaadfc6ed0dc21a42adec039006e06e2addc12d251204b4adc8352a5131cd494455b98d1e093c12891acab6f136c2ba55b58ec249e2ab6d56d129956ce11681eeab631b0c32186f6ab5f20dc42755ada8321f7a380c1db28c11bfe38086750dfd395e2f38e56ab574ba434855a982f63bf22c0c7350aee16048d78352ab4f494c2b955a58f9a494c97855a38da2176495455a187de567e0808544a05f17243ff5025a04a41141cd902eab3b4fbc3c152898b1a1104944559b87de)))) (q (q (ReplayFast.packedGroup 6 0x3a9e88784511d4d5fbe33d86faa44f1a9491357ed82ba3ca2a4cc75b29315fae3b98e60afd302842db8f2a9faf039c04d4f6fa04e3f5c0b98f6eafcf1a7c49757e584620b72782cf7b02fa3c12bf1cefd1ee605f481f57e1876a110a82ecf071efa05f482e57dfafbe3ebc0b58ed4afbf059c0b18f34aeff5dfc8198f7102fa3beabbfd77f1f4205ac76957c79fb240cc0b98f709863056c7cc4be5af8e2f941868c30af8f0c4cbe357dd87125f6e125834eafb356e49448350afaf0d4c342868f0ffe1c9c2c654b7871252dabeac5e70eca07cc2a857d38eda14fa447c88f12995f4633a868308d95f3e3b58624af9718b40ec860898675f2c5f3830d18655f36341858ca22b44547cf851b22115f2e18b831317455f2601c8037036d257e4af868f0b110cfe39a833f0b154bb615d92ed05854a5e94b8206af8f0c5c5d04937ab724a241a948e58ece179c1ef9689126e0bf44728522ab9b1834ae681e6af8b248430b57c385a649cabe0c3710b7e4b0295dc6d525755efe125838706a55ef61b885b90fc55eee1b885b90fc95ee644c84db0b624ffe9ff896eaf6f1a9c37e57b5a49e2252058c0b1095d205636082c704762052bd9c1d90bf95ec63b091b7240e49e433592f48e1f4e144ae9207236e1d0434a940d06621c3c33592788bfb1a543a085fcaf5f5eac50a85892f5b110401257ab89d610fc2c257a9886a02643598474a6cf1d6c9b352fd8f8e4be497e4815885e205414c57a78d4e091413c57a58d4624d438c87d4af47076cbc497a1ac0e4c5abcfc2c704764e8abcec30d06be43b2bcdc23f270a4be497a57998f8e257490383650ec24bd4335978caf2f1b2412082d30d4e0aec9218278aef325743359778af2b09143539236af2709043538690af2316e408a87e50fc619ac334870d1145572e20b83f0aa1b1accae5950d04f94f0e215859127855e3e43b8968af1b506493c578baa7e4be44a5578985c655f2bc3c30f0eb61e02b44c5e72d11558e32b95628ca71d2432954c78bde531a9d9c7c127654b8e39a92e2a38f1ed48e35721880e5c82993c10f264d5a1e1fe968684c3083c1305657842a595a002c035000955ce3a29572aa5b104ca9648ed821e23b2491c5b712450ee601e83b8ab2f1d84acb5747881e5d1ab9ec0c92e795afe07996beaddb033cb765561819e5582b4dc0d12d3559d60379674a343041c8d0578593f23112aaec0cf2ab9545e3339516a0b71d4482d578185ca5e02bb2c4012ec95bae20796eaa65b00e49965677819e59dab3dc0cf2cf559c62049670acbb042cb2e560f820e583ab23c0e12c8d57c635395f0aa470324a915553846a554aaaac2152aa94fb63ab93ec876317a41d856db845e5b6abb1c49d2ec55d4e20b9752aa6308bca9844638842118a24cc4170931180e1178602ad470374b515783846a54d2b3ec41d2cf95b5e11496d6acbf1dc4b2f54d3841e534a697c6a91a5d58be33b962e9caf1ae472b558d8d425632a68c22b29a153b606794ec9df3036c77c46158eba1852a3bc5c128ed25263ae8948928f1dc44a34945844a251249ac6c5126924ae3dc892aaaef088cabb564b81c2592a020c02f0081586e06e961a93c71dbc4f153dd88224f72248c41309211a2e33c868aa48f1044923559786ee565c92e5781847a0ddc19651c78bce471c94f577f82c6059c79555b5a83256d29b3c3130f014c5e39f9366879b02642f6843523da11d43488127079a4c5aa49c2d3292551962db94648fb30d643ec577da60625a43e4571d8ed25c72bbdc1c300cd5de6903832caeef10d42d08588aeeb16d42b857738cba1994a8a57718462019abb7c3d70042026abb6c52f020515464a08891060115362a680550aa15dae45a8926aed3104c24b83f6adb71074b6d576789ea141439b43218642153abb2c50f08fe0f82bb1c1a927815d86018810b10395d7e10a85f92ebb07240ef575b8e921822bacc0e10182592c9db57578baa14f2baac24d056a4edaba9c61d07e55d46071849d2e9f068c9eb574d8d8e1becba5c67b09655d2636a84b0ae8f0884ba2c11110395d0e35386faadd70444b754009805622dc40e800907855d0607093f2ae7f1a1434784b6ae7b1164a91573b82ba590ab9cc6750d0a09e2b9bc0e30181484e119921280ff020403f86908c331d44b7f44998c3212641f9573588f20fcab99c02303d15cc607784d6ae5f1274b96c0e309ad5cae36384312e531a94348572785c6598cb92d60705e10c26172830926660cb2b91c405089e5c8645c83c2ae3f1dc4734571d90064b22b8dc6d3071a1fe29f7c317270a4fbc9f65719824a4a12b8bc6a508624e3c64bc2a1190703848dd4c7b8e3e1c9c3d44ae58be217bc39887250a762b8620983f295b731ec5708adb0b5e2b9263dcc8318f616dc64b4c838b7a16cc6415715a69a1c8c0529713801603e2160c0630ac10ae6160868505712a3e3548a8eae2316242c584e70bc55c3e0f181d6ae1b4a143a583b325d61cdab85c0df27ad5c2627385c90b09256e11f895aae0f1b0c31157058b1606342c256a5880a0ebc23f96a4ae0714dc0825701a68a5b22b7fc6a10c115bf603081c4adf7114cb7cc06b2df1477e35591deadf30324044426784ce1a42b61c47f2d855bde2b285c2adeb07240fa56f38056101496856f1875e0ff41e14827904e) (q (ReplayFast.packedGroup 6 0xddc1729517111265b618782f0b2d71af42da87e6b2d31af42dd87e6af330b941bb9798b2cf090415e59658cf61a0c37c59638d86189acb0d3dd0c4d256e35f895ab2bf047c05a81b49a37028468d595d812210dc239595b8d1a0afacacc0a10b823ceacabc0a1291552a618794a8b2ab091416e5953aee65e32ca8c43b0b09225e44b8302b29f1b0c3b9863d0c4565361708bc8b2971a9c37c594988425792c8ec32d25f21f32c57c6c3323953e6a7c865f0cce62bc3e659478d060af2ca2c1f10601650ebc58bdcafef1b2c3b797f6b2832224177593f963647745d254358b426252357c6af286964f62f2946b286d64ee01c8037035d64e6a608962b26f076c83757c583e622744498300a903258c4ae894311ea5202472c6b911c9238ebe288e2b26b048cc78591d8d426472c99c42109ad64c609195a0b23708fcc8d592f88765e4abf3c4292fcd56863b995a0b25b08a410449618ce219b49058960a9f31ecc4a0894312de258ca7c592b8ba256eabfdc37505ca0454bfd5929922e0bcab03d60705e5649e17187552a2b0dec35f823f2a29649604e82c2b24740bc3419708b24344b481b991f82d63cbac8ec63d0df1646e3608429126161e636487bf0d4a61e2c12c42f304964668f1813723c1645e342827cb22b1a848fc59138d4e09eaa7cd4f90f995eb6bd597ad0b09563e8db92072b1d644609384410b19643e35e85c10fbd6436353827cb21718bca4e46178d6e185ac84c5b115bd641e36283ccaf531684bd4590585c651aca9f5647844a591ac81c3792f15640606f80beb1ff04a49f5522d8ee25c6c91658ef824663bac7ed79b181963ee1b2889ab1f345348ac877d21f163de3a68608b1eb04b4c77588d8ee21cda916d88d245a4b0ac78c43b31e163ce35188010fa563c62e78588b1df172c08e58ed8d7a626ac75c3170eaa3f7ac74c69f2a31639e2c281430b19639636287fea8eb08ec1639474b1c7139c2e4858cb1c304a42d183510d1e162ac6fc6bf3135637609491e0aa331af42149518b1b70d7c61258d98da640bac6bd2af28ad40be3b8902eb1ab03d429f58d38bca3182c68c3ef0ee61b34ae758cf86d60dbc5b158cd86de62c2c65c6bf2f1963261a998c78e521ffaa53c2c7294d24ce2f386bb03e624cac62c6a30fb5630e1ac8b06b18318f4a4f58bf81760ae2c5ec5bf192562ee34d978ab173178487b58b783e6185ac5ac6c709961bea38bc7b50e2d5e66bb99798b10b1ee48ec98848adf16c4a1d856eb16702ec9c758b18d7e49e2a6ed4dd198957762df8ae2abb7576c2df95dcabb7576c56f58a58d7e6292c57d57112b948a63df86c9245162b61b88ac4a407480c9785517913a545a38bc66f0e2e250c981951792e2563a337c66f2a2d62ae26a922eb12f625c62898a986de2db2c50d8a1314f629c2e085b918f9629e65885b71919629635e8b78aefb5df44a558a39e6e05ac82158a195de2b8c2da8ad0b13f1b2495f589d8b6a30fac4dc69d2f195e4e3649792b133053c239589786ca0d845c558958132055ac49c22505b961de79b980581965952396c5e7085e6012274c53f0a7a1cb439884e9007a61dac48c7bd0da64afac47c4350b425c22c46c7710b921feac45c7bd0da648a2c44c5cd24c5621e09491aea587172496157d78ba20e2c09697d6b10b60f44a0558186c65602c41c63d0df562061b1832cb0ff1dc42eb92a8b0fb1744c3dc1232eed0cc61b18330b0f310d42d0944325d213acc3bd8130d2161d635284cb2fe94af636285d909964af2c39cf391f6e058c8245871899610c4238586f85a6090495b586d899610c4a14586b8d363182c34c1af0fde06c2c33c38d30cb1764b32586386be5e8ac30d4872b0a2532c2fc38927c956163ad9584b0bb1b2c31158518ee21b4cc28585b8bae1ffac2cc5d913c561462eb9850b0af1dc429d585587164c42b05c3172c15614e3699851871a1ffaa43c75b290d613ebbf83690fde40b479181631f316136120949125da546cc25c1cb04f556ae3df8129049656aa12ec69d284e0b1c11d825d12c922364468968a8af0d9ca2b58498d920e5ac23c121072d611606b821f2dc9483e3d9835f05ca1d9c330920f0f8d610e903983cb0831a1c39b583f881e52d2ab5d56b074560f63378713065960ee21d8588b07318b4c1c45118a22250ac1cc30b0f550cfe1258353069e0b9c19f8683088210fc976803b004960dec0c8088aadf1c7cab7583582b6209ac19c40d103952863b394a0b063092cc17c387069d60b63b58622b0571c8439487aab0534be4a135827885224bac12c6c1125d608e18682f0b04300ec01e862ab03f1a3c13d486d83ea21b4421581d80ca0812c0dc0a11e4560669a384c0b02f072c1024b1d81ea0c1a413c06d01a2209a58acb17163a527c58a57ff8bce5ffac0ac8ab07454d960119364b02709341248024b0231ee417293610ece482ac07c361047e0cc2c06d36128924d9ac05c35f28c560262f386b9125d601e2738736b00b1ae449858038ae619c41984ea581b25952751cea5089e3a8a12ec87504b938ee71d9788b00319b44a157ff8ec6250abfec6cb0ede1892bfdc7b911f223fc4a193030cde0cd2bf4c7ef2fd1248e1ef89231cad3c2e8308f0b02fa3e02bfcd51b02ad5fde0f88624afeb10c423957f38bca1c02bf8c2012fd5) (ReplayFast.packedGroup 6 0x68e67968fa302c640d2966c6c525995f36be687feb017602c1b1875b05ca0c4ccbd815b074968de26d81150ae94ab6359926a90a324f497c938483070454217818310a24a348ec85750e2a4ab248dc75907be1ae448d55b9868e56e21d3d427255e0e9ad1ac6c32b9d68962f29a24a9271a9ca49591b8f72646ad19c1cd04a55cc637b97310df168c686e85f920d568be07082a531255c2e0c4970a929318bc4a45a2d86ca5e3248dc62f123563b61b598ecb457163c8f15a2986d61f8ad13c2190bf9507e47a941eb44b1a649085a2387d612b2aefd27b293507eeaef81faa8471d54a115a2186d624a2d0fc36529e11f9635f836f0fc9687611d91c4b4370dac94f8c4ab433204ca5154f18fca1f8c33594f0b42f1744c295825847e6092d0ac5b3193952560919442a6db4db483b525d8f6a1af4214892f113e25cca4a832c91c7238c291520b8f6a0b94905925c8e1f0d943875413a826148ad09c87f27096226c448cacb42308f497e49238ec6248ad07c5b326a9498e2ec9262af331d84bcc58d7b1ae509ac07d80f25f25982d06c6c9244d682e3738690b4131a94c4f597d86d665f23efc6bd0b6a1f7acf6c42f33d9681e9298574b40b1d2c3d446078e92181ad01c64d0dfd181e36287690c0d57e6afc8638b40310541fa59ff887617342c259fd8eda1eaa8d4c59f2d3e46a409d867b263d5ea61e597a8b3f705242835307900a675a303c6a10c9a5ab430386f7260e1e9a635c6a718d501fe03f812eb3f3170495a59f78ea25f2acfac4811f8d67ce21096bcb3e33d4c0b18fd2b3df0c5c39f8780b3db1af4bdc59eb8d46474e40091d2b3d310ec2e791a8b3cf176494d59e582465a7acf1c4e333bd678609192d6b3bf048ca8859dd8b5e4f12cedc7550fbd67663a88608a7ef1a8421883d509964fdacebc6a323a567560ea82e8b3a7019c20a841f095d564e3b09592b3a313842ad853e853b08940e8829d0405673e3b487feb39b233c2474011908221ac00859cb80d6028a641c0e119061b1c06159c98e8e1f4a8d0c163019646849a79642b38f0d54c1757cb8e7e222448a95092f965e1ace2c39f2201270e35289c2b10f10c4265846c945b28b42d19886b05f092c090982eb3871a94bdf8733261e627ace0c6b3048a0d5449c809907aa078c9438474b28351fc0ed994112c5611ea52984727d566ee2d993c4b363132c36392cca897092ca25597f89b616bc97858438e5a25726a8c5fd1aa250da8f8c08523e1603641e800313790c16c0687c3064e0c141c8877706be65fa4fec31f2201270e40386f8860b603439d828323f20b94193875b06be0c4ccde982933162244454894f06060c041d1936703e208442078305074a041c06b82d1139a220400189c313fa2104cbc9843072614340ac80fab0870d7c39d82e50f721d6c33087c712c62574c219498b05360a49b0580da3f2603439f8bdcb35f10ac497580db01a66eac31d51b04f56036cda86a330c666c4cd7980cb0c7618ccd859bf89b6483acdec73b290e253ccc5d1d9101e4bd433287c6a7770df49dd590b8d32642ac70c35731c11cb63db872cb13f1f04c4f592b871664aa913c7bf244d5bb603796ecaceb0334b3a555d87fe5572c41c6a1310565a63af99688c2f1d7430b58718d4a61c2a4ec69929395e9640097a4aaa700dcaa95249839e4922516c5a306ae04a41a88721331628b2b86c03d2e1966ee8fc8ccab35f18b48fc831305ca32fc5ee99af26c1618e8fc986317b966e6cda8b4cb36f1a9437c59b58b521ac61ac86b1236566ce31e92e4b36347e45a659af913a63dc0ec994092271a64317949d12264fb2be2c2e52f8a4dd243ec23f10fa4dd2cd6c07d2fc166ae169984cb353107c26b47d98d621f62c2ec76f30b9669e26584acb34b197ca9f59a383a2082acd0c2a33125482605d9208b31719ec3ed49ff80de662a182c75b006600c44ff830f0609667e11f832ca86b048ca1a540ba8161f22ccec2d3072163163a798c4b33719ec8d959998b4663baccbc40f137966564499516b3270804951596d85a65d0a8fcd96d23f2664cc62c5a93189664e3a7996cb323090c101598f87660f5aa4bd1d9251a525aaecc7512bb1663618f90f8b2ff201ccbf4f558d4e1b247aa597f8eee65facc5c16f2a49662636384b0b1071b0cc41541d8ea24b941ea862d283a141aa42c6c72909661e2cf969e907b042c41e5497a92e15d2cc2c1cb2a61609e34d9826924f218449359838d0611d2cc0c7b90d7e08fc497596bb2822272bc3c73f2f0d480ecb585b52405604e36a9812b2ff0c7ccbec313220165be2cf98eea3f347e4cb6d96d32de2f6abc8c40f10394eee9dd91db2f2165ee1898302b2f3090436482d3057565de98189771142204c26d85b10fce19a42ba59758ee6491acb9c6c9057965c634782bcb2df1d6c39d9798b2db1cfccb758c38a125492c09c0bb05794c2e2ce969ea3f347e4cb6873f318547e61bb82e50eb6545c449996d0e721cf439f8313060207c41819781260625dc9859207114e0e940b3957f058a08f4acb86bd0d6e1ad4351951517ae2ae45ae89f317722f5405d863d23f20f3cc0982bcb2db0ddc172875b2a2e2224cb6875b06ee0b9438b9517122a224c4f889ef06265ec4a43936706060c04453840f042a143408583a3074a035c4de596f8eb6))) (q (ReplayFast.packedGroup 6 0x470457595cb2586327461082ff189a1d0c171872d195a10ec21a86830d1e19ecbe280f70ece0c34181889123b2221c4a59509170e07641698f5504f6652437e5a118e5a5ae465657c585fe68fc62653cb8d3a68428e0cbd90e5a32b417f8c4d238233242e893cb2a8e50ac6108b8719820c34a0cc7652f8947063968cad02460bfc62687dd06ca572c66385a333321f64c788c9d16923224bc491db32d11cb617f8c4d238233241b29a4b193a1cb466387bb283216d4644874f336a13845a48bd92f124c0c4bb9a4f253e3302d27c5ef0ee60fbc36687372bc618aaa0cc2ff189a470466483650e5a331ccda94191691692e3968cc72ae20bfc62691c119920d942d89419a83225bc8ec978917b147063968cc70d464702d23c5b70ae15ffe11f8299267e46f28e9c74f31e5470639691d3198d1cb6d0a872c902f024423a472d902e3082195c4db0f725ffc195872c951f179434a91c12709205e40b8aeb2b962a3c63287bd05fe3134c148b49337e3274c28877109c22e1cbcd8cbb0bda1d448ef873703c60ba240bc2ff189a0d8c08a95cb151e31945ec82e30e8652e4a06889d0d2a222465d91df03b26952199c817066553d638887050e161c4c8ea4a8f8b221a6c215956b10260bfc62694f515d604542b88573151e1c1c38a835d281953d6a7a9a158e862f62a7ac5910d360bfc62687cd12ba481ca7a871509b632742eb877130a263945c3835d333d53d634d82ff189a16443e6895d240e53d464e9851170e4dd461054f585fe31349b494f5184117fe2ff890512c64e12c95caeb326a3222c64c5ef0bda196ac5cc2ff189a0df4d1d85c12f4b16fc64491e31939572e17f8c4d2b96199432e8cc92b2e3082ae5ccc905fe31341b295cb12ba332417f8c4d2f623082ae5d53f17b1544e11e836512d725acae587092a25572e93c870312d555c6cda8b48aad755c466399b52ad555c645082ff189a55c497a8c20aae32f6433289672a7d55ae4508b4905fe31349b08c20a8330bfc6268365347523fe409897511fe4c0cd0f53778c5618941db95caa6d30bfc626835f184124d61b9937503e64cfc14b45a5845e07a21a0c2e7049e0d4a17fc3412ad62d2454082ff0b4a092c1c397bf069e1ca45ec893506ae331c40391dd3256614cc2899c312ba32b42d68c9d18ca23d49aa49358b4a308417f8bd9061a0c7c1c398c9220116965c389350b4a308249acbd9063e308417f838b2ad62d245c382c731920c3486189350ede330490e9376926b0c3449a8cc71a371d0cc6b45a5aad62d241638cc90d7e128c5ec42ff86820bfc2d28c2115d62f6418f830d1fe640ac0ad843382023e5a17fc4330b4a30845758341319255ac5a48bd9063e0b841868357198e346c5c3824b07121b4c81691dd12c625a444988ad07460b147fa815b26d20bfa68dcbd906ae331c3a1956b1692308440ac30d31ad10ce5ec8cc918422bac1a0956b16920c3418f8815100e10cc7fc8161283120561ab85a518422bac1a098c90f822a04aab943f0e662f6418f830d21da693c7f9902b068628b43518161290a62e22d2cc2115d655ac5a481bb17b24b4c219ccc734a24abc8ee43b58e0655c21a0c341025232b21a0c3b506ae331c5ec87432ad62d2434e81130b4a3324d23812115d62a3c9e18c6506822a0409292850f6e63243e086c52e56322421992cb170e346c40a443395024a143e0972b17b26324ab58b4908664bb401281cb18420c7c8ef830d326e32ea547da4b0ee26852219c43334110ed6d238a81024a4a14ab595d1004a5e941da8a8eaf4b55ac5a49a470b4a3324bd28cc70d3a6324700812115d61edc5c382c7102a432c64497412d8a4c240829a599e5e40dc0b18fa4876b1a84ae8989f27ca0ed439095ccb48f55ac2d28cc907120cec090813116922e1c1638aeb348e69649f997412c2e41c408087ef1f22059c8685a5982025f7c3f79a579f62058c79b5a539e42058c7cb5a4796922e1c1638c2115d6408cba081011dfa5f8c7b980a101ee32242e98c9c8b4b16942dc812115d524ce11d82c7126516962d29419aad62d24663869d31922f643a1941934752a3e65d95d1319255ac5a48bd903da076c83b45a5b192691c442956b16920d5c08985a534a62a3c65d8bd90e8a6956a848c20b4a72a3c65d81db17b11696c6485a5102625d4d1d5a47a36e68ee4948c20b193691cd1d8b8704960d745408c2106d60da46648aeb32561b4cc288cad193a0d5c0908bd9198e63243a185ad278a670c63252658d724992d23da3b170e30841b4982f15d568ee1b38c20a39716c43af91caaeeb10bcbba556bb48e0d546109a5315d61f0cab58cbb0d5a2f64122831f061a0da4d2790ed071268ec3b7863d0d5a3984abb99d8b4772e1c6108cc103e668ec84d5a538f862f641aa985518420c7c1869a4eaad70d54ab55a5186d247faab5d56b17b2308418f830d336a693e40390f8b49b2224a845a4b8b5a16dcb328c88aad709146108bd9061a1d14c2a8aeb06d266d466386a7270a258c4b48889115a55aca84543ba87615c2d24c6bf06de1f9a2d2c58f0ae210ac2d28c64b48f66d466358078f7e601ad22c7150e1a1c1cd21c3652ef35dccca997790f8d69064ae87c6b47f0dd461053cb86ba4f2c5c38373184157f626695fcb47b4be4ccf59a78862669ad1dd2370411) (q (ReplayFast.packedGroup 6 0x2c2c588874105c24746c9c93848fa358242f68cbf0fa20c72493c7a106451f46d4d8e5534be474454d86110bde30bc7a586770cfe08c437c892706161f44d4b8cd50b1e1a543a09a9317c5474633f86771e9608c437d805d00ca249c2f785f107e6126cced4e558bde17ccaeb4a9b9c7a17e46cd4927b5363d2c392871d1536249c3d294dc924f2a6cd4d87310d121ccc2f686770e3a39543bb88052c120c74283820d0462089c09e827906a269947048d97124e1d0c2fc8c2b169e60a462949279c12365c6d684090bf20784493863a9cab201c33b871d23a12a6e7a5867f0cee6a5454d841f0ded2a6ed4d8f4b0cfe19dc2f785f30be26a5437b86f9046203bc1039697004a499454d8dbf0c223952d4dcf4b1cea6a54d4d47d18fa26a5ad4eda912f7d6a6e7a58e250e621c74c955a99943a2a6c0f989e4b52f1cc438e8507352b1e8418f5a9385c263dad48c12b25096956344873334a96a3e0ca81c495672da41b48ab2a5031a2439985f30be22da44f2835f16de4a041a95a8d90ee097ad45c423351555ce3ab95729bb719fc33b86f90dfa376c11a9924b51708ccc6454dd8bda17bca6e5a899b3a33942288d98b50f33d42298e3eb50b203c9c25a8399de38242288e12b5030d6c7125a7f8f8a332ad3ecce31ae2095c6b653ef8eae4fbad3dd24f25fd69e61148204b4ef1a2433b814f04f569d64b191dcb4e71bc46fd5a7188466322d37c225252969962f69a6517d169b60318061319169ae6cb8dc704ae33ba6d0cdd31b42095c67e5a699b86364c12b8ceab4cf086410e8d90b4cb68ec6cb5a47885e691ad31cda70c2237aad30c46507ad697e6c785f91b6569762f68cbeb4b74dac9c25a55ae320d42d27d6631715692e0a2813126c568ee66881db16b11f163e28cb0902f1a1c33b8816b42317cc2f89a10b43b06440e25a1784524a52d08ca1525d1676e09d814f26c565deb1d8d76b29317b42f9826b045607a2c98cda10bf23902c95c1530a0d35e66f38dc9074235e2c92c4213191641e33e86850df14cae20f932aa11f423c87482571d95185e97792690c2d640e34e96609d8b438c84382571d895d2e33a974ab1ef64e43e658e38ab61e92a7fc4db29fd462e8ca8f4d0902462ac5ccf47090e460a8cbd197231e12047a9588baf9625c2c44c77109ce5c225a4c43b169161f602f971d0ac21dc42709708a5b71b1c01e803708624b6a902c757240961ee35e99da8d971b2c3b79820b0c71b1c33d84930ded610620a841f09595f5e321982caf9b1a74d0e57c5844e080abdac23b0d3a0dbc35f87b50b2210ac49d896512ba24bc8db870b31614bfe11d92feaf4b1d841b5935aae1300e401e8544a9f30b84a7c559f8e52567ab77d5bd2b754f6e9ed80a4ac0f138ca8855cb8b3e478a40ac743102955c609697d70e521cd4be6556b854246eaa8cc52b020551060859524a7f70e7c898536985f607e2932c03d2ddd48560f982ff123a47649ba51c7825224da8e0d2e72f6a0a6a697c327071d33260ce8100998f139cc984cc183e2649265dc3652f1124d635d8934995b08f41bd8c9d8d7e25aa644c75f32ed319635b823d0d3e471a626c5912791308626d88e4970f138c2cf99fe96931b4425b43358b62136ccbb9497066a19ae4b7866b0fcd2bae31e98f69503104c1fa48518e121f1a396c0f706110bfe3b19264824f1cb465687bf1502168c66395cb1842168409386930d2a1a7465d99071691049e3968cad184216842d18cc72b9610d4b8482ff189a31948f78113024e2d2482d8cbb26d22142093ca810e5a32b461085a118ca47bc09392850b46331cae5987d15d60bfc5c38c4c98cb1cb42718cac970f622c5ec9903170d30863968cad09c60bfc62685a3198e2f643a182e318ca1a6cae5872d195a308421d85cd0b1a677c089944115d530862d18cc705fe3134632869b17b254fc4ae92072b961cb46568c2126ea2e1c64e8123342e1c643948c88993b168c66382ff189a319434d8bd92a7e25749038c2126ea2e1c4b488ad12c622243a182e32b961cb46568aeb06ea4bf4a37940d04722d240898cc1193a1724c71867b063e6944a84830d05a605740b081d930c63caa660c5a3198e0bfc6268c650d362f64a9f837512c6224c17199489913168c66387d92b961cb4656859f0f7e4ba42c387eb0e6d24ae3df98410b19168e5ec93692ae224ac632872d195a168c3ec82ff189a5e24981897719121cb46569a3b317216b4c3d8aea92571cb465685a326d224ac34f8697169234bc65d492baae21cb465685a30fb20bfc626823d2f124c0c4bb892b19132004664492b8e5a32b417f8c4d2a3262e4c9547d98e5a32b417f8c4d23822bacbe2892b198e168c3ec93fb169232ec5ec82e30e8a5e240ed960692972224179492b8e5a32b42cf9a11170e4704575894b0226308417f8c4d047e5f143968cad2ad6214c495889f2606493c4bb92151992622464480a10d820a6c0f98cc1285616b42e4818501ee327290ac72d195a1afca3b97a5242968fe3ae87e6b42368445ec5889b3fe1c9cc445a119296044c8e08aeb2f8a1cb465682ff189a0b8cae5832f245a22746108c9d112665224a5cbd934224704575894b16925f1417f8c4d2f12227444982e30e5a32b434195cb25863274610994981ee1d9c186830292971cb46569a110d06) (ReplayFast.packedGroup 6 0x58c6af8d571a3d2bce0d48540815b1a1c6bc8e431c82370c6af85650e6216142f685f3015a07b46cc8ca91792076c59d40ad9af21c7439885071c82370c6af8dc919ea1a1c33b84751c8615942c2868904aa58bc0a38d7b02c20344b06952114e22b8c62e810d15e64a14d438de9015a107caf34dc9829e38226e1c13b1c1136be08381c09af3054c7044d57806e58e2540c5ef0be22a0268ec225054a4a5266cc7ab0efa049a66ac06d01a6021a668c2a72cdd333e2f685f304aa095ca858d988f4708d43d1992499671fbc7234c55831e0712629c0d903812fa6019821510312e4e01c8b9334952f4e0988ac69727063c9844b59832a4c225a9ce550bee37a41d08dca95e7357c0798d41158f00e49b14abd823e4a12559c5ef0be60a0c14a820b1b652aa606580d71a211f46b208de28ad708a4c92429782b605746834285984a0a141ae87d10bde17cc563829715662bcc5a982070bee01840e2997706d22aa455e9a770ad52d4e142835d0cfe1a24563829715660b0c5a78c250e662aa4b1c8352969f19fc3448b21806e00ec1614af38cfe1a242f7921f2c4e0aea14bc285184a2bcc563835d25021f4433f86890bde0d7c5d4830d1bc60a5c1698bd305752bce142835d0d121ccc92a4ac7984a0d9c1424aa986d20d7c563488185fa34ea14bcb210bda314c3e885f303da0a5c5d4456b8d121ccc142835d06a630943e88369110215ac4e29a91155122062f6829115e50a161428c248bef17bc2f98225040d0a465a7803b16b10a16142830d17b90a162f68285052217dc4408b5305a6652416287d10746364c4548bdd197e203c9c29a3a850f0a1c6b94b598cfe1a241c3932f169d2d4e1628b5296af1d04c144b53971e2e4c5af830d34b52d3e3999a9c91032f742fb82910fa217b42f98881169e334462a835503da15ac5ac4b4f96a62d3c3e8830d1bed2d4e3928b4f0fa21c742fb8b530f5619fc33b86fb083e1d0c17086890bda17c41869a5d270a258c44495091cc607640ed8de907ae49ac5a64b53900e19fc33b86f8969f18b45ab95fb0e860b8414887d10bda0d541868d9316a647445a74b5383b632fa440c3270bee0a441ad888116a52f8e2d384d691031f441868dfb064e1f441868dc30c5a17dc148835b04aa0c14344867f050a1c94399872b0bda19dc2f785f10e3a201c3d586fb083e156c1dc8be30e8622046f483d70132331413d921f34c52f8e3e885ef19aa698c5e9d21f34ed2206204821f061a0b84cc588a9074a035c1688881118618ec9c2888d1cc52d5e2fb829106b62d4e18687d11bee57ecd3b4b43847a64722fbc5f723fa2d322fbc5ed23fa1f442f981ed0bee364c1428bdd1686379c148856b16a62d5c16293f9070e38ec6294b578fa237dc33f86770df22014a6e4b538bda17cc8fe81ed0fa22d4c0a79a6896a71f44d394b43971e076c58045f78b5219dc38e85f70fa52c2e2f785f3128b08a41034291850a1f446f18e0305221c7433b87d50bef201461942918bee1f446f1829134a917de5a185f71a7e1f442f685ef0be60e4c0ac819d0322069c6ae99771aee345c0378945019636b4051883510c62f7c5f48ba92c4e1d046cb982929a517de5a187d11bc61a242f686770bde17cc17d8dad040e487c11492371b2e38945858bdf17d22ea42fb982896871f441868de2852300e401d9238851b34d46a686111a850a1eaf78d6e850b17bc2f9828304160a141c88daf03e61f441468de6850b1a243998285050e0d44ca4829103e617bc2f68ccf0e661f449f58be316a615ae186829783b6364a148c7330d120a1c1a88285058a17bc2f9828304161f442f68da7061a0d5c9f58b0b17c62f7c5f4823b0d760a5cd428878850f17bc2f9828304160a1c6d7833b1b590a1e14185ef35325c62142c2830fa217bc1439a99050a6a441cb8d791b9257041458d1c850b17bc0f982830fa21a243998353072e0a146e1828d861a2f8a142c7330d120d4c2f785ed03e6333c3e887250e621c74146828b050a0b1c5a991fd19aa2f8c3d9830d1ab2344c0d68df5125615ac65942878bde17cc141820b1b5e36941cb8dad067617bc2f982830416355c66c87d11b4e1c9439887330bda1c74189830d07420b1c6df8d6f032a06646878dbb12560a1c1488b4323fa2f7c5f48bd30ad715ac5474b4396ae2d3c5a188050ad62a3c5ac52399a7e0bec6d647d18fa2270e032831c8fa3270c3e89239100a0c7a4e1c9c3199539d6d498e4a962369946be49c39e9619fc33b8b1113861bdc3d08806938717b42f887d11622106c1eb8a8b1e9619fc33b84d52ee21be43d089c296233d2c5888e7527565372588ca8b1e961f4433f85ed0cee17bc2f88b110822491c1eb84cb0df6169c11886870cee11cc07380669baf375c207840d1cb1375ea738e6496232c446eb54cb880610047324dd78bde3312588d6090fa239547a586890bda19dc2f894e316221004a659a930dea10641eb844508ca09ecd409a65021e00d499e9a9b0c2234046d18dd701a66a5ad4dcd8f1b4a339c06b9a9784ae39bad40ce551e961a243998131028e0d44d4086111b59532e7a5867f0cee12e4a6555f58bda17c4afa5a939cbe18446db5a659ade18446c44b11ac12366c3e88f4b061619fc34485ed0cee17c418e806504620f5c37d8dcd08ca09ec67b8257169e))))) (q (q (q (ReplayFast.packedGroup 6 0x35b410d80291b764b4447793312dd635ca6ddc4fd1b0204446b9823100ce104458883d10bde14046c1845318c53366b048d731b121c9438e84fd19b23602045c5ed0be210641eb84451a3e338c6c08d571aa601b4045882926a25baa55ec0a7157a362a6afd39525092af605684fd15792e4e24d9246957b02b455e8b930156357caa98d2c9abf17c42f6841d07ae1c7409892d701da1c9433f85ef0f52196c2b584cb00ba491cd2581c51abe063c3fb8ae5199e32446a48c011bea0bec6dd40ab883a02aa5c9cb9318ed02ae34385ed0cee17c405583d698ef19dc33f86f68157169c0554b93815a2af420c85ed0be20f5c07693ab0cfe19dc2f784cb0df2491c6968037158e24fcaff8d5f1726333c63b4db38bde00dc01d8d211a56343c3088a7e958f1c9439881c5032e063c2a24abd9a5a037c01b867f08f21c940e28abd032e063c56387f7192239c2563c59f25d102ae0a28472814f02b40538ac70155357e392867f0e62071469f81930332510c2a08d5e958f02b404e8ac71b652f4e72f84811ca12b1e0568d1f013a2f4c05684fd0bda17c420c83d7088a347c2f78479248e2b1c41496f919ee33ec66f84010a2a04c4670816f1a6b03cc41e4ac7815a13f42f78479248e2b1c66787310e4a150404e8a6134952b1e42084fd0bde491c39887250a82106468f95f5013a19fc34381310b16176c2ee819927061fe4d2581470dde01740ac8325158e338467b8dc919bd2b1e01780270192385c5638deb2e8e3942563c0c9004e4d44076802f013a19fc344867708022b1cbb08dc31a7658249178d331a6a07246fd86f3046a0af469b827b00ce095c14589a09bf734d4461886b1a9a0a34aaa863905161ddc96e8d36958f03b42f685f3041a019c01d8ac703d64cf2563c053041a10042f685ef0cb61bbc3bb85530a2a353a055c5ef08f2491c6be84811afe17b42f8841907ae111468f8ce32df220a49a88d1f19c6032401384190bda17cc27e8d81080202ac69885152ec2042c106855303d61ddc6b698c904363622055c09d007258cc9b140a7813a029c0558d7d007a676c6bb40ab815a17b42f880ab0832347c1eb84451bf62b1c67b4dfb9a3e03b404e8dfb1c7700f49b14dfb807a34fe55e81c4815702b404e8db2814f02740568d3f014e02ac6d94de983220402055c0ab0bda17c420c83d7088a2b1ea918159262502ae68f80ab19d204c45634187830e4c4a563c0cd1a3e33845638cdf02de59cc41a88411b912b1e04e8ac6907321bc41c40ab9a3e02746fd8ce100de372c055804d1bd20292055cd1f2bea33f407680ab050669bc673829519e668746708dcb00de337c7048cff1c5f06649844e098aca146ca924dfb9a3e57d41ec87250cfe1a1c39893132e0a061c0c6818b096e33fc3ff8c908157347c04e8ce11b9601bc0558de9906a21046e48ac719bd372e076817502de33ccd0e8cde9b9303ccb2e84fd19f5370e2009744814f17b42f88d7f0832347c1eb8ce3088a009c03580c90112548c414882502b24d3405382831b86685c6b7828b0de635c26e1cd891b8613f46c04dc3880600bcba38d732c1235b410d9761020234c269fc0ad1a7e370c2808d829b8702b404e84b91b6705140a48db29af7081c99e4d3f813a12e41ff80ad0b1e34fc6bd81451b671a1c2f686770be211cc1eb805f349535ee6a98139019e338c0358453306d34fe04e8d3f0be217b422283d700be676cd258d769a7f0ffc06784c111a64d34b7680cf00de1304469934d11aa4d1404496731af635dc6778d3f1c060394d0e4d7b829e051c6714d798d2a1d049504d5f8ff2176a6a0c2fb1415347e2f685f10832698267ac37b0509324614287250e6217bc92385451921333e7278cb39966143c2898d429967393428d8d4698bf549c0434c3b8a2a5afa565cc5f187604545654b5383520402056c0ad16a51e8e3928731033f00e401e8540815b1e8c01d8db300ba017c0cf80ad2bee38f42f78a7f0ab61844c648e448f471e8c6678d7a8f47067c056852b1a8214246e18d5f0f4633d4559c0d12d7d1e8e0cf80ad0a56350408385091bf635e49428dc31abe03cc07d8843106e205c2ac95f71c7a01c468f96772a0e587c71f419f96a635e40cf8dc325d1067e05695f71c7a2acc6d9819f020a350433f86870d1217bc2ee8cb3006e347c2588a7f0c2239143d18de90de60bec6e593a726ad32ce056819f0bbe57dc71e8ab31b6604146a085ef19665e0c7228611183e391c17e87ef1c5d36666558c630b22330a659c19f015a177c6f48cb3033e04146a08ab31b660bec0849285015a17742ef95f71c7a1c9433f86870bda17cc3fc8dc903d63664b1181c91c1257b42b08e3f0962108c0388e4519ea0354b2b4e098abe1e740338e45018e595a6e4c7250cfe1fe405695f71c7a2acc6d985ef00ca15843ce8e450c22307a559c19f015a1c9433f86890bde17cc38e803b1566177c2ee8b53040e3954585820b0bee01942b087a7250a1fbc05c82be96a735e45a7c7310e3a141a559cd793421067e05686870d122acc01c819f03524a146e48082956735045598b531abd2ace0568d57023e06949428d1f1c5e00ec5a78db315660bf44e54b5396a6333e0a38e0896a737246bd8cf501a238ecb2a8ccf1bd20bec5a98db2999f333c9988dca9c77583c67a4dfb82b6) (q (ReplayFast.packedGroup 6 0x2aa40658cdd1a3a339cb0e86f31a02342c67b8611011617b42f7994919ca17e45a981a7037e2bc25a9cce10e4a19fc34487330bda17bc679835302be312c57881a9016a1ffc67a8b8c815b345c0568b5283c30724028804f10de219448681f903c20c3c31b4cd9809a014466c4d179552032c05686f51a59342e24d8d0a9537022c1df8a9b0c22697a19ac76105ca0cd2685c5ef0be22b8266cccd901f533ae1d783e090db21b407c4cd9908623141f04aa9955234c4056c03700e24a12045c0ad09fa022a668c5f719cd333620192d0996717b42f9961929a24cf2648c0e119a130eeb80881898530384ba74b0b82b20702045c0ad0a02022a055c23525b1029e01c9284811b102c26093390a9d022e04580ad0bda17c4055841d07ae1114afd808d1a3e04e404b8c29014e63249118039006e00b401d877719b22d4c5858e591b3e39346928db907fe00a424094e4961739cc6b18e4b18763512046c0ab0be202b42f695fb083a0f5c04586870cee11cc64886f31a6202346e88d91021e2c2c659820f1b4932ce20e86f31ba217bc5858ccd1b4a580469b8033241a33ac6e6408d815602b420e86770bda17c41eb868708e6333405680ab083a17b42f883d72bf619dc34384731a1632cc04586f31a62324422285ef2c023364906808d0dde399a685c6f334ce085c1088d933156363a046d603011a095c6998ceb1b350236b018e6f011a10049a28d4310ae583c0e08d6102c6355c09d8d169967022c05580ad083a19dc2f685f107ae1a1c23986f31a6257ec64885ef19f633a4672810f042e32ccb008cdf241a00c467b8ceb88020a5a659c0391966676c6774cb3811602b43798ce901c64b6411a83a119d502ae05680ab1a3e32cc666c5f10be600e401296330202040c9b180b703522b92659c0ad015610642f685f107ae347c34485f31966027466681ed1eee676ca864ccd8116032c2f780ad083258049068d0b19b2580c68f8c91199a340467d8cdf19ee339428a821b137933360568d1f1922022c06585ed0be210641eb84450bde17ccb7c8829103a08346bd4cb38bde02b405584192c02483468f808b0bda17cc6668d57027632ccb1781ec999b022c0568d1f083217bcb00920d1a1635542f68ccd19663ddc9b14ccd8116034401385ef015a1064b00920d2c0617b42f883d7088a347c2f9803701c600940338069041a33326aaccdd19f6337c67b8d570a2a33846a9c15b1a6934c606b80d119d1333666c8ccc9a17532c726840f1ca1336608781071a8d3336968881910b64d140e0808919be056c6704cb39922580c6958d251a1a33746838d21081e043c10d80d1052f14544de40ab815a1a1c2f686770be20a5c055805f31320f5a14bc0ab0bde00e401d803d14fe1e8ca71828d14c2145470740ab81560a5c05645a3806a00cc6da42979386029a055c0ad18520a5c392871d0f5602ac2d187d9abfe1f62614c06500ba029a14bc5ed0be607aa055c08b16a632cc6eb80ad185234ac6928d131a1a08843be802901560a5c68b813b1a1102ae01a802d0156348214bd2d1296a216c28481c102b2041414b4c2981162d4c6598dd7005e30a46668cd91aca35ac6aa822100524b4447796ea99b3375c0458cb316a630a4666802f027604e47128c9104424b4447796eb1c2d33360178ded1be237dc6ac8d93043604e4014881919d64d14b7d4cb3821e04346f74c918052009c6724c29805e022c05685ef02ba2e7c0e0828310aa216c9a694eb08f2491c61492d100523674b3b8d9a9853083494a933c973f0574418973a96a70364b1845a39aae02b401b80a700ca3244d08808b0bde17cc1e88b53040e168c5c9c67f0cee1bea2d1c73300ca2e4c6678be10b462e7ca6782a7035a1fbc9f5839897c33994b1f8e50973f1c9438e87ab11020c4c5cf48819b4e22046f34b9f8bde2e7c1868be0973f538c146851505f238c22d1ccb30e4a1c743d585ed0bde33345fd8c2d173e30a460d9a630e8a4f142d18be4999b333466c877d1bd6145469d4cd99cb23a946a34b938e4a1cc42a080650e3a1eac6eb8cd9172617b42f78127193218bc64d4cd98e6617b4a6782a723fa4fac5be8c9f193263f46204b53815a32445a987250e6214ec08140a78bda19dc2f880a6992300dc055c5ed0cee17c420880a787ae6574942408b815a022c05380ab006e684401b8147028a355c06f87250cfe1a242f985f1038a6a3c0c78197004a1ffc9ca8c911c4133366b28d6b0efa35625c9ce651c7235ac5c98d4c957b06540cb87fe8157052404540a78156022c0538abc972703cc0b8883c957b04c40a29a4b1c7636ca055c0ad011602ac3778abc81172af405380ad1a1617b42f8808b083a0f5c01b86870cee17cc2808b9328fa11ca5c9c6ef011700dc6dd841901c634c4bb884fd1b0217bc5c98d311a3a2c4466c8d6d1b121c942f6871d1ae61eac3be808b199a076c5f04d319a3e338c6b880d30d1219dc66c827b34fa36242f78b931afa100c01a85ed0be210641eb84452bea360c0718d6d04361a1c39884fd1aae36040458d530b1635cc0368e6f011248bc08588291ade2c44698886b039207dc59e82830aca5d8c6c24dbb8cfe19dc37d80370be217cc6bf8dbb01aa370a6ddccd91a3a038401b85f30be236ec6e1d47d19c536ee6b7803309fa36046c48d7f081a) (ReplayFast.packedGroup 6 0x33de0a3813b035d33d6350864d2eb533ce01c8066993b1a9436184d30c8a1bda4dcc02b08a210149fe4935a6ea4be48e149319e460a2c84e491985c665acb314911847e24d23e9c5a90fa521de3a2948e8d331a644dc47d585c65452339c35708971a8c3a388050fa911261bd8c9c84bf1a6c2f281db04be473c224947f12ca21d4225892e8893112422c9a8d0ce5097e34d891112322414498887712c6097c226947e8897112c12f4ce98d865f5a64ec23f1939339e0f997a493571a8c4d54ce59252337e8db888499bb5e940f8937299a31dac32187a4999f1d849054c5f8b624f12613c42b0b225ee207ec03101f92fae0ed8d50971b17949a94b6f8d364f0a5acc17702de3dfa5a9cf0902e63b425a7c4512df12d0e7ee94c31ee92b1e7cb90ed02ca40aa540c69d1685290603580c918be672a4dcc5e5126221c49d149ab900a6722440c37d05c6654a254c03b006e1a3c34182c28297052c2dc85c1149d052e4c785b51325010e25486a50952553c350888113723f140198f8d029612a4350923d1f0a010c74184511356290412b85f91f261b9c7e849b980663e340a584a90d4248f47c280431d06553c20986ed0dca663c7c98fd11f7a095c2fc89b882971a9c25440439f5e553c0178ee11502586c24d8fc501ba58ac0ac8479095200fc02182752a0a052c22295591efd2a060178ee100663e341598fb9054a3e4c1cd96b51f4122067de861f8822663a254c02f1dc200cc7c6954f1a96352425480e101c6187c15782b501661a44b2d86fa8c3f00bc77084a901c6038403080331f1a553c104861f0c3a1bea254c02f1dc200cc7c6954f1a9635244408a8105560744101954f00663e34563861d1a9600bc7708881150212a424d82250df52b1eaa780331f1a22046a5802f1dc22a046a499a305552a060608021003e01ec03e923f303a0fca440c02f1dc200cc7c6954f005a352c6a482af054a0ad415586912cb61bec209849103fe019a31cc2a50556591c30f97588bef009c017961088e305d4b21428d86e20d8c5b7428789de13fc39b42858ba6566a027c0a7009e0514056c14f1aed013e053808b077e1cc438e804f01a611c405699fb1ae102b61428471015a1bcc37a93ab25b902b614286f308e218e4540804f0192029c06387250bde1c743d585f7050e2b1c0568d471a9a34ec1468880958f1c9438e87ab1ae617bc6c08d89162222063be8c2c815b17dc39286f30e3a1eac31c8a810bde1bd4aff8c2d1822538c28a8ccf1a42127405642878bee0a1c44086f51a9e0bec6df48818bee344c5ac88808c731c9439886390a810a16238804f01a6032406a80a7018e35fc6918dcf1a3a36dc72c8d450e4a19fc39886890e666a3c0e28e33032e062417e8e5d0a7e1ffc1a9851317d60d941424471809e034c06480d5018e2b1c6918dcf006e2d3c20a97710e4a1ccc38e8b4f0e5617bc20a83b90a12013c06a8ac708e2034c6e780c91a4634746db8d451bda0bec06a80a71afe0324691804d018e1c940e28159032a062407f8e3330ca358c41f828501e601b44258365022d2d3e238804f019203545638d23014e35fc0698dcf0cfe1a1c2568197261111c6563804f01aa034c6e780c91a4634746db8037014e35fc6a280c70e4a19fc39887330bde1c745a780650846105472f8e7508e26a3c0e28d3f1c66065c49582fd124e39742a287f726863062238c04f01aa034c6e780c91a4634746db8d4501160efc343867708e217b42f78ded05f6309c5fc85f92c4e6a225a7cd1d1b6e00dc6a2808b0bda17bc2f883f32ee2019c6f6822b04660bec6ce8e5f1cea17e46134ac7818e022c1df8687083e2d3c563968d0b4e5932563c08b158e013c06980c91a22342c6e68d3708f212746ea851b2cce116427c8dd2958f013c06480c7169e2b1c685803d150257dc6948d070a1201340e281591a7e34240369525029215946934ac7971a2b1c2fb86f3083e2d4c6684ac7971a1bcc2fb8ac719a334ac69086111a1d2e36379841f0bee2e346688ac78de6107c392871d0dea1e9c563856099a3022c2f685ef1a0e34ac6878d1305f6284c61385f91cee08ac6864b8d883e1bd46968b53806e5dc25a7c04f01a6029c6b886f51b152bc6474854e9553022c1df8b4e8c73104cb00404f809e33dc01e8cdf014e338c026808b077e1cc42f785f10e3a05240988cfd19c2141cafb8415250a33fc1fa80690aca05ccc61404f99be014402780c701160efc3438aa90a12146c28a8cff19f62bc466e80cf019a33e4674841f2bda1bcc2fb87771a0213e467386112c9a11e4b3892570c712aa604583af19be2aa467c80cf19ba355c67080f316a633fc23f817319b12d4e0678cdd15e3029c67180c72da52aa60538ce301160ebc66f804d00a22aa466e80cd19d21bcc680813119c203cc6e580fb108623141f2861119a12aa60538ce301160ebc66f80c71aae338407996af19b211e40a4808b077e1a1c39886770e3a11d4b468506815b00dc04583bf0e4a1a1c398819702925934d08841f0a821772053c051018e022c06880cb155202b4b0e8cdd0de634746808ce71a1633dc1d78611014e337c6ab8ce101e6056c57883e5096a5812578cd0b19ee022c1df86870a36145467f8cfb093a107c27c964c814f034405680cb19ba00dcb1c80ad01a233bc05380ad01a2))) (q (ReplayFast.packedGroup 6 0x32bc99d8c6691331d5465785b111321f8c35f835d1712522462791f918454d4e2cf84e126a6324c3aa87350b4e167c2c79363319a2e049ab948906ba0e1caee87e2a6c71cec4b7880f279231729abc59f188a47e460b53538e761d54270873509b2169c2c7943929fe16e456f8c5b279247444ae8113236e4d4c62097bf319a2df29a9d1f918194cf62ad8126a66f4cbc0eb867d067218343a6835aa65f090cb87532583560402987c24133214c16118822d04ed4b3e01380d325a14afe08584012db94a560879720a5030d44aab8733290949ae0ba8a40998f331c8f0526981e605bc08c525f8076072cbd7486d8442689a008c6ad2eb500361088011106a028c005800d10d9495e29596cca4ab03cc2898d46a47f1214054523d819220c46fd523b8366540c0d8523986f6531291bc41309365cb290bc715065d482e2a3851ea4071adcd1f51fdae3a049a8fad38f2c5a61d28e8c42b189a1644ad351cd8446605a8c5c0ff23ea5ac203ac0750135186e30d921e83eb38c441c81f4a13b10c4ae380e1241a12c2848c7b7335d420e01b80dd2d79419e32686f6a0bf10acbdc5021a122420c3089066a02f1da43d44fc5845a0c727e0c36524f225bc8ec880f0f921c248e64fbd86d6480a7c6ce5724d24a0a7bbd9712e913a961c08ea49e8b64a48e74f1781a6084499b8cd49d9b0824105806500460fca763c76307be1ae42d7842f09b6497c244429782160a5a752c1f31ccd39e675b825720fd39d636298489ce302042214dcdaf0e37344a64e6f8f7a62326bdc72f05ce0914a42495184961f0497682c3057601e403e86eb12a21ccc6bd4e6785fe49a4cb44e65883e4c12731d32502f605a47c14e5d821203e26f7c6a71bdd358e6b195768c73347431c425f8f66097a6d7c0d11b5d39663d997cc951f1ecc5474e4f86f25ffa726c7352b3d060e1bc818292371cf448d4e4b8eb665ea723c7b7304939163a199409bcf1d046f34d298baa34a2721c7c12895390606f9a8e9c7f1a0c9bb4cc78b8e331a71ec4312bf9248e35c89229c7716cc9674e3986e65062698c0e31a6133ae1fe8cea9c67083cb7a4e3181965cea707c38b2ae12d262e68b489bf70324ce540438062010a6fac5c9311137be36499aa9bdb1cfcc304deb803e61326f3c7b33279375e3db94809bab1b1cb8b4dd38f66609a6e8c38532b1373e3a1977c9b9b1cfcac24dcb8e7e52626e4c36b2f61370e01596869373108c1198e76801359ec9a78d32800f114400488290112001c00789b89b7f11446934dbb9b76413483181811e1936ee6dd916f02d23d4a6ddc16d02d63cf26dcd043073a43e26dbc80f23b20b8ca9f866506590bce8ef81d905e5024e1ea92ab250e024c23a47e78ebe690a0a5c037007a052c25787e70bbe10eccc447478e8e1f6a6d9cfcf1e9e058c82f4d939f9e05bc7a7495982ba3b7a3f3cdb30296478c5458037007a369425785ad132a29c451f86c709621f9c2c88a8723660d5c9dd8a288fcf36d453f842b132a1f9c4ec838512b225bc94684e10ae2364c4f981270226265402d8037007201740e2832527160c5cbf647e79b6a29fc3ae86b70856265402d8037007212a41ae87e7038a25c44b784e111264a346c985710ada049c08987152716283c0ad997a9b6b1dccc104db3a5b6052a6d3c03d00721db42ad927e9b4b19d433d84b08297052c5454d9f9356266a6cdc5e327a11ebe1b783711305052e0a5899514a21ebc2f184e71b26049c3aa990f12e225bc48a880f1b36151c8df89f29b3b0c5c4f94d9b89ce364c093803d007215043948a0f23f228a4c7098ff13e62a1c8ee89b69b2700f401c855b1b171db42a04d81821e04343c1409f885212f404f848c8f5f26542e08d810f5e363c6c547af8b8200dc01c8d9b1e8a3b840ad8ef527a228fc2298e79027e3cd20a5c5e11516052c4ca8a7114a210bc6c78d8b1b264ad44b8896f122a4a343d78d9b807a00e40b18fc109023f123d7ca71132a00f401d803700723c5c770815b0aea1c1c38684db14c214f43d78547024e51a45074d93806e00e46c8c16902ca3b826c7c05b0389362e01e803720aa3c2424090509b0300f401b918a9afb10741ea865a9af70a846414d6bb3624e2411984cb0d8e10c49c784ad01c2488a6b2d9b1271208cc26586a50d8e10c4c3a846d01ce0efc045927d313e0b726b1d21f0c863d54aea4d61895612943484d59ac2e071264ec10f03810a763528ce926e617bc34593712b62327414e923b2b7d355e323936e9aab4ebc06180bf09ae01ec36497289aa30844018810b081e27326a7c51b2d7d352e07093f3017e10c41504c3b804e30ea6a3c15b01f52e7e0658b9e9a8b3aa4766877d1d8d350e41b88c5014a003c1f04d3f875e0ff41e34d3b804e035440d4d37875e5a9a699c16b038134c624d80be9a0b129ca8d491f89c21db468246138c26247c2444c7b8e4e1e94b5e8c7a9a5b02ec36a838727e934a636a877307de18accc9920895bb16ec2e08adc9a4f0344b644d25922a224c3ad830f2f0e0c0431697f69a471db43a598e29a3f1cbc98792be9a2f08f4c404d1385c20c3c43b4d119a2241341cd90349a230e84ce24d0f95de2afc1bb8ac49a1b042c07d4d0b91424c0c40989690ae6198c3e54d099df6405c14590209a0f23d4903921699f7019cbb882330f4d) (q (ReplayFast.packedGroup 6 0x43141d0839f21f9587e1168324a15b66d435495cca1435b54a9c9728a11b175c2e4812ea01b110c010812e9fa30d1439b4f6b9ed6056c0b08fd09ed73dac0b3900ca0e7582c0934f9da0e60864110908c9f173e2c87e8fb305f642b27c5d0a11f3a0bdc7c550a185f20bf4850560595925b4c5714b43ac0a2d0aa28cfd72c3e5142b69c59115d9596e1f993658be24d92a65c1711fb54886a659220ac07036401881072de65b8a883c0650ac13d8606e80712cb6546a798d5d52bb2490a777ceef02c63d8256cc16b1d9d2b5e0e9802495ab12bc21c83f495a7121c8834ab795b22b5456b8ab727de2b4a77cc0d71df13b9e06c8f3096872d0cb018ee702f63d5a7c9d6d31df13d667ac81611f255cee0ad816502ce401ab99cfa102c23d6ab69c0db2da536be0b38daea7fb00ac40e882908b25a4400793fcae5b54540f697298be61cda88dd5a7025d41ce839821b22355c862278c60ae3300ec1128066ae2f3c8c0b28ed29d0f5ac4a758e86a00740a40ad8f949cc7398c79e904d02c63eea6a2cd45024d3d967b28165200559ee035967a9c9300dc7244dbf9fe23a746df90dcae1f5a5c04d5605ac0658140b481651d9d5c063a099beadeb553c87450d7a1ae46642019182a1af10341ff91909c1305cc70450c5a18a0e7486b54fd8aca164aa76cfeb1e1a05bc7c14f479e8e058c7e3523d820e48f25bdc61116f53c7601b94fc9df353b477c8f1c92b7278450c895b15415bb68649029073a436ab75c41d0766187c31f83f2a9e74e143a094f2adbb0b1483853b7849a4edc15e56d3819a3c0ab68c4652cf9461e1ff9186ad4f00f42088066ad0f0f4c033568182c63d8ab37c15d2d6129061478a40acb7614c060429780620a5ab2bc16b02c63f42b2ac5f92c8f095c5a24ccd806a333291ec1632479315606f8c54ac831a94c4354e5a9ca2f72b1fc4150a5a1582b1cc02b27f958ce17d8a12ac631fbc403562b8a12040ab11c4812cee20ec675561f84da3f5ab0ec221306558661528225040558463b98540862b0c54181810b0f05583e77e8fdb02de3dcab02cf5f1fba058c7765603ac0605d40af81711da1580e5a1815d02b63b5a006c28b00192d665a98b5902b605847704b53ac062d645a956039dce3d5c0be8fe6ac031fdc0cc87f8abff3c7c24090de9e87465c242847f1e8539ee73d84811d81001e2028006a8b339e486a467183e616f41ef8670925f1a7411d87b3085e1b04a2c892f11f62594978870728f5516638887052b493cc60658f30a7cf136c9f3997e90a308f434e8851065946f608a88f5240e51648de46079006181a19ac115066957f607699f2a74709042f686ad0d21347e3998d1e92d708f44b552e7847a0b8c8ee895d240e0cb44b1888912ca21d443b839b274532b634e8caca38308f4acb467181421b0497391c1112a19c4ce6532b806e4caaafdc40b1a6957de39087350a0d09be343867f0961098e131826f055557d6207810f1379181630297332cf957be0189715014a000440655e781d21064b6854038c0a4924a0155dd81c600dccf955c7919220baae0c0d902ce114c6d7885510ae1c8c9a2952b2d0156ee3d999048fcf0b8c3a187e696b305745ac55a7803e0ba2acfc1d3040d561658780f716653bce07a938b02b6058c77955718772532c1fa550baa162ceaaa9cb7d0b622e0292cc59d24b219ecb5c4c0f8ec21d743af8c0eaa9b0b8caa6554fa39e2bbc65085b31961422e3029586a10b4214229908aaa9b0b845f65545807608a40335515839e07b2a85c5b1166553965e485b11781473e8e798bd15c5473e2dc99089a1f343c1be94e4922f21dc48b91ceaa0f17e45a254f98eda6742a73cc1f06ee3312a72cc2506ea3142590c67d0cea2c8274ac02b0052009c74a54e3a43a075aa6ec1f129a71d841805341a6864d02a65c02305d153167b481631de92fc62fc840929bd2ea65f882e11751530e15893af0d2152d63a19798a93318b4a47c75533dd5226aa294b8a90304147e9547f8ba25532900c6d5240151f6171832ca8d3087c4de544b8e6e141c1df808aa893173cadd544386d20b843db84db01ee250444894aaa87346fca2494b8a8331aecc5b53f9861e1d6c3c153f58406089c11487a6a7e7059c181536f86d61d841728dc92ee6379e4ae87ca83f300540fc4da589a20b5c05988999b4a1bf2278c5a9113213c466545738e824f12278c58f09b222646f384f10ae54cde1728c248ae731445ee874305c6636c8ea44f19132167c65885a718d210ac54594310b52332c34d8c2526de379c278873509b2163c9f9896312ba222444988f532fe683c2b98c8d15de044ca1793eb06a62f740aa8b4d06ba1d0c170830d272a21dc9ad9509255632fc0f881d9266d4fce3e58ccaa6df22649b753c3880e0f1a9b7c4e11941379e44c84e11bce32828e5c1030371379e3b38c2511334dbc44c859f09e2138426c85a7024e163c6f38bc1181a1d0c3b0836b29f1379e3af8d8d27861d046f391cb329a305a9e1cca918c23074a7d927b34514eae3b0875f18194dde43f893aa6e3608454b536f8b52169c2cf84e109b21cd42c78c9f195e319c3af936308564d5c40989752f721f8c35f835d171252245f753538c7a645244cc59f0b524d4c2d384d90e6a138464f93630b1e22644b7928d26ad4d8e2d88caea6af) (ReplayFast.packedGroup 6 0x1a0c37e44b18d8e132c2589388b2b331141828c16b2af3144ca9c3051849653e921994f243d653665f8c4923f230728dcc36f23726332ca0c773346964fec4e8c44a34f30142da8c16a17f11cc36e869099f3022c22c844f19f135560718d5495d32ae45768ae727de2ba2742ce85186d401636297b69fab1ba43484f8f9f863f543088f8e9fcb463c8d38611217d3ba67ad8ee902c63f62199c69d06653ede3f1896f23b2203c7db8fe51b6e21445834fe597b65e245a54fb7b27e313a7b3c423083e1bea199c23d06653ce67b38fe49dbf3b7c0b281631e713b7e7db81691dbd3d9e7b3816502b640127b3cf6702be3edac9ecad9271e5812c94c6c7096d3a6e06b80d11d35447e10f821d223d649620f972eb23b108c20f86fe83fb07f415e5917811610241fe8e50b21f0d8c6db88a934a164261898317172d64161898becb1fb33ec99586fcb1ef1724b8e44b1992e12c2c73c037007a12bac71c33d29094696362987ea17b46348d290bcb1c310ac632534985aa4d2299ac2d92669636e0ec8cf519793ef63b08fbcb1870dac953929f17095fbe36397ef09594e463269390a92321d4bcf40af8d9202bca4858bda7121e74c5ac6a531694a3e1b0999e92db4a3c3e4895d11ea46dc4b658b9a3b648e2c5bc695168962ae9d482a0aa4f5be4a938dfa99f700dc67d58658b3e3faa82ec6d304965df41614f6d89ce639a3fdc7710ff50a7e14f82a90d213d3682e98651f9a058c7a64ef7b1563bdc0b881751dc93bde77b817b1ed962ae79e8fbb02de4022a62d1f916c52d661d783fd07c92d4e74e8ab31fe12b665ac8b53298a059c56c552bad623c7a8cbc85510ae1c8c9a2952b01f5351e0798d469e1b3c348cb99f0a3df139c8f74f4fa2da3f3c0bd8f4e9af71ccc6bd4d33819634ca003c0d5000d002606c8008afc7169cce04def803e37babefd7df2fc553ce02e832296b3044c5ac433586ee0cd299bc69529e52ea699b8ba8b13316dccab523f819e48fa92ac10f24a954a607595909b4b1b246d24d47820e351a56ec5b515b9440e1079528830716dc0c1407b80f6440ac0bc1a1302d2bae3518aeaaebb083cbae588d8d8e669a32ac22d03cd004632a80109c1f1744707580d821660326a8c0291aa10f3635683cc8c271ae43094c3b81a230ea440c743110162263a198f692670d9c499570d8f825c32808d0db1fe205e48744e8ba022095c745586582ce05ac76f585b89ce17242c3428d86da0a32b94d7c900495bb61828c22acd71dc4c2d550b8baa1dc4c3281a72cd553ee0d28d10a4d3436c7ca82f9219148d60ce8d119a225bb2766c61d1d9946562ea84aea007400c1c8517d80de49a28bac5df0bc610ecb5c4ec9aa162d3275ecebd232a3b24228917ca2070abc91a50c786de0d945b55033ae52431c87f839f2065438664c94fb197d415630f864124193b0e6348c5d0b62316a751cea308a611648814ebda0aa3af42278ec2a0ab114c22c91748c03180406c80d721c1180681380db20a907960f28600aedb5db40d85887824204a42ef567fad320ba40ea8278a5170d141c94399868a0e627f5d28b2d7100460f280109d0b31142c88c4e95af00f4b3f83ed15ad39fe7428e7f02e63a3a7b7cf6f1fd63e0c0b990629edf3dbc0ad81611fa562060a79070b0c304ec83851b5aa0a46d404d519782d6059c7724f439e8662e48cb584d827e41c2306c1e30c194b3e06880889e17100c9674ee39dc63c2a786cf8320c605f47864f81a98646ea7b5cf6b1f01612606980d521c54bae97590b6b06f06849655833864e045a7b7cf6d02ce403a7accf591edd609e18e9070b04b695c821581f8836187cb4584b0b03b1fcc7e8581785664b2abffd3452d214bae17d8fc2a0af2e245c0859116e504ae09592ea8ce30dfc3384f479e8e415abfbcc0501422d8abf6c99903e6261ab40c1d10405517e21a945ea7174e2c875565786860ba2ab5d5ed29db13f42375417820e04347d1538ba132184486f530f812e070c0ab4f9389fa053c23746758cea660a77ccef91f25407e987957704f53c0e1d0901e9de30bf417d91009db73c0c76d815d2d013b6e778815b1db542a610990a8a01728fc543859114e1400eaf182e903aa0af23fac7f50d21364e6c9900a9e030a9c92d4eef894a55aa76ccf011dde05740ad8ed89ef353b47bc8ef702c63db27f7da3121d53f8611794169ef305740ad8ee499f7038467d4f039ef23c0c0b78fe09de7400c7f849599fde3bcc4ac938a9efb05940b48ed49e0f3df40bd8f06a08b41147bc81711fc13d4627199fe9d03114c7404ee3acae3d44771400d82120032039c07301355f5e21b8082af9b040c0d8446d8cee1a1c23657b18736408abc3c6770d0e11d2830d28725be0ef27f4c24323593e067c0906102e63fa28a8d13522a217e483d400d85f600327a8c1671ea13fbe7798f669eb33d640b3815b1fdd41261198e489fcb3df482481711fc95df6112959eaee719dc344827eaec709941388690a8cf19eca33575b8cea645aba3c41507ed301e1868c06ae8b01f40625729ae520e6c1d0904aae5343641ce9026adc708dc15d81cd03d9430e49890c2ad2f5a5c09746018ea21802b69c6d3057909ce7cb90ed05fa426a133c27304cd585633d981ea1fb58542b043bd804a4aac1de50c5adaa1d440f55025a04a)))) (q (q (ReplayFast.packedGroup 6 0xd8c428828d0022327c6658b4b0b7e08f41988e1f0d925ebc124922718ce1a7c92e93e31915214614685ad10a231046288ac50ebe23c61b88fb690a316b41468011142a23c45528aef15be0d94960896f23b2203c42848f1a2ea0a341b18011142a23c41c985e3206e041409c8fa530ea3aac0b18c6908a63cbc24e912691e316b4c7d811302ae041447898792a0a0e4c5a14a158b5a2d2c1988ccb06ca2bb45a585e30b5a45d40898a15127a4c0c4bb94232406049c661820126e528561b28113142a24f498189772846480c0938cc307da33a2198c23d19960d9464f875f15da0e545c48331206e1afc91c815d34f625ca146c011051a5ebc00f8243010a0e4c6f780c51d86314461f8ac51ba22db2761cec315de0d94aed912c9d870d8cc90485dabb663ea146c6a700221efc2d685e310ba10ec36392a52f2647b411c824302260cc41468c51158a0dc481b9131037e201c7618a14851b1a9c21d86c723da044cc7d8b8b15de61b450a8c690d360a34c078126851b0a3481b81bf1d8744a43a593152836041409c912507923e947558401266a1454013829721960b245be4331993e313c6658aed17121d7cc5c83309c87096409341cda43e073415c82529c4f0e4c8954db98e3e1c9c3d24bf1aac61e924bac4d509a6019a47fd5332d7123de3a5941b2d72491433d868300c6039caba864d0df51f5636e87d491e30e54b168b4290bb1efc2f1992f072920c610d8bf08797138c8ba858684b3138c3df812302ae5ae404a86830d4e1d2cab185072bce1bec169975902060e440d740858f7e4b1a008c011010a0f2c8a4825910ba176c36384790bbe05648a9903d021e1f04c4381570faa54148a18ee7106121768a7954f0242055ca8297cc84b3096442e914e9137201c8a942598bbe09642ed485d8d4e553c9a097c31af6611a418c40b10ba131a3eac6e90e2f03a403a42598f8209143538d7b25020694a224085802209641e59a7f010a553c761982f0b221a6c82b8c9317920dbc35f875f0e865e32042c3cb34fe0044042914d2086455c08785df0bb6621c0ac982f08f23ffc82b810306de3ec489881ad1e6e032c4189672810b0f2cd3f82590022201c3bb8717192631743af869b010a31f435e95ad04bb1d0c5e4408598ba1a6c6499a7f0faa2cec4788157113602142ef8bc9305e1d0c12e905691e30484b0287dfaf8225bc40791dd17911f563538d7b179252943a1835d1f961f1a38bda7f0b22316c26d875f0fbe177c2ed982f0e2e415c5fb8b25175e1de61868fde879700443bc83cb26811de6008877904b2004447b87c1100e23c43ea8b330d3a1d2cabd83cb178232642ed8c750e86076c35e907d2b5a56cca8a95870ea655bca2548f1969a55ec5ee8cbf0e8647740ed89631112542461247d58eee11143ea87dfa07e452c0878e73228a1bd437790d122aa0e7c10f840f2582155c4b788f1101e24349c2863a84b3004465b8c9f195e0964633842b199616c43af84db0fbe2d2c4ba8157285e54145ed88ff100e049c8a690431ffe3cdc2a598eb173d23fe3a5850718460efcd10830d05c225c448b8889197a23fc1764975822604842ba8aed102625d4bde489b82ae541408181b1327909660088ccb193e32bc2d88cb704b2201c3bccd650bb6455a12ccc9f09b61d7c2d8889b16961de4645842f250625cc4b78875251a15d408981572aae02149439a0917120b1cd1298db04b123fe0ec8cf491ef1f04122972b2682176c81f914b22ae111440387771ce6451437a86dd1faa54eca3347df97b61c5c64587df12e225bc94685750226055caab93eb011e0b7cafb8025171a0f3c65e47178d4e1c5c6bd8813294a25d41ae87e28ef31a9464f875f0d8e10c426596411c861de45c4489bb0da02646458157022610bc47b87de8fab0f2c2ed477986de692435f881112e607c4927937325fe483493747178d4e09143e09281254a044c213857487971a943e084cb2c825caccae83cb049e00922b3c83129d500460088567188231446278ba5188a65ec3af84db2859159e81e8567193e2f6c6578ccb0ebe136c2d883650faa3edc47f8b8930de4d5a2b3cdb90ace1de465045679b720d949b785670b6230322b3d12b229e226c2ef81ab035a3eb4c028f328023159c65b8011188231446278ba5188a3a143af84db0e8655ec62485e5270a258caa689428023389c64f8bdb195e332c3af84db0b620b8c1b287d51f6e1c5c5c494930e8a32f46c68011012a5a1a713cdb90b22625471393410aca3b0cb20870f07aa4382c4acbdd34fe55ec65f92e7270a2d344ae986f240e693a713c3651136044c7138bc118b6055cabd809919324b9c5994e2786ca1f9c3af8baf312a3eda6dcd98317911de65ee84db0e86483c6124567824e201c8a68567193e313c5ed8caf19961d6426d873f05c60d9438b4567900e049c8a99043331e455c2ef8db91ffe055c2b38c4118a22e947428759062e026487c99911f6d159e0938807196e159c5e08bc917ba1d649e38365175e02647db4567824e1cec713831705c6660c87c82f10ace538444291590ef2208a6dcd043034a44c46dc9991873e4b7486a598f824e201ca7283173319660e64987e7196165eebc28c50addb5bb46274f099e1205ec7bf597181c666a27eac6dd1fa94a9635392a4af435e84a5c596b8cf6) (q (ReplayFast.packedGroup 6 0x574e20b965aa2970e2c9c14f1ba29614547d74bc3aba63c6a5decb9906262f0a288d9091779142e285851098230c3418b8c10aadf176cab755b985c20c3498055958b9e10ecaca86c72dde648439895b90d2104b60969872aa871d5418b82e306ca563caa143f9ae8e0fe29fcc73f27f14a4e3da86bf04764a4a833c6a120cd64a605d93229f57143c28d8faa8967064c2595921806e00f4c9445438a861bdac8dcf4b0f4912ce0c784b2b1b70c4cc6d58b186de62c49268dfea123179c35d909098371d8c3b38c2e979f306c5cd8313179d636e1b383a2b05b179c17081f3061a0d9c2a858038e761d0c5e1548b8e76635a1fcd31507f151d61b386bb28e9507634e9233858e08ec12d4cc18d720bfe1ef88cf1242123c66082fe99af0c3434d988898370c5c60d4c35927652eca568b2897cf1cec5f3874319ad306e5e7830d18352fbe5f78c348c931b341f486493059192e08181b683ff07fc32597ce8a1b0d7c28651b18e761dfa621c7550ebe310a286c73b0a19342ed2283651a1646c49299802a27b0a54a454093a3be50740f18092a2771d54c5843f7a4660fda286c2e50a1a66f27d3d13d2276144c7d3583da40e0d84c1e991a81271acc049520f8bca56ea286d20f331614344488e4ab1730edc73855898e7e56227dfc5130a1e3efac5bd871241a6232c56c751322961de35099f69a4b0b846925803a42e600a355c6ab30ed4c063b381f306ce4c0417f589583b2477c65458878d9a5f3ac41c7290f5161e6409896729590a461488387341212a4ce15261885e4984cbf587385220e1cc4f834130e561de1ea87512b99337e66f9a20b0e7110421f84a900495bbe09696eeb0d745347d8851322ad60ee67a8b448c270f7c3094fe38e4a3f8ac07c73b024d6016172999529a55f5e40797b0af8707c4cbc57b1a70a1f1c34e8b44ae2b0b945ce55bb8e8656eab74c7430e822f52b55cbed06ce2db2b43ccc317125a061898e38ac8f06bc24e81b2ac6f092ccaa55efac6e655aaf4c30d05c20d9cbea55dbb49a258aae7d437197d56be36482d32f6d56b69c28cbeab0749cc696803b2691194e1ea8652aaeb4e146244f579eae40faab7d34122ad4fd60e993f4aadb093c17381d6a08b1cd4822400d819a0032a99c67b0d061bdaa8ac7290f4d544e38f87270f4d50b6a1690caa8a34a8c1de4fcb8b3a3f2a868d86333113f76c4b91309eff3f6c0b98f728f333dfc3cc904a9eaf43dc1d090d09ad34adc7ee817f1ead35266b4815b1a91411e0ae952295830c5c1868ac0a08b50c41a945818b02162a7f1c71d0e661cc4a254f7b876659f20f2c61f03ca5a9a7b1cf6320893d967b28fe3208e05c47bd4ee1a60a0c920bac17525fe05c477053a3a7460904af454358e3a1c943d5542da6da41dcb238eaa8c9f19443278066a33f4ebc37686e1192d05d60ba92fe95ab2b548cf974ca7f719ec34186fa95ab1b1c259974d0c862b529bbc24d2fad3d0601a802f1e814d5e3a599fa9eff1e647bf52ff9e76401c0b78fb8a0c3555c1a7825120c14b8626586c72d5657ca96fc41d2a8949d62558c969a6334c401096e88f3349d4b9d8f6902da3d7a3c6c7990f1a1cda96ad75b2e854b1e33e86850df54ade0b981791ee9400681b97b120553ece9fd90d49ec73d8c0af815b1f653d8e80081651ec549d60af815b1f7149be0ae815b1da949768be95af2ce53fa63df843b1fd24a927dac0e72ec601d272ec2f91cb93d967da8f64a48b45bc0b28fd2a4074aac97051b39e763ee40b1904a9fbf5a2c7ef519f882e12ba8ced5db19422bbc2de8c8c9e0f4d3ca754edf9dbe3c1cc39517f8d2a61aa306c6ad0c1945e63a883d328a1422661b8c6923f22fda687cd0f315a31422ffc6950e8217fa80ad179233e17e484444c582164052001d7152bde203441a8003098940560888f709f3f04340838f9e9fcf46747e7851523193dfe7f381711efd3e1626792409e233c447c281632029413e30f98832419406e80d904ea28b1c9c283503d8d66519c95b8475048e090c96f4fdf8c3e64a27e5d99b2d711e463c887850e6d3ede201917e9e6704247bd4ee78d3a62da078c09501e13b0e113968083fb09240fe4e438eaa55b43c04e27ab0657cc37d40119552004450ac6a3236523fe9a8890291ef573c93a485d825a4b52146c2e33109096612b901280230044a27825910ba0a3244dc74b28350c160f18cf484b30a34008812331e20c1412c889a851b0c1414688f7163631046288c4f158a4ddcbe048f7860a23dc57783631c4d23de1b28e2691e31adc198c69d2a250c16182833110bb0044091815702462174cf096b9100e19ec34184412a663f5c37e485d91fe23da182c0110662679419880110b9e0c146278c41187e3144941896f101e50d461b91c31c850c1619880110b9e21741828331002250d46348259024e2f7439d91c305c60c5cc9c43058b5a2174c7d8365066200442e78259100e049c8989043060a06ac0d698771f61217619880110b9e0cc40088c9f19960d94645996912e2222412c812717b60b8c428c3170e7e0bc2198c28d066231046288ac50ebe16fc478433190a20a340088331154a2bbc576869d2a261af4568843b279d0cc6428801106622174650836327c632342de83932259217642e81133076055ca8d81052fbd21769f1885c8663) (ReplayFast.packedGroup 6 0x4b74c988df1062e2f52399c2eb024e17b42f78c610c5e318a398c56b05d617b42f79a8b08465a14af5446d85d669c2137c037007a09bc2b5808b077e11b417590c71cbe34ac2278bd3146d1cae395856b1fc516966c785d7100d15ae27c856b05d6431c01e80390bda17bc3d18a6131922f822b5c7330e3a1cc43e88725027a24ac0a9856b0b4a13e437a86f305d61c9433f87f70fb208c47c28ae51c4116960a481510b4915ae0a4856b02a2054c3a386890cee09f4b2a456b82a21694377856a8b4b1f4409e815309f235dcc9e8aa88ad70544344867702a609f42f985ed0b4a0bac09e867f0dfa15ac27c8cee95370bacd3647d1971a1f4437a997a8fa305242d48a9b02a60bac5c68c3d18ee58c43e84c3d8de238a254dca9b17192e4e077841f2ee12e362d4814909f2054ccbb815302a22e34344867704fa5824b2a4b8d8d1219dc0a8827d027a0bac2f685f30b4a2e342b58cee971b19dc33f86fd05d658c4b1e8d7695533574710816132b92a6e17592dc8e8f5824cbb42eb81160efc34387310cee0bac5548b8d15361d1c5c984751b1e5c148058e1a972705141754aa995522e341758b9301da107c04583bf0d0e1a2409881452c9a357c9894b9385d62e4c9848b8d01160efc2368a9b34aa19fc2f985f11c36692c0a28197032a009467c99cf016a30f47014b93955233f43ce8b92971b05241754aa98e3a0bac04583bf0e6267ea54dc14705d5205e34485ed0cee09ec6d08b448bf3022c6cb85f91c49168e40b928485d70bac5c68aa90116589c54d879d1a3a1ddc01585ef0be2156cd0085a31aee378c6cb8e25014e043441847d18fa235da68ecaa90f422a6a67ec67f0cee1bf25c6caa915360bac3d09976953738a4175c08b077e054c70b81531b8e26ac55481531a423524ca485ef0be2156cd0085a3029e1e843ce86f5322e33f467c8baf329217b42f78a3f18c2318c62d8c6718ba676c9c287630f66136c68e896315362e346fb82eb1b4533f609d808b1b06396c6f88f9d19fa359c08684511875352669087250e3a35243798d849a933484392871d1a92361699887a69a932aa40a98d21029e108c8248e6d19f228fcced4d2182a6022c1df8e1702a636b47098805029e200c554855b1a4204ec9748e55201604ec344928533b64e54c929605020a553c6a48d849cab107c04583bf0d0e5934cb8805b33b5384e33f86770df2054c04583bf1c26385e0a797869c272aa40a986773392348420f87250cfe1c7432c98fd1b5a384c80599da9c27054c6e34dad82a62aa46d687a12bd5371e09d92e89b5b054c7364d218cee19fc37d8aa90cfe19dc3ce86fc955336b455445a39a4234742d14dad9b8e36b4a1a871d0e4a1bc43d44dc782a665dc6d6c72b1fc604f43958fe31c26054c0a896092ee6371c3cf8dac9b8f384c0a8960902a61c9438e87a50de639546774dad8dea5952677c08b0056385c6ae993d19de365c6e38dad080e095c0198f169c271cac7f181531aee65540a9877701160efc70b9a831ce6384acbdc1531c5159566e3808b0bda33bc6cb96551c4965d602f805b09ad58f6b1e8e02b2d317741c585da95cb2b949a04d71814e35fc06d8d70b2bb022c1df8d77350633bc4138d5cb2ab0544554593d9aee043c70b4d21806a00bc6904f778daa3ddac8ed91d0ac148ae25280b724555d862079760b193049c53d862f14fd431e02f805d319130f68638b7706c230f2c84c6c5206161c612482dc992f1b1464b574590863432ae6c6c50d4a5734a198abaab9b1294363849d192f325c37e5551abde049a936c6db341548ae25383bca3df1efc9154d618bc247bc2f147f58f820d1c3fa4ac1aeb609dca33926d03d52aee3488d612e892ad65608ab506262aea7ecc6a12b993d6e7ad817102ca3f627adcf7102be3d6a774c6c70d22124c37e4ed39dd23b4c77d816f1ee13b4e0ae815b1da5532e2498fd49db75544c3894cb1ee5091e00f8019048e521276cc9591db2113c76d5873b4a640aa775cf5d02c63baac38c16502be3d72aa8d0371f4a056c7fd518788ce5792818c6ff2aa21bf27cfc40d0816461a799c4c51f3e3ccc818584b8bba5c7c2f04f15b0e210c490684b097873c545e154d58eaa53543c1580d842a3332617c75b185d4c861c3824b2641574e723889e9f13351c7ff42739f1209cc7d282fb214d541e87190df1e3e4374b118ff0a6b319f49ac4535890e53aa298c5350a62574a854c2212151512e2a0861f0a0d3e2613982f905ee3e229d9c1d130954ec6270944b0a0e65d429e445f88be5f82867d0cf073643d285fcb79170216d45c544378d4a1f0421b8251217d4ce6228808ca2f7153c99c84c6985b1d543b08c2ca2ab1cd42a0507da2aa41f489b95c92a0d30be3ab8c2e9e2b0a2478a5177a1da61cc8654275a14e432c1458f2e825704ac9d9426984d209d43484b658a7a00f49d84b5b96b60c5c5b24c2d8eba30b2579c031301914ee579853a980f0a0c1c845118a2264246035173a2f645dc8c9840922e545ee205917ab25f082c104801f00c20302262c10f0989094e06082530555538ea71827aa2f71014206917aa2ef101c20791768abb157403358a9824e2f745ce91f9174909667468259204561ce7978fa5001a429a78ac28f1e295bbe1b298a8a497089c925565b881626f22aac40b0aa9))) (q (ReplayFast.packedGroup 6 0xde408a8e4f0306227c45088a301ae493c467885309be0a6cc4c9465030a08441ff810701f925063b6874b09c21cda458c3df0bce1ee426d842f12825a2445888cb227a1982396c23f0ec607cc3964e4bb1aa392a735c4db0b6646f272fc7433272477241cc8391bf5396e08a98fa9cab5ea498c4c43819e12046a14add8a2a144c8854adba6b20af2566c7e329e2310a3ccc4232a666102392d16f209a059c7dd40a780d6029a2f7c7990e4a17ba056c3df0159238e56d88e315b62b742d885b915990a7e14f86fc9ca31a9c5f04e298bca1d142664e25a546688c0124e2186260b841784e1b8b72577a6ebc6a11bad385e20793269c270c347224e03ab5e37de67793af264537c62f698469bcf1d6ca54407d80fa1a426f1cfa71f563c6a6edc4e130ad375e11c8690987b58dc61e48e395ba238a6ead3c1056e35526e3c0e327ad36f608a921a8007000c8f74c978006325a3fac0030fe9091e00182469b5b000ca6546d980061b626d1c00324d936860018f149b2f000cae64abb80062aea6c4c0031dd1094e001825284d3000c1344437800610da6c2c0031f69360e0018fe88f1b000c3c64d7f800649d26bdc003233d35de0019a0c8f23000c3c844b1800612c26b9c0032ec51c5e00187169ae3000c7ea4085800602126b7c003254935b600195c48fab000c3ea4d698006638a14fc003053d359e0018f809abf000c77742678006099a6aec003276d355600194c284c7000c1314d4d8006500a03ac00300e9352e0018d4a9a93000cd044d2b80063552690c0031cdd0a1e00182869a3b000cc034c838006320a03fc00300fd341e00194849a07000c93e4d018006627a67fc003245133f6001989099f3000c9134cef80065e4a671c0032ea9338600197669967000cbac4c7b80065caa63bc0031ba931ce00196688543000c15042ab80060aaa61ec0032b7d14ce00185328f2f000c3cb44ed800613b2617c0032a75306e00191ba92a7000c4a94c118006479a292c0030a492f8600192308d23000c348473780061cda5e9c10129f12ef61b7989a971b18b418599fc96cf0ebc1f24b119bae1f32572c40d042a26f256bc67d0d0a1bda567c0030f7a1fb47e8490f921e52ba175c71505d52b0e0b48f98957b000c3de981c955304145a14a9ba6de686a4b5d8cd2b262d9a4afc78128d21e0a4a8c6a10df524aebf3896491c731cc2df8ace90631d0c3a08bb0902f1d6418980f728260c1a3edc3691c951f666838de68fa3496c00180e131551e8e1b28ac28e9b5dfc771877d0e9a3c140b581671db91d367a490588e8f0c4c093473391264fca236c46d20ed1cc67bf816102ce3d722f7c7990bde35a4b9d8f5e8e5721fccfc472582da35a238ec72131051b3e80182be814f1014053468998222ef2343c40d099119fe35f98b08cef434425743f7a3560fda0bac11302e916062c0895e8bf34b8437f45f3a71e3f7a137c7bf04dd17c63e095948bdf058495b40af85a602ba2f6c6a71af5117e3aa8c2e80ef01dc22f45a38ebe306a0ffc6cf03fd0c563ad83148ad71b244a844cd8ece510a236c02910610f36266909c86331f0494042eb8ec6238a14bc71f18f50a06200829684f70fec1e1426f8b420f32130c72915ad0206040900c83db1d3485640ad8b5e4f9a045c69d12d5000e38e86770d0e022c1df856b000607b40568147026205143ed92e908ea402a0f6c0030ad619dc38e82610ad6000c395808b077e1a1c34485f30be207b4076841f02620514012964d272a4c4a0f6c1ed00060bac392867f0cee1bdc37d930934962af44034261828e1f6a0f6c003015a022c0a281ed08b233e43778d0283db15ac04583bf0d0e19dc175872b0006051423a81472c5e11b41179a8b34d62c92056c0030ad6051c70d40a788a20354b67804fa68e1322001c2eb0bde029c01d803d218e000c5888a7e8007029c17585ed0bde632417580a7218e00f401c804f00b600ec02f856b01160efc3438e6b1a9a39441378107000611e426b964d088a32cc6e1400385d6431c01c8d4d006e34ac0b18107007636f42b58e6b007a645c027802d00ba022cb9e8d011966000c17d83231bed029e2b5808b077e168c0f682610e62029c2b59a110c5a1cac045873308b2338c13d962f015909ee2f985f10ad60094d088e5533b604ec24e80b719c233fc0b096c084c31cc405381ed19f21cca0f6c5f30be215ac39880a7004a6844316814f011e02b62f985ed03da1c742b586770fb617e4b4140a78e62022c2f985f1015a3624053802500d21e8c6808459011220bc45282eb0bda17bc0938c6118c62ebc9f78598815b0bac39580ad35161bbc6ed40ad8e561cc4175808b0d1217b433b85ef0be617c41408d891afe6a2c54d842308da5514202844f1ae25a14106822f1ade35cc6b68033004a01a40568ce334fa09ec9fe826106322ca2140c08b077e17bc2f985f1014e1d1cb108e5f089e009403487a31a020a04b4d83af11aa394426084152e691e8e0a78e248e8f0bac2f685ef3516108c2369685045e1d1c67c86890cee09ec17585ed0bde049c6308c63164a55cc5d74747829e58ea398c56b0e8e1e8c398814f1c351e8e2b586f51cd91cc62b5872b0e6239ac3d196092bd51e8e2b5808b077e64c440b47478e561cc4045856b1cd60bac1df867f0bda19dc09386fb2c4e) (q (ReplayFast.packedGroup 6 0x4e2c7ca953721ca043cbc84f81893a34aa7bfce0921d13dee7f890e92022159408c4f5d84ee5d6ca3393a29e57051c86a4f2981963c1c6994f2788425512792cab7038133361108ccc9de703440658e9d2a0a3c7a5a9c1531f65115609e815116a5111eb7c8dfb2d6201ac22384552422021a743d3510a9d39c6032820d07e20eb4b1c4ddda0aa07926ecc1331d39352e0a78fb2856f06cc0d8961b05620adc6174ae9b09201b4044c4532a3e022256ec56500da5102569c4010a2a4c9a282c49727b913962849326889b439c74e810f156e03440e0885715ba437442c935110aa4d342d68ddd1bb214147f88f15104e5834871844508b6113420c972f1e3e2e7cb3786c104764714465848908024afc99384e51f29141609d8ad31f2a041429b850521bd2b76203969a95a7043c55b8e9d01a2070442c9351257e437c42a934d08220ecc569850927ba593c23c952a95a7043c55b8e9d01a2070442c9351257e437c42b934510aa1c8c99391971a1a103c222800b21d63deca2c8086959f036406590e326563c7a55bc1bb2a5e3bcc4dec13b21a925d609c8e9c8a0b00d442f81bb027204ec74e802701a21414106982692731064695485f820e04047ca465199923eca133cddf01d2119420c89393296099c21c967d04d3053ca9e42679bbe03a42328419127209a4133846508320f5c00e8ddf01d224e4ca599f3028a41c2133cddf01d2119420c89391ade090c133906b19de11e4ca582550bea62bc3289a7921325d7442f934d25b23c7401c8f1f1f2a051409c90291fe2032cb39493980ea1a84bb7471fac5a4ebc67795048c8b08d4911460d89fa1414872415d8466044c1149099006611141198ff102ba08d4864810d019608bc8358029041a06ec3068e9d08b2437427e90e5193a141442a90df269a0ecc30f8e8708f254b2306c233046a6202282c40105025b944de8f9502b213962848104884b144c9934417882e3cac88884812215105e20b8f2508fe3c9a20bc48515a50f2656e911480ef01dc09083c905b60b6427243c980ee0484c2a8355285e555c9f599b50d4e0b6c99a83c9004a023ca87864f07a662b21e4d335079257dc21284230abe4e4c403953280ef66d4370824506aa1f0420b91c927d6555c78d81010d4e0c6416982db266a0b6473a8c83072e4c249988be109ca055c047917900ee57dc21285590abe501c2ee8ad92c0a2ad455b910f1e52121488c44e58d4e4fac39083552aae0914280815104fe543c32796d4882f66d41aa81290272105c27e84ff09de109412286a729264cd416c827f2e821054211855f0ab23cc4b6a99632ba213943628acf0ded13962ef88072a9e12bc7a18fe5190d109616c8e64882f040409c8131027a049409499b50dc209141aa8939288a324499a933112ea0e2436286a704fe2f84abb85050e3e1c9c27284e1255613d43068443099e109420b83b91ce110962678063095e18ac21287ef2ac62ba2282c131288a0e2412286a704fe55dc03286c517c232443e08d4b1a0e133c99786450a0a187c55e84ae8c8b141c38c874b1ce21bc43228ae9a0e6049cd1c8ae89ce354cc73087ef024e5f7c5744d4bafc239c428380230c0643124bac13d024a24e4169984692730b9cafb802507924cd2370c355048a24e495c822b12ea02642d3846f1efe3d7400f824506aa555c09086b30dc2340c95c87c11a96574449c81cf2b863e042f087f319c13e0604c85a708de04c427e850502023c349d8986b15bd3dfe1aa8f5d25721f04ae882451272073c7bf98470fda169c04c86f519c211ba7bfc35530dd1b8634186e10b4e50a2370c6e125713d76122835501325f8ca864f499336299c4918a76857b0e5c73a82bc92b3256476f83472d2d1b6e36d8d729e3704a4c324f198ab667f278bc9452bae1eaa78ac453104d2426484890726a23c1642a854f00a20702777d31d0b0d3b9607982fd01f13a067d48e811f591dee78c82fb1dc91486181877b0a413ba60898f78840f0b4c12087bd19de1da4401971b27065c7436286fd1aaa124cb6982070046007c9d9809908850ee640195b10d8a4e1c9c1971d0f7a12841fa83b90d22008cb2b46318a1a060a18dcd8106360e921eec3dd0c62535a12dc69d284e5e3c12d4ee380724e7a76ec4e10e9e3482739d79f26fa21da737c397239122c63b188b086b30d642254d61aeee16846b04e6d8eda3472727d207022a0d8c90b91bc9c2f0b7c39b87c12a9a5c545d2463f8e921db431f94150a4e1e92451c3d50b4e5012246c48d0bae30944518ccb260e049a451c2e506be2f743a1830d114651f43328b2bb27254fa451c30d0e865c9243ec7b910f912362eb99530bae172c2ea88a302b21d542468bb910a70d9426f448d8a1216b48fc8777064e62a460b9551085e61ec4b8891512e6233c35e8755062e550c2468852965318f473095d52dfd228e39f87770bae0c9cc544853a9aa385c3c0448d81960364246485196562ca4586850d1625137e171951707072224428429b87061d843a182e1061a0a6c3e3865d24f253044b8429b87061d844b1895d12d2224c8db88ad2956526c0b391fe830b0c343a184a307461974acc88a8830708fc97a9207114e227448a889305ca0d84c6d873b337a4d9c18a82cb0592665a03ed43300fa031207ec5b7085e1b0405092f3047e) (ReplayFast.packedGroup 6 0x44c065809d03120d740e4c1b51e5640a40ac9519193a43920c4c1591e5640a47188835108204cc7ca90db035643a479590291c624d340aec8551a6504ce08394ee80e7107c20d84152a0d010628995fa801300247f8813100e60c2c00498611fe100261fb8009088a01cc0ac81bb021a01044138e9c808306240394009826601cc030806502b23cac814810d00823a740ae90e9001248dc87188271e2a1144873850121b90026814806d1e3e002487184d708f23ca20aec0411d3a01cc7959029021a04cc030806502b2057487382b709ae3c54871415d9e5605740394041839201cc7959029021a04cc185820d00ca056415b95e521c60364629885b0c4e0104b7990dd0c3e4f7492393990a4e19049da8126856f40a423c8497094e438c78f8ef91e0e314a0e4c0731e5640a40868113026601940ac90e903923e542fc90e70aca0adc23584791e523c7ca8281a701764c4486d969d312d11ae5368a6f18ba083403295e518fa438c25e84bb2dc90adec788eee83933cac814811302660834030815901ea06c491b950521c60364b5f96030a12377486e413387ee01cc09981bb02bb0c2c0a99070826711ac74e80d1004e04cc039810d1fe2072486f820d00c201940ac90e7056e3c7c30690e309ae11e482394eb106a55040ae90ea856f11ac74e81331fe201b4039810d21be0adc7ca8e09073a43a40d690da856f01cc0dd830b056d1836629934f2ced17e60dd830b02aa41c2235c0730376062618598808267437c039830b08d63e5408481330312613474e4189827a01cc18590df08d63e540848133205217e48738035041a009c06884590c1a4372099cf9502b204cc0c4818b031a3a7478f926921d2121c28d918a88d701cc1858f2b2469072686f807306160724795846b246a3fc2235cf2b205201cc0868445061608342358f2b2052056441381c11d3a215442d934d11b2182c86e826721c659dcb4a8f1f035243a2305c03500560ff4b72446b9e5640a40658f1f056f069c68841c98392439c22290df00e605646ef8f95021211ac81485f91fe203cc30590e90a3638244138d4f001e3a7406c8cd921c611e415b460b80e60c2c2228f95021240a42fc8ff10c163c7c313c1ad1a21182e7ca80cb2d7e3e54106851521ca370c7d345f99f2a01cc18585f929f643a22fcd02900e6042418581590a3617e478f81a11a2117e60658d33232e25d2235c0731f2a042486f830b02b211ac78f85f91fe2062c0c6926921d2146c24380ff108620dcb588dd88bf311ac78f8f950392439c22290df00e60564079860b0332436c72e883f268a5be42fc460b9e3e01bc0398f9502123dfa235c0731f2a04240e490e721be0c2c0ac8197032a062487492691fe2146c07980ff107e212c23585f9828a3a72235cff100da3dea0e4c1c907ef3cac81441c983923a7422290df00e6083408680d107ee438c2308dc321b90fde068802721be00d41ff8c3b1fe250f486f95ff08fe3eaa0e4c44521be01cc233846b21c643747959029021a03641068dc280e70834030806502b24324917822d046a426483590eb03923cac8148f850bf201cc87183f721be18d4222860b08d643747f783af078a22ec459886f117e5554b38828308f2586caff460ba716438c06c906b0052426401996e5021e439427e84ff1fde5f443058627197118d687180d9046a17e4116906b00520184032922f213200cc106815121ce5b9408790e509fa13fc86e8fef0c165c821fbd0c91e5640a403990e301b208d47c285f9045a41ac014806100ca48bc84c8033041a05641fb92d110b6314a1fbc107021e3e54a9b90e480e7432411a8f850bf23cac814822d20d600a40308065245e4264019820d04ce43747f780732bca461c2228469336e355c364961b1e3e032c31a8ae107ee0eb428483c5252a22d487288190a5a041c7ca4635a1d6437c9c583af0c6a5dac1e24073a1923e141338f2b2052056403948af82723fc2039c479045a08d47f790dd0bf241ac014806100ca48bc84c803321d608349c486c72be201cc77995051fe23c7ca758835115e230c40e96710c76041c08790df0eee3e54b1f90e484cf579c36382668bf343ac20684090806438c86e90df2bce0ecc2fc4f85a1923cac8148e9d01a208b4835802900c201949179099006608d4875820d02b23f548728f8508123e9e27e90dc9f0b056410690c9046a0184032922f213200cc116906b00523cac8148e9d01a23e14b72902900aa041c0878f9521ca06ac66481a709fa43a47f881032a6e3c7c86e850921be4e2c7d384872b8e0f9a7c2cf2b20523a74068822d20d600a40308065245e42640e48033046a43ac106815921b63e1478f8fa91f2a06a40cd8ff100da3f548728fdf09fa43747d38829104a218c424975f28b2054c87396931ef53f7e20684090806438c86e90df09360ecc29696a89fab043c7e8c40f2dc93ea60ac820d00c201949178235045a41ac84c81c900523cac8148e9d21b63e1478f80d121d6041c17e8fa921ca52f442180ff1dca3ed62898ff11f57068c8744fa9820e436c74e80d1046a43ac0308065245e4264116820d20d600a401984fd21ba1024968881910862184772975f1fe204eca2c4fa79d3a01b406896292d2251640a990e69f0b034484c803321d601ac14a9679106a21acaaf81f705fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7263a5877715722a9455f830d05c2027409281290f8226544a0933d05ce06a433980ff15da58147228ae68353169c90140ff8ea200941e78fd8813b02749698aec813b2ae404e89950f8603fc1aa86e127d62b24b0282df00ee5e9c0ec869b0e861f344a5896281ff2ae45528abf061a031e1708e5e813b26542cf956909c628b4a27969f15922bb41aa869b0b1610ec33d8abf15a22bb455c8743132a02745568c11067e2bbc1ae86bd2b69027655c830d15da1d0cc6b8aa480e71c648a2405382b2363a020c0411e5a017418e4041807600e43bd8a0e801300241fb4013a61a5d1a004c009156e004c87280531d3a010487180730b1e114ca768ac880e701cc873404180823fc409e80411fe2004c872841f00a63a74068800910be2adc6ef81c110ae4d140808f95013a5be48cb8f1f0a1234acba895ed25364f8cb7a409da1ce014c74e801321ca11647d34053915e010602980d90196438c0208f1e80a7004c872800910be2adc0298f1f00de01cc87384fd21ba43540e0814f10ae5ffc74e4073802613e487240538026439427c804121c6004c872800910be2adc8738f151d3a13f4a8d90dd08f2101422795588083004c8728113156e00246ef841f275e3e0487484f921ce1624b604013a1aa004c004814f02a6113200bd55b29d5004e00480130a1243a428981051f29004e55b800915be004c22a8f950012040200ac8470e4623cc7824013a1d22adc00490e7137a0474b608ff08013005c00a8f1f0082438c795902900e63a740299345001243940098f951a4e111491b90df0a2a2aca020c07300a64d1400490e500263e5400a8f1f1e5640a40ac809d1fe236fcafd80410a121454874964921bd027600490e508163cac81480731d3a03440098f95002a3c7c0ac81a3084a43a2039c073002a3c7c00490e500263e5428990e9035a3cac6a5902880e701cc42388f300124394795902900263e540838159137a3fc4afd90e304ce4374203854e80e7004c7ca8f2b013a40a2029c0131f2a3cac814883f00a601cc04ecd47115d01ce41f807321b6004c7ca809d05fa42640298857001243947959029020e005478f81591bbe144c28a90e921be129cb0d82af056a031c62990e2818f30bc91b409d80124394795902900263e5408380151e3e05640998fb501fd01ce00490e500263e5400a8f1f1e5640a40d081ad1fe2495487440539e5640a474e80d110ae004c7ca81071615002600a8f1f0012014c99590e280a73cac81480d900263e5408380151e3e014c87481a3035a13f47928857268a352c6df4053802a3c7c795902900e63fc40d0805280e73cac81480131f2a041c0ac80731d3a209c2288fa680e7004c7ca80151e3e3cac814800901ba3c74932841b21be437428d96a5096a351a009c0151e3e3cac8148009034e06a48748073159e4cac871809d21ce004c06e8f1d24ca0fec20d90df21ba11fc1d7844f0982235c45b827a8027005478f81a921d2066c7f88f2b034e01cc81480092656438c04e90e70aca2b3c86d81591d3a3c542298ae900aa349c0098829104a20bc27e88b71092236c45290dd023613042cb83c50652120c23d8a8e813b2d4c8144073a1ca0274871840b00e63cac81481592c564c9a04ec073002a3c7c0d490e91e5640a401b800902b2038c03383fb0826437c287932680e7005478f81a921d23cac814810f03363fc40d380370012056406380d901a2019c8718e9d0826108420c815121be4374873850f075e159448492950b86111423c95052c36053caec979680a704ec7d94015802a005e4de8ff0802b005402986c11e5640a40e480731f2a044c04e81b106ba0a0c00481591bbe005c1c587f3063a43240f5884d108204cc0c4830d062642640ee8203174e074cd02874b03eb13bc39b41eb9e5640a40e480731f2a005402980f306ba01bc0658159022e002418e90c90d823cac814810702b232040eec13305ca0624933933f333d014e795902900e63e5408380cb02b2159a00bcf2b205207240398f95022602740d881eb01e60054141806f0196056400b85db08f253ac4198391109660ca00bcf2b205207240398f95022602740d885ad01e6041c1ae8015050601bc065802f001205642b192d722fa4974a92884d109e1b0442088630266014c3b390c903120c341889099040655dc0e3906b03ba00a427d88111bfe005c1ed8bb310f610b426e83c1076107ae089809d1e5601cc0d885d71f2a03cc0378159205214246a3883f1096045c19381c9180e0052039c113013a3cac814800902b200e40f5810f021a439486481030a1201cc033855b2c2d07ae0e481ab21d20d7400a81131e5640a4065815903d6439cb4f8d330aca215442b88491202046ca7e859531762f220f5cf2b2052056427c850121ca4374081840709c9072600a8f2b21b60a5484c96b51a2100567959029002a46847ca4015802a3cac8148e31039206ac87481eb2d6a43220f5d34d10aa3cac814810d1a65072679590291c624d3442a8113019602740e4418985f604ca00acf2b205238c400a9099269a215402990c905ee0bec08690db1f2a06ac69990e880a7002418e4015a132062479590291c6220d44358e3320d622dc004805300aa043c0fa90e5038e005427e81eb2dbe43720c4cf2b205238c40ac8835108204cc7ca934d10aa) (q (ReplayFast.packedGroup 6 0x58c2285c6bd066113ee3c694e089cb04a4cc344c58b922f4a25fc765283112ee63b98bc8967628c8ab4229af8e5ccc0b3815b1fed02c6a4f8423253a08a43b986cd3042138403384b301625682259d49f0ee61b34c108423253a08a492043a980f60e34c944253898a11ec10785d92e3a12c436887f7277e551c393875333be049c1299687189d094e0938253260625a41d494bb23863a1451e8a3b0c610ea682b94ba84a7049c1298b7d0a1a2db2129c73b188e4dd46258c41188a136cc168ba4841f0f6c03d41cd8c7a5ff203dc4b10bb2056436884790f7a1f740e68445086238f4b8e92bd271e132c3528c7b311a02dc25d880108f601ec1299a3300460754272835b0e8e426c878906d0066083c01484b3205612fc476876f21e613b41d444b3832a12cc13944bfa1e243dc81588ed097e43cc4699a01120e14242e244e5839a533425dc1cd0bb250ac25d4483b11a48341d4c5a72c810736cf583a90ee2614425881eb06be1764b8e81cd0906139490388a70e8e0e8a272c35f26c24dd4294448387524efcc2881eb0bb25c740e684b109060fbca4f86ef2a164652241c4832afe2e444888cd289072bfc4888b5087530ea425881eb06be0b942ec971d08f6073424183132afe13ec26e83a315fe22a48ec928e875312c40f585d9039a1b44c33838d01761d4c28581bb07520c4c24143a986be0b941d488ab1152224c8ec8303060203d40f881b90586044ca1241eb88f62c6c2ec84b108f607ac24184e5186e1cec18981cd3206635c26e896906ba22b41d581bb16da142e05d864a89cb07ac241873b09620c4c23d81cd2d8a61441ae84e516d6635c58944e5862613761d192af238507ae23d8c4e839b13140e68b4b039a1374262847b058a0b1c62785d92cca1d4cb8e84b105ca4d841af889d1126049c189830103e262fc5c441cd8bb25c7425884e503d6139416385d909ba11ecb8e82c50bb2599438c985909621b440938c4b06261cecc818963122a4d9c9f6862d16da312405d82bf0c42182412681cc89cb176426e96c5098a11ecb8e84fb09ca2c6a27dc85118b51396258835f05ca176426e96650ea65b141628483062624d439d850d33162be444880bb328a0ae226ec4c508f61764b8e84b106ba0e34272850b09ba214427d850d090513ee258876702b22c7c57a89a5134e0c4c39d91c305960b2427d44dd8a1613941c6835d08f61764b8e84b108f2137458f8b1715ea2c4c3ad83130e76470c3b8896311262454a4393670a8e18b42708b150a7e07cc58e44dd8a1613941c685d92e3a12c426e8c5b166a24d457c44dd8a1613941c6835d08f61764b8e84b10ee214a4bcd9375168a4c0cc608969186a163c8f184dd0b222c92294c2e515fa1ceccde998b0a8e22442708e4a8a1713941c6847b0bb212c434e82c716da4d8498189692cc247f227dc96312d22454456948726ce0c6c7e883a489cb0e3426284e5058e2e22272c4c51695137658c8b3d2d022cfa262c8010bb23c4c38c86a30fa512ee9c784310da21ef4cd887fd27124efc11994cf1ae662da258d9eb184612ec2ec87c32e3a11ec18f84b130ce0e3405d92bd0ea64c8c1ad812717da1ecc39d84c512c62454b058c0d173a46fc6f090f705c6142a262c73b284e470c58644b189622d8a25dc4b130a22d8a258c47b097630745f6836127ee2fdc34d84b0897711ec34a8bed06c212c6bc58b9c890717648fe447bab461ca41c5847b0242051c1a6447b87161764368987f0242040c0d9446bad6604d46f142478d4e1efc1238d8288ab10ec09185cf23591136a9c8790885b223ca5843f788765aea1edc5a730d90f3e3a584f9323668121e2d7472a921e921dcc6a50e96200cb8e87690f7a1774a2f84cb077212c21e0c23f11610ec63509390867f683c2c89878865b227c4b994f083f3100c30881f907c90ca681a8ff902c24482188c72906210ad62d4810100ee28540a389ab0d460ad48e985e125a61eec0a7987507260c7c5a18f39024e343c8399089093a12946bf8ea108a6409215bc101056d0c4699282b789c2512a15ac4e10b3a162c3dd874f2616172434182b50a120adc2948fcb028e04042ce858b06ae16742b187c3063e0e4c18893af168601da188c39300ee3ce47b28f63098a102c2ca88ff0a9d0ade92c8fcb0b3a13842c587bb08821d3c8f092d7261617241948683056a1a3c2b187371fd60adc17393f102021f3c28487bb028e0c42194d97502950c46d4a95e307264bb4c4b8abb16862ad48168ff51f323c8c08389fe856f13843dd874f0e6e16742e491e12e221a0c96b803d0a4e3faca0281d3248e187c31e8624856b4b5c8f084e10eda25042ad8da7280a04042a08feb248e5bac0e997ce855f1d54429427b9f5e056c81f42678eaa137a0e4da3d0f8d01de0e49307039216a43a7807731e62bba03bc12700ee2b148fc8abe8393072455c41eb824e1cecc1441c9957e2bb403b8ac505ca07240f5830d0e860b9459541eb8e8601dc56286650d361a541968ac915ce227444482f2839301dc1af8ac4813b02449bb4077839202744ca824506aa01dc0eec1393219072655c8aa5157e0724969812715da640c4b188891a2661dc57341c9954a2afc0e48adf0ece02740948ae309b62ae43db81130ce62bb43a181dd2af65fcc57341dd95da1d0c57191d11591) (ReplayFast.packedGroup 6 0x2862149c03d007600e49758a1883f71d544078c950d7a1ed4039803700820d7401e803b0072017402f83dd052618b432d91b10d8636d422384810816394c85b92eb042628444bc869503f5111e01e803b0072460c7e390b90a2a3502149c6bd0f6a00f401d803921ae658c53e8a8d0bca1a5443681fb1f8e58cc85c41fb806e010401e803b005a00e4067848108fa3f0c85b92eb238a042414981fa87bb1cec49087b500e600dc020803d007600b401c805d00be183c1ee86150cb63e3c08487bb12fa1dec3e79183019e587440d8829106a2194bd88073006e010401e9183019e00ec85b86ff0bce006c12a95af2eba276c81080a129a2111c76047cf8902184485c477b8ef6535a3ddc62f12921dee24091988d9b052c2e5835d256a25bc4078a9d270a2a422e5c14b00e6172c30bca9d0c2e189601e80370c4a010230bc3131431172e039958d0296172c54b873b0c2e0c4c50946178d7a00dc020803d1c86165431692dd0dfd172e0a58073006e010401e85cb0c2e1896a7985948c2f0d7495a896f101e052c039861713be56bc4df91dd17b1185e0398037007a3d0c02080a113360664829875d0d7a0d7430b9a152f19185e1d0875d06ba19948f281f3142d172e0a58073006e010401e805d064a36742cad113090244320a5c073007a00dc0a585899e8616220a5c7dd0d9a00f4674835d00e6016c01b805d00be052c33b99890c9a10ecceb8da70b2a172c4b7880f150e402c93d943714e5172e97787e30ebe29922caca49148a35e4521414b80e6052c2b6d9d7150d052e3ee814b0fa501ce2ca85ad00e61f0c31288070c2e0d742e5814b0f761dec54587d3007a00dccc49195084e29c43e79a190ad91f3e38684db0fc649ec62d47bb82964b6c3e9414b8f761684cf0814a8f7700f467485ad1b4e167c271814b33be06943dd45cb807a33a43e185ad0b1e1ff40a585cf0b96048ccf087bbad72109c33d835d0f662a2c53f8a3f14c229442f386b725de1a6c7c683df1cce25cc4b791c50c5a233c9fd848f0526276409682d31452283c8e089b68c2f01cc3e18625100e16543dd87cf0ffa185c54547fda0161b366d386cc8c2f016c0e2803d19d21ecc2d685cf0b96678453f8a3f14c229442f386b725de1a6c21483df12e625bc8e28617119e08e42478525052627623e7c59500e618943e188070f76016c0e285ad0f9e1ff4a1b94ad152a55ec52547fd807625944ae8875240e1ff451a8805138a65e4500966313c9201651a936114391ff600d805d262228040f389c519ea2a54bcf89e50fef092c29247cf807a33a43e7895d236e4bbcd108a128f9f50dc49d87cb0f921f3c32e87031f8228a23e9cda70bb51f3e00d805d2622079cc1d47bb807a1f0c4038ce90b5a2a2c53f875d0f7601dcc9d8113024263ec51447bb951616b401b803902b22d0c1b8814b0226163c2bd947314e1189603985950c4a016c2e881c50b9200f401b8b490fde00e440194f30f9e2d0c0948791824e2984514850d141d189640181270b2a01cc3c887bb0bae1fbca7986cb0b5a00ec01c873b141e3e2c18987d302424c44402862513a6635c4d746258c4a0d9c3fb89d70ffa2752402c6cb007600dca5b905d05711ff63d993c509b6239452289dd095235223fbc2df05c25efc4e347d3941e1f4c1728a288fa71cec3d9803b00720c4c7c587d3143e293ccdf8a4c8fa718941af8c4b1446308451047bb8fde53cc3dd87cf9336263c01d8039130e0c4c7c5862506be0d9c4c5856b13051eee02d81c5006e00e402e832520e6613c507479180e616542d685d325b61e365308775824e28fc9e38a708ce7266c4c693c7132518ae02e8323006e00e450b8747309d067e270819e80e719cc0398a868c4f016c01b803900ba017c0e2899d2d2e2d0a039c0730b29188653c8a2306f6275a292c03b006e1b241614473807a00e4394915480e7200435187770b5a00f400d803900ba017c2d499b50e9e63140a5835700e61b3435584e103da0d747c9814f0a0e584423983bf0cb64fec162852513ee188431789f48a4b1cfc18b83a31156229c44491b705e252cc5d441ed806e00e467b4073900216a40a598c506ae017400d99b503ce1a8c3dd8037007201cc0f699d915d618b436b8cf7003216b400e835d09fa13d429285d50b96067c22187530d2208e431389f7140227ac4f489a331c227b2313d9ef129a46dca59862714b1149600d852505d23382292c7770ee901ce3bb98c506ae16a40a5874f336a1eec01e803b003a00dc01c805f07ae33dc29286c30c5636d42b080728a4b0d7400e805f07ae16b401e803b006e14942839405283613642ed839108be66247bb8427058a1e344fb8a0113d627a463289a28f1b1ddc39f8317074622a445391d9051a46dc5668a348a4b1ddc00d805f0ac20ba4292477b9b4e177a339c673150d1b362d392db029667842ed46738b2a16b43518801100a2a7c50b9a2112de4764cda931f137e2f641ab8cbb145d18d696d898c8c4f67bc4a7894d23b246dca3e987b1469189601e803721f61204791462197b228044f389f506260dac4aa460d806e0e2c09091ca8c1303dc50745f999d22a622cac5890b2a27ca2cbd1f917b11656507803d006e0174186831d082d162601b803d095e29422b3c5e1253a177a294c03700722d0c7bc8ad91006))) (q (ReplayFast.packedGroup 6 0xec00c80391f9e463414a90bd0a3657b43c591a333ce01dc3fc84930dca364c3fa812e86575a5c7bc4295807a00e47f342938c7a658a09bc03d007600e48c890bb0a2a3e3a039c4a9164233f200ec073007a00dc00e829506b20de41ee8445026e5c7c9c192b305260cac2549989149a2954504850d143d0cae2d6832b0b9a176400c812f06fa19cc4c8437d806e00e477b432b9412274c1b98a1e852739a4394805d27061b2c02f86c520625294149413780b600f401b803900ba017c22386c73312226421d84a906560df43d78a79133e16447318ef7026e3d3a1bec05b00ba4c4416e432b806e00f42239989095210ec310832b146a273c35f8385131646546138a20865700dc01e8447331212a4c7385ad00b6017402f832b06ca0df44cf8a9f232a4f1c535444794b20dbc4e984a9164211f21eec379052a00741ee844714b228dc352836f13a612a423ecd0106ca287a223c03d006e4b6ccc48a4b09520dbc4e843dd86f2007403992b307ba00f401b92db3312176450384a9131a0dfc4e843dd852a29421bec037007a2964cc4843b14f24b6c52598e70b5a1b1c83383dc86f300740399165007a45841ff80370082033c01c8fbb052a0df41bc915b09fa459c28a810b22f50df606784c311a623549a693452ce65be480481391d750de6227845122da054475d4359852a007403999d7006e00f452b998909520d6452b8037007a662425489e1143200ec85980391f7600f402e8ef103e617e4191435993c20d9c50c4295803a01cc01e8037007201041ac829502f667d47e1429586fa172c01b8041007a0d6414a83791306111c36995af09522c8467e93830cee25fc4c3898b2afe266a1bcc03d006e01041ac85cb00ba0de49c183230b2a0bdc50743798b9600dc020803d06b20a547a184790bb60de409184a92d75111e02d805d00be267c4c184a9164234041b2898a86fb5c7c2e58037008200f41ac829506f212a45908d0115160d94514437993ca0dac4e54359a2ca12048b0432b86fa0de44f2429380b60174b1b852505b907ee2c88dbc83d3179443e414b8476424200ec073003a00f401b85ad0b11007603981fb06560074ceb8a56803b0cac039801d0526185a00ec0730b96052c19584470d960074ad78359014f2a644f081f31431007601e8073006e3d0c0a5832b088e1b1402d805d003a4ee435286fd05ba38bc1c6847d13390076039814b0656111c362906700b6017c02e970f003a0f5c00d81e900e6052c1958447014e1854ceb8a928c2b1854ceb89c08c2b421c01e80371e86016c02e8ec505ba38bc0ed838d08fa2612053c037008200f42408e7b014e45c2223c07333ae2a82195c1fb029601cc02d805d00be0cac2238a590c4a267a223c32b088e07ec03986c520ce294430a8635132e1d0469795af130e60a44bf4677807600dc162828b15b6260a31ac05b0c491856362906706ba00ec01b8615071256bc56d898b145626a4162847d0e82509c0dd92b08c2b172c01e8ce9006e010402d8615130618960e2847c8c2b0284bf6432b807a111c67481fb06ba01cc30a86c52e3a251c2e8838b071a419c1958a09143e274cbcd8a528657172c1958c4b140a07cc4e7432b94f6179434a9385065625945068e4713950cae1728695270a1d04bcd940d12c625744ea89d70656277230ac44703f6052c0398a590c2a1b24ad7838720ce271450e8a3516ae2a5230ac0730b9600f46749a988b9700dc020803d007642dc24090b8888f052c54581fb00e6111ca3f8df500ba017c36599090b96293430a8a548b9700f401b8f430ba24c242e5444780ba01cc02f86cb321207ec2238947261229442e5c07708fb00dc01e9053008200e47a3816309023f0a223c07303f6172c2238a55149e1cec23e8615931e282401c805d062603dc1918fa288fb0e2c50499bf143d111e03981fb0b96111c966847d07161e4223ec62d0d9611f47a48a9688fb1b2c316847d130e28344918a1288fb00dc020803d00ba0c8c23e45cb806e010401e805d14ce29341918a0b08fb0c4c2ca444780ba017c36599090d8a1ef43d980370082016c01e803b0032007401c8443088e299c5268c5b14b6299439d84290d361644626896512ba602447a82390ae2368c3488f8f0d4e05bc16e838d1321111e2238a3e88e703dc5034447803200742218a710d8a1b2c3de93c7278a4d5452a8a970e0a1d0447d86b91ba6375c54841fb829601cc01e803731ce1b1c96d99891132109c21d856d03f6111c2e9878c888f4b6c02d80370072017402f8a9f149629e439d93c70b2238bc6268a6b12ba175447a899f1dd215c20fdc073029615b401b803d331210ec33b92db0c9a07ec5258a7907bb2a546d38741278a29aa0fdd2db006e00f403986770c9a15b43e1998908761b1c44c98e70ba6679c80581fb0c6a26444c98573132d07ee71787c300e600dc01c8529027a36ca0a5c073029607ecceb8a8706ba4b6c01b803d0cee18b4cc4843b33ae1b1c44c87dd07ba52cc3aa873b12e225bc48a880f0efe1e042a384471472402ca7f921928f6316c08989ad08e64faccce4447a4f60c5c4f643dd94ee291c93d92ef0fc61d4c9b841fb80e6675c0fd429380e6675a0fdc14b00e600dc020835d007600e452892b512e625c44b789150b96189436681fb052612047e390b905f6) (q (ReplayFast.packedGroup 6 0xdc51489f3141e0dac0c282c519d24c8453f89d9318636c4673405f803227cc507829b00ed01063ae9a428073007402980190fba201c01c805d064a017c02089851316266c4c3836b32fa0bec0c2839706720b14039405f86ca017ca5a859680bf279c50b874305c6016e3aa977880830064020835d06d60dbc50287f71395010600c80370fba201c020805d064a00ec4f98a2920e6283c8529101030a0e1c14589d8807300dc01c815926263de2029c9f300b628a4969805b00a6017c0458a290132007400d824506aa4ae4a8686f307aa5762045c05300b6017c96d80190fba007400d8037007201740f3808b0252048498985e131421aac05389c1152626740ed8f10814f1d0cbd8895d236e01dca298a508117016c514405fa01604a4514405b822600641b2805b00be27cca5c930312ee4a7c53f87dd007a006c045829312b6650438787e714c5022e12082d300e71b249d3405f80b6014c2c786b080b7044c00c836500b64c0c4bb805f026e675c00c8365253e006c02e81e70fba007401686ef13ee2a5c4dd92772f46589202fc01906ca014c089803d006e2a1cc7d85ad136e142c0458a510d6a4f8c25b84312015016ea5c893d1345014e05381210246044c00c805314e228a46858a8680a7029c0908123022600640298a71145229841b2807280a7014c05381a5003a016c02f85d50e9e135c0f686ae826f26ac0a1844a814f029c02985ad022600643ee805b0076017402f81372d2e264c2b3899925de25bc90c928d133a15c41ab874f08561abc4c641378b5a044c00c857b0252262c1b298fb133a04dc98189772966367a09bd4b91309029e02d8159038a056402980190fba00dc01c80a70af604a41c98ede814f0564029811300b6017402f9697014e04dc02e805b02b200e401b805f12b21f0400c87dd003a17842498d711b6504de0ac85ad00321f7401d856714e229fc3ae947328762a1c21585ab147d029e1b8801880a7044c00c80370072029c0298f4d028604dc1b88039003200f40c1853d14c201cc53841838032060c2dc8a70830700e401b8f0d1e9a007400c87dd0b521bd440387a11ead014e02980a78262029a09bc01d00b6017c2d0857f3242135a053c077024228a409181132f920d74053801914e24c0c4bb88a1102600ec644977514c2294494e929f14fd029ebe4835d297227ca039c75f0add006600c8a8a805b00f401d86ef32c5006603981370d96007437a88011006006419180a703d600b41c68a0f0e8e067c3c88a311c722a62016c03d007600b401b82b90c9656f42358a6912f628845058a67030627520f5c019003a200c19180a700ba0c9440086f50fde283c01b803b05721d1c0cf83672185067e4f089cf13be14344ea40a78bae3b8a00cc8031002007437786f500b600ec00c803700be071405395ed30fa37d43f785d3211a0ae431384d70a524b940f540a79006067c3c880a6864757b42eb987c83d7261c4c1898b2f36265a039c073026d029e4008a8680e701cc365801d007a00ec01b803900ba1bd44008803063a07ac54c8a1913f6029c4f08a9d17ca0b848498f87213e0d9c39f8da92faa24c426c85190fde1fb4b848a6883d7200c00e86ef0dea1ef402d805f03d64ae4122985509ae36b40e2987d064507ae02e831d100620040398327003a016c02f832b09ae07ac0e2835906f2283a1acc385130d0cae401801d0dde016c01e8039065616b4c3e853d0c1a0714191c32300ed0cae4018073065606ec1ac8a0f06fa0e164c18985156a346c4bf437d80ba0c744018379806e00e431589f3061e613a1acc03700720484c34432b803a132c02e831d1006200437a80730d96283c01d803713e61d0c170835913762684195874703e634242d290a286b3509c4b2924f14fe51d44ec432b936226ec4d089af0e8e4c02191c05d064600dc01c874d0c5501ce1c4807285f700ec01c8fb1052b42ac17d90f8852700f401d8292833f1dc40cf414db3c2366a09bc01d00b6017c545829517c60534365801d277e017402f99d70656158432d8a6114fe632409b432b899600f401b8b49277e4a6c2d68a61150e29c451f857314f5053600e93bf052a0534af684f71b19053601e80371692007426599d7277e0d640a685ad14c21dd4543414d803a0a5401e803709961a84ceb832b0d961bcc00482530da21ef4c90973f06fa0e1438b814d1cf226da0a6c037007205341bc438584f20554b0a437d803a1bcc00d805d02a2054cc8681e686570d643658253099600f401b8b49277e016c01c832b0b5a07141bccf0d00ed0d663b493a486571b2c01e803b00720cac7c78a8706b2316c239898c86b3298433980f7141a4f1c50b432b94ea291454c8a65278e2a5a14ac56d006e010402d803900ba017c14a93bf1bea1dc45288e69128e01dc05089d90712071419542958d9629fc00e84b9007a00e4530829514a20f7c7e183590a8e61f47638a710ba2182403b4359807a29843658a7f052a29441ef80391f8600ec85b805b003a017c26b86a50d8a1d8c3de8037008212e48c48513231e0d6431686f31cae184c004891d084e10bc14591d90db229c44ec82410ba256ac4db8077141e51bc51443598d9629fc09b86cb25ca63243b493e8852b007401e8037169229c414a92db26b90a5601e803716921b4453086cb14fe) (ReplayFast.packedGroup 6 0x10423a6c221005210463a68102817b4cc46f080bd1c2a106c1ee8073044a388c854822b1b56365408180558052179c2f280550e9a078446340bd81d64cc46f08e11008e17ac2f3840b08225c6401b8dab041a08cc11580331c46365431b8029124a24b4486805910ce34ec06781f719da34541418071031e02f2208c40b0bd2179c20e84111c46383431b8925117e0f94bb285092d9a387a3bdc159264d1de620c80ef19e518de2f385e50efa088420786368eeb17a42f283c6844b0894039474d8a5a383401a804700aa100cb73411181b2035c7088dc5044a112a02ac5e90bce14242968e0d08060f92023c0471aea041c69e810f1c2a01542f485e70bca040ca9b850909fa3834b6c8e06808f04c402680550bd2356c0238de10222042470a8d3d24ae04040818e1f02b2063c284852d1a2a383400bc487002d011e6ad804d008e00fc2f585e90292051470c8ced00da1dd469e810b01e61d3470a4775828a33b40808de902b2063c7008d1526623f146e28d9504ae29023a6c809104a5a44370c4fd1c0d1b6603686cd828a33b2365c06f0d6b04c46ad46b1a25a3e940be8f2e8d5f4bfc0bbc6af02ee05cc76b46af9dda05f47af46a386e20da4612453f89c214fc2a2855907e518ae31599028ce30764a0e42eb8ce203dc2de83df05d519dea02924724fd19cea29924d294d022603680d50111194e1b2823d31d1193e3688d0285470a8cbe7464b813265e4921863e8a87132c36386a50a864e22148c121052118fe1698241322517362d99a36898b0d54bd344bd816a0b0a245c7610ef10f3e2dc8076862b19344a842b5862a0ad44008c4e862b2fb418a873b098a31146268963111238845d24315a3fa0f3c620985100ee1dc43e182b5088a16b42e985c9187e311474283151006049a18ac69b0e764f24ad289630e1a245418a99050f050c5639d93c912ba23d4d238963122a224c4b288cf0d36569438a870d188213845128a2717da10a4189836926ce122c1808315097a2b921e7c3cf024e1314622864b278e16bc1d48c3e879f200c15a43c586d203dc3ed8715102d0ad615a87692e3601dc1e293bf18821b4c15a93d5078a173462283cf17da31247148ba48a630df426880b31b4a489456d43cf86560ad21e2c4c5056a0f1462586d30ed21fe4b8d93d50ed21ef422285dd0c7e1d2c2ad831192820f3c18843c58da60ad49ea87690ff25c6c3de860f0c9e0f142ee84e11a46156c99285310a810f161e286d325863102327c74b05690f1615a87692e361d2c284860f0ed204141e28c3f07be3f0c03b80f717d90ad615a99d7189d0ad63e184c5188a049c3278c4f187e1ceccee82b48c9f049c6278c4507520ad4325c73b337601da15acc41279a48b4c28864b189e0ad488d8edc8c97049c34d87c30da6111439d8c4130a248b43b893bf279a1fe42d6835d1d0a289c5128bed188a641403b8c3f27921d6c21595a509c225944b1895d0e2a233c449891511ea0c0418a9367290e691c10a840f2c26122ea4387db0a8e03d40b7854107b2122a262c4c50c96313c32787eb0fde1ef43a784e30e6e2e1ca3f86d32b4e0ba4af1824925d9193e2cf874f0fae04ec92c464ba352313a262c4c5024e2e9439d8bed2386258c4448e2085ff1ae4c04823905fd131634d947f098a310403b8ba50e861f1c4b1889329622fb231ac73b2b3a509a315c87f2845189e2da8c568c4b048412283188c43038c6b34617822a0b8c79f95b6840f4e0c353838f1eaa196432182068c2b4d642c099068c271b14728460da9624dec8e143ef8e861a6cbc640b187de02c2304ce9b204e034c74746078816103c8c042478d0a19f40718c1a80330064123445580321152049c019012517e600c86e0835300640d440ff803203fa2f6c0191e35172e00c8e548b57006498c45a5803238922cbc0191be1165600c8b928b1300649154581803257f2095c0190255157600c855c8aff0064a28457b8032194a2b9c01920c115c600c90448adf0064327456d803216022b3c01910b914a600c92028a4b00645f840118032004228cc0192079137e00c8d6889b300649a444c380324cd225bc0191fd50ef600c83bc89530064a24447d8032471a18cc019063102ae00c80aa852f006414b4473803217b2235c0191a3d112e00c8e64888f006469443dd803226e21ddc01933e50e1600c96bc86fb0064ab1437980325dea1acc019126d0d5e00c944e8657006430343238032674a17dc0191a0d0a4e00c97d884df0064bd641ed80325eba0f5c0192ee1079e00c826e834b0064909419f803250c20c1c019251104de00c92d8814f0064a63408b80320eea039c0191ced019e00c893e80bf00648d7405d803247b2029c01925c5010600c92a2807b0064943403b80324aaa012c019004900de00c8066805b05ec7b4401d82ce3bfa00dc6c50d21006600c801b006e66d402e81e7063a1d3c00e803d00761a8cceb931f005a1bbc1ab8c4b2dfe28144f489a920ca28aa00cc01b006e66d402e81e70e9e16a40298019003a675c4d5802d0dde30b4b7f805f23f2279c02084de80bf006c02e81e7063a00f401d8a1717b226fc54b90651521010600c835d06d60d948fb8a0480730ad48ba4037950e006401c8073006e27cc3a194b505c6010450940378072006401b805e80e700f46744037807a)))) (q (q (ReplayFast.packedGroup 6 0x12c0228ced028a35d402c84fd1c2a2bcc28480558a26145470f85051c19005e00b8e15001a1b8200bce1100aa35d406681890816011c00b8af0819b033402a8d75000234f40888d1502de1ad2066c0551aea000469e80cd01e61ad2066c0551aea033468a8111039604c436c8d5a8223000469e85130222387a0e5c0011a7a00c42f585e91a1a20fc0c4880a819b384402a8d750d9603340c4c0270d990336067800d1c0e000469e8031008e17ac2f4880b019a20fc23c848101f6383428493dc819b17ac2f493da80ab38440008d3d00aa056c0b181671ab6345470f813d1c3204e467680cd0223003470380011a7a142428a96491c1903360008d3d02ca38040ad8d5b02c634546488dc502ce036420580470e16199c3368705004e114c0e583a111b6232447984c10d0e02f42aa848f0f022454466405580aa384205ec5e90bce14541f2405581b2102c02a80770376151c0068e07000234f428093270a1214540088e0d0bb24f7202ac0d90816000469e84251c3d00360068e150bca17a402a93c28147597425a81ea80b3000402c8d3c801b01542f485e5001a388c20483c6801b01542f485e5078e17ac2f28057080a0ff47088e0d034a37140068d75014603b443496a110c236540ef82570d9900360008d3d001a01660ad816302ce356c68a97511c3d00360d28dc5001a3454aee841a801b06946e28423000234f402c83852a8a37840068daa80b317ac2f380e919da01646d5828b107207da02cc4d12ea6008cb6b4055800234f445d88b310de4d3402a8d7500b20fec02b840508120ff47088e231c1a02f46e280cd01c603a468a8ced02c637ecb588283051611e47668daa819b000469e85eb0bce0e14aa28de126d236aa05ec0590812388c20281a51c21016602a8d7511661c8c45e802b000234f40668e150396016406b80d9022207846e28e111b56356c2ca81891bc1016601588bd019a38540008d3d0062011c02c820d017a371410e821f1bc254d471140bd800234f40188047117a00ac02c820d019a385445a844b1c2202f468a8e490846388c5f4821b1b5636541529576817b033470a88b7105222cc45f802b07c6383405e80e7169e33b21f1c5e90bce12041f141cb800234f4018804702b6058c0b28d5b1a2a38046488dc501ae0164108821f042e36ac7118d9503960acca0041eb8a2a2d620f0c0d1027233b2066c02b116622f402a8d75019a356c02a8d75116e240c45a88eb10ae000469e80470cda197c388813d0272386467684591b5e16642c987b1340e5982066c723000234f401880470bd617a46a3815b01e6495428485151012387c706806900de01b468a8ced094e0374a8d80c1035a38047728dab054a48946e28e2301ae087c02c40bd917a22ec0008d3d0062011c2f385e5082a49941068059019e036c68a8dc520925c640f5822b1c4636ac6f081e11b29028e0008d3d0bce101420483fd1c22388c70680ed1e4e1604b508dab1bc2440c6ca4055916600ac00bc0011a7a00c42f585e9028a04c46768d5b00da03cc4044001808e17a42f280011c0e040c28480171c1a54dc70a840711720f1a00bc0550202063c68a81030a1205640518e1f2d96356c0008e070bd20ff400b80c90d99028e02a80011c0e179c0c99703020a596470685091c2a10045b388c10ee901560008e070146385420385e90bce1794081850900aa5b647064055820635d405e80d701b23714708841300a902f608185090002381c0518e15080e04043bd8d748147040c0008e070bd2179c2f285090a5a38341fe96d8805f032c29a4001820202f46e280012d9606740174001817a37140008e1f032606ac017c0a31ae900060008e1109fa38542058159017a3714023802f0322063c7008d15051e033491f402f9ab6000470884fd1c2a102c0ac80bd1b8a036c0238d75005e069c68a848500de0294066c103106a1424743402f81463712000c00109fa3852000c41908e200bc0008100805f009c67680e9006d00060008e23017a371410f815908e203346ba80d7083200dc0718d15005e3f52000c0cd1aea02f46e28cdb092200046d581d11c1a118c24c821d042e37846ca81cb0c06186c6a6810288c700a42318d95004654c224cc03501ae011c2f485e7101a22fc1f2850f1c3e06ac05144638052009c6ca96d119d907461d9849908c60742000c211000112460ac80bd1b8a03346ba80d7008e336c02b84011c1a0ecc24c846303a236ac31b88671b810746b6b861d03a2124434846378bd6179c31b4471817a37140668d75020211c47118235083518de0fb8289051638040d38d1488e3083420780011b56089c20dc3a11bc100060ac80d7008e000468a81a701470e7c7004001806617ac2f3828b03ee219c435880d106a000405140cd88324cb407681012d96356c10680bd1b8a17ac2f38191031e380468a80cd051e11c441a886b118607dc6d5822725be378431b8e22817b02f4081413784621de205ec0bd0832015628480ef008e07ac0d280372e323784711820d045636ac6ca80551c2a1df4207890f0c6d02f605e8137020614246ba8e111c2a102c06c84118ef6040209bc0bd1aea4cc46f08e11083610447118233209204dc68a80e719da040c2f485090a5614b470f8e0d2cf620ecb61441181b208843a68d95045600dc0738ced004e) (q (ReplayFast.packedGroup 6 0x410c0028fb1002a142428d851d0a2e44fc02480d901960112024d153000a3ec48ab8167020e070442a88570e464d1402481391d6e5a6cb48800f2e25012642b890110aa21248a980051f62455c0b380011ffe161c2b294fd179232bc08d84572b75005682180051f620124b5f801500e304e47ff404981b2034406591471d6e3cdc06e81d1088a11e424d9667227d01168a38f370936074200ad153000a3ec48218167020e3adc6d78459232d003e0028fb109fa44e42049159244a5e0c14a400b800a61ac8a6904322ae00147d88167020e064400a91471a1a351c0058fff027a04e48a98eb71b5e034442b9197264e4d142228459081e0114043913922b259f43799458800b040c0079139000a451c0c991570092410c086914d021e03640f08509011a113c8a98071080e050499381611ffd0016086914d0092410c08785090326455c0079139080e153c9a88859000a44fc05492371a663cda054c0710326455c0249043021a45340878509001e44e4203854f11d62404222846722a604e4a7e8ffe80e30124821810d229a043c284800f2272101c2a788e9269a23ac002913f03c23adc068969b22a64ce48a380710b4e48da038c1e10092064c79b84b32d61003e002913f0a720124821810d229a14240f0800f088a01c48a3846508c2055c05481370ca102a6d02812731f206948384071821e0364046400f800a44fc1d98049208604348a6810f0a120784716861f0ea214cc054914701b2102c046854f11d2003c08880712a0a00942d586ad05ce0aac066967e82233adc229850122a502a6002913f0766187c3a88049208604348a6810f0326455c91b8f3702ba003e0c991570092410c25980771e6e032c002913f0a7214240f0934d120e53ac05485c51ffe0a0c3ee819d02563f72002c049208604348a6810f032614240f083d90802153c47488eb117e4d1467583e12272003c0f591470222001448f81268223410c2228465259e3ada002c1eb228e1424086914d080207840249043021e153c47488bf07c20eb4675913907ce23bc0fb800501ae034406590d51d6e044479b41f7841a18cc3bc9159001259f410b907e83d714240f0810d229a10040249043021e153c47788d901b2131a086c50903c214b489f810d228e13e427e91532d8e44e2086c049208604340f580d701a2032c0e890d51d6e3cdc2658110821b156c0249043021a66320f5c52d227e14240fb815903c2012482181eb0382454c42a84f7117e33ac89c41f78092410c0c9915700ee05b40b0913119923ffa0f5c15903c20124821819322ae070442a885b269a241c2e185651ffe06740cd91311e6e350c0548403051e45640d290d483c311e40c99157020207ac27c9153020614b40f0913f1e6e11fc0d3819b228e44c43fd8fff2d3e65c42b28573182e31141bb8cb083d70124821914d021e04040ac8479020614240c8914703a207049938859081e4d448ac854d034a1ddca70907083a338b406b80d10196435475b8f3701ba586c22e84690541064606c818788164c9a024c19322ae061c8a38049090a0742024c1311ffe01248a68187228e102c0a4814522a63adc22980d530325b220c3c1492626061c7ff819322ae454c2b28103023a064460b91310ff632c41bb8381188a5f6c5c041d198aa3cda024c1eb083e4cb407696cb1ffe040c297852d0326455c08081910292454c08e8565009244c489f90f903a20f74b8c862922b242ac17b8611183107aeb658fff020614b489f85090326455c8a383ff08fe04040ac818f1e6e588c621913912165bdc27b915283c3064c8ab848703c1072e0a28eb68327072c0c9810083c354dc89f41cb8396040a039d0f9043201cc83f41df905222dcb7841cba086072c284852b229a14dc89f84010821072e06c80d10196451c75b939d1e6d012e06e8eb7004e126c89f849d22ae146c24f80311c5a03cc0b980fb1086072c87c804b1af600240e880d32262333431086e522b1012e23c849b227e12748ab851b01e605cc07d8843118a33ac89c884510de065405d913105f2074437991590442100c0fc83e107ce42ac1d6860f239a012a0e8c39b0011072e2c0806722b2002410f8f0a8313042401b90f9009308b402440dd828a0444a8280dd00e206240608009093e652caee96dc831306243539504831354141208e2d18e63d5406e993282235414716826504e231cc066c2d32c3502f60a0915280e743e41098221215666148ac40599c5a035406491471e6e01560cb8f8080971864af94049a0fe089c855823522b2019403380090052083409881451ffe3adca2c80d319aa20a4431975f227201247d884fd2ec24532024cde922620a24080926b031e3cda023c14922a501162008407227e0ecc89c401783360402006c22b00e500060068e0709fa38540248017001a381c0008d3d008e336c2f3805519da01146ba805901a2012c99381c11c1a103c42a8859232e0ecc71181d110ce4d44222967d1b5615346ca91030eee53846f0404580aa33b435a8049008a003470380170832000469e803119b617ac2f480f300da202c41f8d0d02b205cc0b78e1f1f02345202ac049000234f409c8d5b00a205146ba40498a120122028d6bf00a2354a025c401064202f2024c017001a381c00080551a79011600b800d1c0e000469e80270092) (ReplayFast.packedGroup 6 0x3e3b6939680170ffc62140058016015c0058013228e03b4b5780051f6203cc00a8045001e44e2022c013228e01140028fb109fa4534686965d30d6141489f400f8016051475b806d004e05248a98015000a3ec40798013228e03b4022803108b2011c4148825109204642b291570096453420f803700b206241068dc301f2003c40e404b8026451c00581451d6e05248a9845901da01140028fb10062042cb2e8407227e104c24b803700b239c2023c4590026451c022800b000a3ec4b4896f9009a034c79b80f901f64354023914d30d659740cb8d31227d011e0099147001600147d8841f0b2a089414a40158026451c005883f268a212c00a914d083e13f427c913922a6051475b806d009e5a4200ac00b008e20fc42580051f62042c00a8f37009644e4203884711e622d40798013228e0154210841322b244fc28a80a31a7e18bc2a94055907e212c0028fb10216005479b804b2272101c01588430016004c8a380ed006200dc02a820d25a10156425800b0396013e0028fb101e601b402c81190aca455a025c0051f6203cc0099147001638b420c81451d6e01b402591530232159402a91568097004c8a38419001603b40028fb108c2012c26b40158016005406481ca802b01bc0028fb10216210c41b883f01e6002c009914701da00c4b218283002a43540d29159297a41fc11580370832104c89c913f00560ebc051980d1016183c85581c7040900560028fb1021620dc0058013228e03b4b3a90ab1e4e4564207821f0bee072a009c00b029201c479b80cf00d63ffc0028fb122a6004c8ab8565090a4972009d15300e23cdc067806b1ffe01bc02780051f6213f489c8013002a3adcb48951d22f9004e00580711e6e01ac7ff80051f62158c00995610395004e005804f00e23cdc0228479090217742ed913f0332004a038c04f000a3ec40358fff01e612e4005814922a601c40cb814509fa3adc89c846f00da5b3c412884900e604642b1966d2c0901ce00580051f6205c4720913080e3454c0028fb100d63ffc079800b22ae05cc2b2814501123ada027c00b02924534205806b1ffe454c00a8eb708a6035402796c8809305bca934045801604c40028fb11ffe03cc038804922721424005807302b20112039d14d080e001441e8fb080e3012489c800b09f215648a980710a4e44fc09881451ffe3adc036845900b2077cb4840718016015c8ab84f922a6012489c8509001600147d881451d6e116403680f302e61594415404989fa002c0e580050092455c8a6850900163ec40988fff008e05cc56e4049a29a0124284800b000a3ec403b818d0baa3ffc69a83fb081e10041bc9159227e191c923406b8262002a024c00b0092015e0988ffe8093056400580051f6201160b796b71e6d00560a2800ba086002c054807100ae142400a9147008a44e427e81872299011600a914700ae410c00580a90092453427c852722a644fc22783af0089005602b85092086002c0548015000a3ec4083803101d201cc89c802b009201ac8a68559006e0834406872302723e22039c05700e2005400595e70baa01da035c40707fa4534293913e80af01ac8a684f922a613f489c80712086002c0548015000a3ec408381c110ae216c45a88d900e6083402b808d227e34dc8a380e9083e00da046c057041a49940749147089e1322039d04300e200147d88107001602a40e088550e46005409c8fff026601ac8a684fd227200ac018860b2dca003e007913e80d701c4821800b015200542a3804922721404008806b00ee01cc2ec840b2bce451a038c015208600147d8815b00e101ce0028fb100ee2bcc2ec851527ba44fa035c04922720054039808d22b202ac074806a811b087c10d8215011a4352035c049227201cc1068501002a001420e80ab2106039cc12800900ee085c83f8139261e03c43024049a086002c0548015000a3ec408383bf080e012486a80e700d6029487c80cd0c8a0eec89f91470a2a0ebc6a99723017a3ffa066d1590436085483f8f31215502a606c80cb228e3cdc24e81d0814b005410c8213011b41fc855826d2ba9012682180d700d6087402490f880d7005400580051f62410c08380312c8a216c0158281038244fc0ac8d053049012610896b52155005600a813d002a140489c8eb7009211448a384f9229a101c28184f32086034400580051f62041c7ff80f302b634d403681c10a1214542cf8855227e2124bb484970826045cab783f1064e4882024c0151d6e00147d89043020e04f4c1a8ffe802b410c75b80d1001616b40028fb1020e454c035914d02ae00540e0807710ae068c9a28f372df6012200ad04301a2009c00580051f62041c0188165304a44c4ba88c91228e0024229840b074243e400a913909ea02348ac821f0e361a1a046d04301a2009c0028fb1020e00c471684fb29c20d14af187772156084440f401588a60344b4d801480d73adc8a984fd2272116482180d1001600147d8810702ae01ac0e0807710ae068c9a296f91e6d01ae0028fb12086041c0b2982522625d4464891470012001c1d0821f21f25e0c8ac4049800a3ec482181071c56000479b9825247a01ac0e0885510ae4d349a280a52df2021c21486c108b608ec41088d115a61222022c405078622d400ac8d50991002e00584fd227213e4b3684ef22ae))) (q (ReplayFast.packedGroup 6 0x93c0718655072e3b0c67a826d004a13ac6b682df06923b6c5558aaf1546391455841d58dd21efc36e83f10d22270c3ca8e6d03aa5a3c1fa82e909ae0d248f043f583aa139ca2682e887e3270c21d84352d1e135a1f3c5db268202221f2c159020217ba1f1c14526126432064c0c90a7a316a1f0c105259617ba1e9c2e30f6625c44b78943101e66921e6d24f03e237fa02bc4db0d8216bc02b87050e262c42005c00b2aba5d12102c6bd34265eea04bc74716b5012636486a5049611ac68080490dee11bc37e95af012e0814cd0803d03ae15bcac340498d4a1b241258cf908d61f04b208283088a30bc1e68387071218842f098a107a60cec024810115b23b2ca938f5280930cecb2098a10bc213542229a1d1d963d4c7e98049201d0f4e1258351020204c41418ecb1ea63c34a9343cd84961b243e08c2f09a61a9467c846b2c8211141a993e505221f04141984b1a564accc5081351d963d4c6dd952681d300e407441fd8d9213640fe43c98072332c01c85bf193d0f1e83b90cb04ae3aaa1e1c93b16490eee62d8b2315ee2c9c5868ea516590ee635286c727120f342a143af861a5c9497a43adaba64a3a1cdc1db0e8a3d121c1cbff064317941904377a3d61f8a01cc5a9135600e2190c767064100e62d481270072474c96998a8865f43341cf903a82971a7c0a543218e8a1c0200ac0151ba900268b79063073e0022181d6990e6d06be0d98589035d094e8008253073a0e84865427f84fe30da17bcbdd0b7e2f02167c8070ee263920f5c34103d60d4a166d3991e96348a0c1c35731fe04a42bc818281f3166c07c426782465aea05ac0b52e590986130862284330ddcbc091db125100e6cf5873f059a1d5418b803905c60d94ac7888505e100e6cda803925a608641664039a5a6099c1668039327e0b3c3a78bed329a6884354988a80730b34c758b6d04ce00e41818bed2f0a0b841b5844718960bdc94f4303859a2fb41709a2105ef0e0c4b842cf859a63ac5b6831704ce00e4622891318960bdc22389f9059e2fb217bc2cd04ce31145f6989d059f337c68942cda5a6655a157c877197d099e01c92d3333267a4091930b0b5a0abcaf7831700724b4ccda81590e7e099c5138c51144a2c6c62087550d7a61ec17b94d512ee0b3c166854b0a9222b4b7283a484cf4b4c1339956855f32341578c3e80730c0cc6299eb027600e2181d2d333d60c846588c450606099a190d9eb00ee0c841cd8c5105c60d8c08a832f2f4222740ec891524ee2bac3168cc50eae67ba1cdc321062e01dc39f87552f7a25c4444891533de18b493b834b83b20bd2190c07706421d549dd97bd189225c444499b51636344c5f64321b3d601dc65f8c5106c65e8ccdc416382c63dc477d817b20590c461b1948884e31edc138429f8d920a7a0bccd7b278205e4b70411f9d463a9c88240b5ab66561ca89409d823e02d404e430386e21e8a17bd3290fc502b63b180ac85571d6426d98010b990a86878848121dd0a5614a924520c50a560bf816d1f050a4e0d891fb19650a2e98a83f485131cec172835f06261d6c28699bd33162244454894f06060e941d1936701ae087c2078af2850343dc3f790ec84ff0ad45b6427185ca0dd413842759b6e22446f3427189b625842e684db2ff509b65e1827482eb5fe4554402d82ea1abc0168ef484d71b4c93842658e7e1edc26d95e88193032488a8fa10a1e3e6a129d00121da0e7c86042479eb63fd4618902c82c75c5c0b18ac2846b521c4ab8e3a845f5ad4819422181e6397209ec13b0279059e0b38e7c843b08745a641798d9205e210ec12704332c3c8fc8b1a84271a04cad421196da53145c5420586a604fc1a541fba8520264b0a41f98ee21ef4b8e93831006156c9d2874b062107de36b86e30d21038e3e093af01c6340406141eb84a200920f0c803202d077e2ed9969270507463478251049e0ef20e5c22b299d071e077959083470df437f402b834600a401381cb1d2e00ac75f81c7211613f43d68d448347071c01381cb00523a5c0d1826b0009071e0e381cb829e00120e3c029004e3f1474b41a3804e00240d18ea9034a0e8474841a5828e00120d1c009029e0514b6e419d8e961da40808cd10772169c9df86768327130cbdb419189c2348201cc59d00725a7a0bcc24d1aba338c15f417782ee05fc0c081791d9d0636ae88ac08313090413e86791eb905ce0a28172830f04a414941858242055a0b9c2453219057611787c1089904f609e8010826f1d2c39b84ef0f5504cec63944480371ef400d412b8d4e09fa001c12933aa000a08ccc5b18b231c45fe8b751d4a31ba088c75f09b6507c4ae87cb0cba198cbdc410da4c61dbc12940fb820a3e8a07cc4350af503c6386948281d30d6c00240c381861b1c60d40e78d3610ac0fd40dd8e42545206ac3550c49033e39093f4819b1d84c7640c981ea0f2205ec37f0e5902c61938bee80b31d8402c405581320152055c72f09bd013e255804e80971d44025402f82c200ba054c73d240902961b5818481471004303408d8162566a044c27720f901ce13b942c80e3090ca71406b8f72562202cc3773009015e3db926080ab169c28c404f81c2357a026c55f006d012e1e9856f3229011e38e87210e520f743d3404582fe060476a4015893e35541238c728027201cc7287710205) (q (ReplayFast.packedGroup 6 0x4e009919b0a364612009cfbf28a9001e00381a5058213e4039801309fa0394076879d0f26037c0758061028e5d34c8a971d25aa07bc1f34073834a001c27c82c11006070c0989174802704c4b4f400d8d8a064a003c083038a051c0068561220e0c9400381fd021a17640099407075212c41048272800f13f40418147001a158420a910709de13fc0a281492ad6503caf681c5322a01cc1928007002641cc08f90ef1f2e43dc28d8c5a800f11343de832502b25b340cb87eb2142001c04481090232113c757411988a611648994109975e0c5c0934089823e3c8474f82a12a4501ce006940f0106051caf681312a662b5cb5d834f2ade006c35380e8800f3e747d6913522863acc87a8109000d015622b8400801b069440181a50f3a1e843c3804d0abe05140988149028e071404184fd1b1a0154b66819700e6003411284d90dea11bc0c58357023101ce27e84ef09fe36340ac807304460ae48bb98972622068a039cd8d046e01cc867808902560d5cc4b412b8bb662f40954089b062084caf1873680ab13f40d28d8d0f3a1e84026855f09de05140988149028e07140418587032a0154a4986c92dc607fc90f91cb01760f9a02ac083038a051c0a48131028a13fc277855f034a065427e8d8d0f3a1e843c3815900aa3814896912b225e432c8918ffb1d5601ccb9684090aca034c12a96932a4101560a484ef0262161c27e8d8d09fe051404481a300aa04ac86741a3ae5a1f04c4b40899b1a09dc1f38089317a438476494e5025647ca0cac58709fa36343ce87a1001a089426c86f508de040c0c5c273183a4db48a8812b88fe0dbc24041198206625c139936d1839020e0a3812b010605140a481c5031606540cc815906ba13f418199a106320c8c6c6937307ae08c416a969f0722046423c81a321c23b24a7281db1e1e41ec749973d20f10466b4f82c503765d1c9a081d106a2011c37a846f1d7a316c08c83bb0b4620c41d3837716ed0f5e0e2808302560c0c0268323a20e113416e838701d10c661ee84fd315a4c6a181c4c30abe07f622680048257020c1ee8145038a06643de838b071a1b14b8e91072bda0b7427f84ef0d4e1bdc3f6830326ca16ac0954083828a05240e281950332056427e80832e3a1584af690fd082a41cc08f84171d3e548c7904083838a05240a2818b032a0664041832309fa056423c8319220e2b5400286e90f0e1e840fe431999e23874705973d1a3107f632c86c7026e07f418c900283fb0d0c80141a39d6a453c89b973d1e69020e0e28149028a062c0ca84fd09fe13bc0fe86810d0a1a0c33a975b0d86020ccd4974703460ef422687870f42555c6c6855f009a5cb41eb41fd89fa07140cc818b0292051425984ef09fe4d040ca84b52bda107cb26968d009a00f40fe9557072112d60d1844d0f0e36341be97430df619e4b9680888967062c0cc99868347068cc8e444f889e3ab20f2d6a70c3e491c32081e487af1d2c9b2873707ae578c283879d046d00760be801c89570484be644a7834e040224ec1a306fa4cc43d642cf8dbe1bac6c2427b8e6209ec7fe400b9e5e3e9489491250016449a01cc039059d046601c8118802700e4009449980723662248c03917cd122601c896a816300e4058448780725bb2242c0391d09120601c905688ff00e4d3f4471807258c2236c03926c511ae01c8aca88d300e45f2446580725a0a231c03929ed118601c93a088bb00e4623445b807232da22bc03923d1114601c934a889b00e4403444b807232f2212c0391825108e01c8b7e884300e463c441d80722d5220dc039195d104601c8a84881b00e4541440b807232d2203c0391845101601c8bda880700e466144018072332a1ffc039189d0ff601c8c9e87eb00e463343f38072322a1f8c03917110f9601c8ca486b700e465342e980720d6a15dc039174109e601c8bc484db00e45e8424f80722c22126c0391681090e01c8b36844f00e4553416780722d2a0b0ce7f044e05840b342279d06056c74441d581a64d7a00fc039003e07541ad84e30b3e04ec0a78fc50b164cc4b0a40db9f8a036a0eac78912a60b9c2f641a1868215b421f84410049026e8a0914908a63ac2005c515001500c6206840f1f6d008e10f95f8803f007c094801f2aae17b200fc2432d1e07543cf80230d9235dc018801f034265b404d41a1834200c401182432662524c36481d5062a11dc15d95b3044e567c06d41a1a662200c1c980310486008c36481d50f3e4fecba183152b66036c39a86cf034206b42c640dbad6a075a018c78905d2254a011c2431386075440187bf0f121e543d0879f0eee0e44c4b9127225e44a420593312196036c10f802305d235b468e84eb02063e94018810b049a33e4ba1831507ae19542369122849b1b1c361924b263a429c892861114fa57e2011d12f224e270cb478023003e093412786c70d860304a2e83f31e5e429c136912509022dea127ccf9062a026c1eb95b300e509363538fc504f1090eb4781d50f3e4b1c118824d048661c2126c2312d1e1efc1748d6d09d616ac012824d05b907560ea812309c6270cb4781d52a22525426b41d58f420754401931300221efc37486dd07e21a44127839333aa35b42bb857d07ca01da127c0390f42075440193130022163c3df81030dd21b741f886910dea0c2c5f08d0104a2) (ReplayFast.packedGroup 6 0x174c1428ddb168e0f6425f8b0e837b1644a568969115a0c5c1b683a5037a137416582c912c624544b288cf0d361d0c2db95a528ca1c34b2d91be85bb01dc075819d05aa2c1c093831705ba169c35286c504ca2c3c18f83690eb60c0c18c82eb0ba647d2175cafb0f7a2cbc03e97e905d50c66b2f83890ad50c0e3a181f12baa4d6c8ef97d711210bae5978afb00fa606a16ec7710f7a4efcac592991b2e2cbc57d831f2811067603b80eb04ca2c6c08a82dd024e4cf40fc880303390b761b18b070e760b8cbd0940d03b21a6c77391df16490b6ebee8223071209acb85974f2d1e094a16ac1f91006156c0ce426596760b54075c26505b62bec03b80eb170e2cba075cb070252167c02f8b0f0d8a33e459280eb30b62cca075c4290d8202842de94b101d6183444a8b47024e233ca3c8ce885b70994587838f136626d457d8b1b0c6203ea132c07704ca139c2e498d904464f4c587835d16362c94172869b160e0ba43a1990f281a06ec089810104f5099616d826510064e02132c077161e0da4ac28b33170e041459785bd05d2099216dc077024e0b7459291c305b6258c4ae89690712224c90388ad161e602c58d42dd824e2cccab48b1b0a1a2c3a16dcb3300ee2e1c59785bd024e1b4c3d9869b238610a44b289631126238417f8b470ede0f1458742d5a8fe2cea166c59116750ae65d7859117910876c15984681df0544a49409185b631aa029c7c11282156c1668053012210da032c7bd01de135c0328c3d01521b1437a87f907164b2494c82dd335204041aa85f90926060c2f084d70bba02a4209927e8423049c1088487043a2fb46568c24822316c408842738e0a51b2132c0051f4a1fbc7d742358d7e08d47e0895d0e061f22128c5d32d8a1ef415a8c37099631ec158938c847336dc4b794f125f2475a11ac23f06f61afc3f04223815252320dac1b52cd661549c187471782031c59941b5acd60ff207fc40727060c7c03b83170e7e59ac23181b5044608d407f87b705c20ff41ff83f309b60d7cbce86611bca0ba41d685512f860fc211ac31701521fac1ff835f21fe0ff42d783f284471fe405483ff062e55e20dac07728fe106a0d1d5b9189503fe3ff85d108361ffc2e8966b30aa068c07f81210681068ec2a816703160ff43db819389b60c84225418b8ea22ca207fc16707fa1edc26d832108960fcc18986a10ea25f2c94b88ab11f203fca2b997f04a212f424040fba706049a076c6f52626094a056c63d01d9028e35d874305c60f02018cf9f0062028c8c940a98ede1da4093872901f601dc23d98551c1e0e2c0908353047208dc054834d028e41cc18f81930a9602b43f58ff91a2240d4880964b06ce2e7c79640ad8ede1da4093872901f601dcc2a9073024252dc23d8e0f07160d4c11c823704120944342867d01520d340a3831f015a064c0da964b2e6e40cc37d850f0c5a536207dc0ad0ed2064c39481a3294a03ec3f5847d044641cc0c581270e7608d42d990ff06d20db45b1423597022cec60b837f023d088e3b4831e81f7068c3b48771034a0c7c0ac9073206a44040b280fa83471da43f987ed000a0cec0a3831f20e60ca2056c4070ede100c3b4812703261ca405680771c1e048420d94b7034502b620380ad03261dc40ac80f706d2088c3f5847d083616cc0828fb8844704147dd40ad880e1dbc20181930ee21fcc3f68389071601dc1f880f701d652041f985b3057102a613280ad0ed2049c0c987530152101c07b831306d238ec11a88e70e12225a054c193015a16cc3b481270ede1d4c39d93c7046a307c5fb8273236202a4316822284e7064c3b48127015a16cc9e3873b046a2fdc3b78c1f09b61d4c4a7894d101e2374c81851f161e0f7c3278c0484cb1da4093876f0ea61ca41328403183e32ac189863531fe2d1a132c26504e50ae65c3841a84cb02b43b4812703261d4c15c8265170e2f2215ccb87182d09ce0568769024e064c3b8875304e6101c60b8c050e7616f41ef891b0d72307482d86c517ee1a6c21482b92fee123c466891520e61e0a15cc1930712092c66089652cc109ce3a981930ed2049c056826506261ca42028635179263fc5834265885a46fa056c769024e1dbc39480771c1e0e2c23d9855024252dc1a99073047208dc10480ad08362ceca458b808413100c5c2948b168d02b60c984db0f6e1dbc3b481270e5201dc707847b30aa0e2c0908353047208dc2f380ad1bda2ee2056c7710ed201dc839831f30aa11ec0c9876f0e320f7c056858f07f24424104910c846f101c60f8c17180a2c3c34e9843320508c609482258b3e0682111d2e5183908263b487ed0fd21dc43948121296e0d4c33e820884270c7c1294209a20e0b042b082dd1ecd068e202826507e1064e3b881931666615439481a30fda52920d1c769024e1dc4606831303262ccc3b78c9b00ee0da44fe87f107122df40f98e5103460c7c85241a3b25a4874cb2419383261dc43b48689181a2df41fe980331ad06561b6811e83271ca40c5d85f027652da095c3870201047ea1382c726d500f601e847482331d544b1897128425982084cce90ed61d2c2ad93652d5103b636186a10ea26454cec95772fd66582075c1f30d760baa072c7ab003e1e92044c9631a4a312a041c30d2a120e8c0ec82c5098901ce17098228027004c7e48fbf1f99))))) (q (q (q (ReplayFast.packedGroup 6 0x1c84c178291070e0d04055972d0d92029c1488387001e01043648159089a101407f80fa80eb1b243e0950504d60b5c3758074814f11a418f87f920ea440405381532239029e23f808706d60aec0ed8c1c814b4d042ed912080830484bdf83870682092c3e082fb24e602ec69680410dda5d24bbe83e92b05003ec1781212f7e0e1c1a087290d92092c3e0800f05f649cc69686e72efa09840a79394801f029c007812d305e671c14881212f7e0e1c1a080ab05be1c84125821303aa1d040528bb71736033458240a58e8202949c28b0f180625944b1895d03b6325444491b70bfa0bbc941862d06162f3c78c8c0a83ab30740ea8bca8427084c60e821f03ab688418681d4843f2ec49488bba8427084cd099a2084272c3c1098b9725222e52109d38512c622244b28c950e82527443b862d04264a445fb421386162fcc2888c5f1e323002053c00f305e671c14881212f7e0e1c1a080ab05be092c2d680a70426087c2da8225180a02961b5830d014a4e141628963258a224ca6e42258b6a321210fc121070e0d042d68213014e1d0c007812d305e671c14897bf0156087c5a28c1d019a31fa10fc387014e003c096824b182e087c96281f12f4a4dec9c2421f858a0292109c24b0f82087c17d40a78b5a003cce3982f05220484bdf8387068202ac773812d04961f041098b9b160a2f2c1b58741254203345e68bb7014e087e93980410dda4aea109c5ad001e04841c385b50b62084c8e580bb1769084e2da83870682090c5dc400fb38e60bc14881212f7e0e1c1a080ab025a1ca436482250b5a4aa45a6800f1746089c5ef400fb38e089436481212f7e1ca42d692a9025a32c41c3834105220b7cc1780ab0f66096410f8b4d0426258c444824b0e42003c15742598b5a14242d784db239602ec6048b31177e0c846474225b38e60bc14881212f7e0e1c1a080ab1dce04b4112895d0f965ec43a182b88427671cc17829102425efc1c3834101563b9c09682130f8a1f2a121c24b0f820bec93980bb0baa1bb4ba5422591ea671cc17829102425efc1c3834101563b9c096872905be0894121971b10060964654938512c6222460b81271676344c5e442598f66136c9aa88310f8e258c12c98d3128509663ac876717f5090e3d98cb109b64d545968bb3070631b2112c12d305e671c14881212f7e0e1c1a080ab05be1c8412582131962087c0078243161e2e8c1128c2a84873b9c5a68cb105be089c5ef8c6d0b226222113c22717b9003e1858c331e32003c3788643128a4b12113c30d044b0b7c23f8e44843f316c5e38b39182a328c2c88e128427671cc17829102425efc1c3834101563b9c39482df0d925c6cc2988030bae600c34487c712c622240da8b0f173221dc60e412d82420e1c11240ab8e521c841c386c904963f6459486a1252e04b468080ab335a0b0a0d2c35b034a084c21141a586b609e421287610d7e0a0c24489711126122c6738243034a0f92109c4250242092cbdf838705be09e4186842506d6075449495930b5a1af48e580bb084107561b5897112ee224c45694d3074607c416292c4836b0e2c0da41a582421b0c9f5835530aa165c728872905ce38fcbca8202809f013c3e8418d8dee1064b9840a3983e305c2038b9d181a30145b180a317d9062639387193255061e243873b1896117c66294e72ef105962d681872a9d041ea72891721c1034e1658b0e810f0b340b3406db52a0692034c06d01ae01a41298fc504ee3dcc12c8b0f05fa5ad480c406d80d2035c811810704a654bc7468ee100da021c12b961f2025021e5208efd03360a14113406d9d1a3f6c03680d31f8a404c10b8257010e20b444182d106ce2c3a083c25300d2035c811952f000a3a3406987770f3e1e84820832f081e04040838efd03363f6c0368fc52026095c043882910c6055cb5a90190a025d7c81c4107843e29041478dfb04aa095c41a901311860d4431d40d780d2035c034839f1d320344013800504a6041cb5a94db212a434c0198215063e040c3bb87a10a120cbc087983e820f01a41cf800504a63e44a6d90d3020e01a41cf8e9901a2070442d8859004e00141299a95065e5d84a5e820d042a41a484a95d524860624356901e81af0e7c0ac816502023e42034d03704a6432c06b8eab000a009c1a5821304aa4c140c689272252043c770879f003e44bc10f840f03aa01a40368ffb025e05647ea4213800a094c1099a952251084e129903721960d2c7558027000a035c08782130eee1e7c897821f081e0cfc1e394df06a317d4ad9433f804e103c087833e869700ccb5a90a6867f059c4da828502b26112194c68f328d0c9634d983d348104f6098813c8647138404641bd899606f2181c63d039a55dc30c42eb8252068216ed60f24de3baa14ac2950e490b361668b2485970d9c1b58b008593167c1e5429fb3de0c5c316834b0c310a160758077169a2c1c14d8b0e81d703ac132807716660cfc5928b070e862c3c71484cd168a179ccd98b46837b1ef4b8e880327061a94a2f829e833b1d1c58740eb81d62c1c16a8127033a151c0de82dd164906f61328591295a258c48a93f9161d067603b80eb033a2c1c16a8127062e1d0c13282dd164a1a6c2c881bd15f6597c1118b2f0b5a569438a9888837b09942c894ad12ca24842708b07136a26cc28481bd165e) (q (ReplayFast.packedGroup 6 0x1bd4c5f879f0f2a3f1437484cb10061e243d0801f0616048498881b90faa126c639853d26220484b7f857103a2051c39b83bf05be041c0698ec9010e05248b44107820e57220c0da591efa06020bdd373024d011635880451f5e05ec79a4181ab523dca00ac6e5002905b600e816d03023b42132cf971fe605bc790426383b233d465f426186aa07f212cc1290d4e39bc0b48d0080bf04a43df85a11ac2017c63d422ba97e51c202dc2e30e860d9402d404b8b9633e201bc04b0d4215bc01b99d904561bea128c5a723e9093e1cb82a9054502960528dd0849b2d942a083eb0bc1090e26598b523e25fd2113c24316ba089c1f88b63319e2bec3b080d50bf262941f78b728487031c8a58b8a844f0fc4063914b04862d7c5b4874323ba258c444950903b233d4113424396ba0fc434e91dd12c6224cc6783f10e86031c9508b6319ba2e12113cb8f03b62d7a063c12107e2031c707838b234a00bcc2a83410b5a049c5ae8afb0e76089c18b99030d56258c5c18889045f076c17a40c787e2049c5b1831303fa0d545ae80c715f5089e1f88b8116fa4f1c5b9422585ce0092110cbf7182e1644203421f8fde001210dc2df0e423914c1c8bea8417106c20383fd04161012109c28502cd082e714844a83ab0714034419f833e1cda0e0c35502e506d60b496ba834f0b8c1d7419d8e860f4a073c36301cd066e3638798831f1d4445141838572101200ec17f003905c6b2f825081ab1a9c06a40cf8e52033a0b4c3550305057e0b8822081f303e482d4017802e3d020adc7431c4104b63528da0825716cc30b411b8f7a325a08bc5912946204c99d40ff8eba0fba07dc74300e503ce34e836f31361c1494940e1a80a163cc4440d982520b22068c5c90ee2332429f40cd8616151c80b40cb8ba60c8a05dc3550b3e159a058c113059102ae0549298814b53241f04097814a025c79a81692259029681b8efd030240fa04bc16d323d01067d190353472056c6488ff8807f64b4a2e9250806b02c41ff403385d2055a00bc0a50066005c1528043034e063c1174017802e010c0d3818f033600ccc9789e3006a01041a097c5015500d601995770176005cb0d8043034e066c0ac803f006a457c8038e371d72420404b90d904ae583205dc043031e361c01a9051002e069c019822f012f592cd1786a70c7100ce0198043014a069c858818f203a0e741cf90a32662425a00bc0170176029200bc0330196010c00b8c552039005e01980cb019a42c400b8fed012e057c068835f00820d84258898081a3057c5b6898900820d9c25840cd8086069c04b838e8197010c25380a50176032c3de985900f61b44cd1921d325a1a9c63997428197029405d8043031e056404b8017007e00d4020915f200e412c24d9163225a053c0a98eb91e2a45a2055d6192065025e00b8043012e02ec05c824b01560acc1a08353020a00941f58e4c8157025c36a80b90176005c0218033006a42d424d80ab0682169408240ab812e04ac02140978196025c3e08043006600d462a80ab216242d480e839f073a425c85180e104c65f92055c0170682010c10598d10205025e00b8033006a555c04b849b093e42d405580cb069a1ca447b40cb894e010a055c2b32fb5025e0218017012e02960808042812f555c0d380b7069e1a142d2810280df0cec7ab4017802e010a020c9c90082280c1bd8a1a808327241c08373146500be054838b31c900ae020800f0b1e00ac2268e0f08f661548d280a9071663942d6802f0d8a05640378097036a136c052893b12ba25a447a88ad25e2515c5bc40a58d8a03ec2d380ff0809025e606840709b61a74093873b2b4a3012037c041001e163c015844d1c1e11ecc2a80a9071663942d6802f02b2305c226858f00de24ec4b488ad28ae2e02037c6c504da102c2d380fe8083163c015844d1c1e11ecc2a80a9071663942d686c5161e06d402082650499010626d804125e22cba020c81312ce01045ec94bb049d01064098967008251c420e40419026259c47c84db0f6e372c1398166805f025c2348bcf0a2224bc0ce402b829241cc18f80cd0156003c81a80cb005e00ac2cf8cb08057003c055831f206a032c0908ff9019a0c9c0ac8563005644840d681ab1e5a3e8c03780f3022e21344278841106e351cb39850908f20292015c0ab001e033418f9035019600bc0938dfd1bf204847fc81590ad200ac2008bdd184a2a242488ded1b9a1d6ca30821b1fa900be18f903502423fe42c78327005e04b489085b50b620102017c31f206a04847fc832702b2046c4278837005e44840d681ab1e5a3e8ca0b94eb13fe11e4284859f014900be4258857109e20dc0ac80d1034e3cb4017910d2a6e0704087911681a3212c42b94170381032e06880d901963aa48898f2d08ce586c2cb9504808340d47fc81590082069c27c8f2d222e043c794412d82b206b40d58f2d1f46032c03780f3022e21344278841106e351ccf69672819b02ac0079311063e41cc88080d3319e10045ee8c251a362e2a055c0a9071639a2020cff9206a5afc7d1400f808204b4090982f070e003c9c180ab0bb6040c0a381b28157003cc17855b02425efc125838705220d04ce380ab02a61c843948735019a187cafb40cd8d9214ec6748f170585029e26d8320801f003c09681212f7e1ca4ce387c10e6a) (ReplayFast.packedGroup 6 0xd5c19b81a08007013c3de84e30ea21cdc068947f00ee2e1c350832b0d8a02fc08280c90006569c18f9073048e640406240c98f7a51fc05f87ef09c6013c3a887370d421b1400196bb03260344082832b00ee0c7c8398ed3018b051c13240bf81a251fc2cf8b87009e03e43de84e30ea21cdc19586c50ffe4b24c8893cf03da04140be838f039e074c1fc831f20e65bfc37886ef06523d8405f80c51d3e0b0487a90f108a60322068c59f170e013c362902f0b920474bd5817d01a103e6c4780f8818701dc082831f20e661ca031d2d72d7619ec21f93091c4d013e36280c3009e04eca3f81390b3e018c961902f31ee04041ae85c90a1201dc27187bd0a8a5f7c0b6831f20e60a0474f902b1f2e43d4ae090f080c7138c2cf80c3009e04eca3f810500c6161409c8077170e05d40c08c2900d105d6271859f0186013c09d947f020a018c10f858480c751fc03b8b870d8a160c3ff971d2fbe4f5c6488dc7302e018c03093fb1c7e196a027d47f0b3e2e1c06186c50f7a5aeccc384b70cf611042e48105009e1fbc0cf40c5866e073c174863f071d013e03b81a102ea2d0c17480c5009e37aa0cfc10500ee1ef47bc81938cf6013c07640c38d8a04c496b859f28fe5aec0a38145330e4c2433d843f06ae519c2e48e27020a001c44d8077038a3564061417d860618f4c56985d0d4267640e6876f03162e1c2cf925f1eaa4f743f7992282d705ac03b4177889a45ba0b6c49b082634aa0b5c02d2d6e041a0b2d20d095a6234b4541338dd2038a077cf6f00ed03b69d7996a81bf16b4aa79951233900760b6801d1dae05ac7ba40c381be0ba48398264805b05dc01640b980ee553c2ef80b6809b0d5402640b7817246ca026c245009a0772045c55b0009013608082d9000a0914048804d05a61a9c3e080051906030c0948125100601dc076878901161cd4173839908e6089412680b6811700143c487950dbe39442fc80c310061f046b684f10116004418282b681db0b4c00286f110060872061c24507c50106169863f32f20c54921401b8d4e1f0406180e32b5d00160938261048a0d5418f907330aa01dc05486c50d4e006c04887c1000a03b49648c390156594c79680ef277e3624c3184a1020a01041ee910d1f46445c28a83fc81df01dc1f880a107e503b61228355063e41ccc2a80770d4e006c04880ed2ca611c40e2810102c503b63e09855048a0d5404886a70446030c18f907300ee0594080977e800b09841228355063e41cc353801b02d21b14c2a80910f8203b400280ef044605f409940ef8f8211c42ee95d105f500161aa800481db0d5400280ef04c209141aa831f20e6615435380910f8203b401c822302fb0d74061807705023c840be843281db603c130824506aa0c7c839985500ee1a9c00d8169012217e42d6965308e2174c8e49323022662e407682811e422dbc150836d16e103be13082450d4e006c0b4841b04c209141aa831f20e6615403b86a7003605a42fc80ef0306064c1f1902a8327001460b8c5d0eb60da417091c305021ccc4b140ef84c20d54839831f01de43d20b2d855048a0d541f140ef86aa00142c7985500ee0914353801b02d20d5404887c1297625a445680ef01863c840b2836906da2d820b2c28102d60e92063c00f018d04be9d4844332e60edcca740798bc64b2c03c98172b5e04bc1a281ef09da075c1de412f80f24f840974149a7b21e8481994471ead02de0ac919d0bc602dc05ccd911e1102de0ac85e3233a46ca01ec5a701321acc8ef83d503c600f203fcc51184a4f2c5a6406d868a0a1a033d92700b60fc2009c0b900ee019c1c384d10026133c06a97e50d8e0c7cb56807f00da390414b85f326ad01fe26580b900ee019c06a81210362541400980b900ee019c26880d5024206c405b86c7070e5f9418f96ad2b66126c674945d2ada01fc280857e80ff004c26580b900ee019c26880d5024206c405b86c7070e5f9418f96ad2b66126c674945d2ada115411387c1021a0c2c0c28337067231cc349807f2eae052476494e521c21d140ed82f5111621d49194149a11e021c8d140db88b606940b384070326106a03fc78f0f3607d2033c06709a2133c1c24067802602e403b810d0722133c06d831f0292019c30a807e829301dc6dc97d3021a04f491d40db89a2133c2ca922f320e604a05cc15900264c4c786815900260c7c94d8393072e092c34593130d8e132c6bd84950e3e5ab46b795b301721db47b7944702ca0564ae4821281730564009831f25360e4ca7486c70d1635ecb568397049612546b795b32ada02e400a849b0e961e9427e83bc80270c7c00987c10d1a1ef41c983910dea01feb5a98128027200c36e86f50dd2133c26880db00260e44a818691245e0ca2009c0db099e1ba436e88030f121e843ca879f0d1e004c1c98391055a482427498872ae1004e009807f020f17bc0d9807680ff004c06d86e90dba200c3d0801f00fe06dc24d853d0279036e26886f509961e243ca80db048a1f540cf834306920cf400981b303a9036e3ca87890dba1ba4348843d0872089439b8439087a089406d803a80271344267922f26261bd4c5f879f310e1e5426588030f121e8400f8107312e53e4ab881b90292004a0dcc1bb061611fc2408c0f2371004e857801322ba45ac3088c9a820f1344267922f2626))) (q (ReplayFast.packedGroup 6 0x4c4409086a7001e611c39480050762543cb5180cf26e61cd439082450f8201340d881df01161c743d28d8b138649249d68da309890136122835501220014081855b0a49006e1228355012201dc00d84730bc2013494593d7038a040400e404d803611cc03b85f9048a0d5404886a71cde0b4c6809493098a07049d4808f15b204bc082401ba7d6611c026801a839b10ec2e38f6c837b4f8c1f941b9a7760ffa0dbc2ed0e120bd2068c0d1266652c20dac4052f4a101a0c6c18d2ddd06961138b6c83432e2ca5a8b62833f2db411d8b1a80e301c4ac641878b6e106a041c3f5030e020c634418797ee061c51d8a3d024e1cec0c98c37000a2c94a1389631112056c5d741938eb60c4c39d82e506be662c144850d337a2244454894f06020e949b38215037e57d20c3cbf7030e452c61b81f918b60cac0018c5d2e0231820c3c00303f201dc62d832b18ba31847148bae80cb124c03241818d4e4014ca58d893265020e041807707ea2fdc14d8bae81e7603ca13828480370b4c1aa87c119de54f41228091000a380c00d8d630579020e0c0800f044e1afc09083f5034225bc40781870106064c2c7835731ea63c41aa8c5b270a1d7cb5d842701e61f745a280ad0775064e04181a112de203c0c0812107ea06d41e14083834225dc456896f101e25c44448181033e0d741fa8193034a0ae43a1808317ed06960d0896f101e06941fa87c907ea1c1c3a18b95175a3ef45d5419383260fd20d2c7dd034225bc4078181001e0fd42cb819383261d0c5d74187834225bc407818107ea061c62d85b10b76317462b93850be21a846304187830206844b7880f17ee16b44b9924f001e089c1fa87dd270a318427281870b2e6304592947518c506860c0800f044e4a9c5fb419f833e060400782270d7e04841b795930fca633489d929f0b5a1d7c1ac8c5b17f62fe45fa92fb0c4d067e1fa818102424724007822712e625bc43a880f033e1d0c418980f160619c467a419f830247241fa81930f92163c0d0419387ea509c04387c8831b0dbc11341878c4e3172084c74b09c61efc3b58643021203920c0cbf7186e0fd4a5a8bae82ff1bf437f86a12b0d05f63d481f70f5505e60cb8199057d05d636288030ed258020b6d1b71b924a9c5b64163a7f61e74cb5413199420ff4606936f188104b60c38c1f05ca312a02ec4350d66017207cc0f900ed04ae3b6874b12823f84072411b88c2100207ecce90c861dac1ec920b01c903e6ba0801c819b33bc25293228053033407c8071080e00a403b9073301e2e7460b80fd17ee088434d99bb0fb230345f696c502e200141ae8b63023e0a1207ec5a707b64fdcb208285183a0efc0ed85fe81f3101c066980f20e60c7c01493bf00ee049c5ce8c0d170e1d646fc8c170b66136c06485a727ee307434a95bb1aca2fb2014c00300ee046c1b187b9019a049c014841b080a0fcc208840d022a560417183170e7e16dc21797a1113a228490389151026229c15585750e1a0c441d1943933de0c6c0df8217332d00a608d80cd024e000c03b8363301e2e741718db7062e22a446583a3058a03e409681152822502cbd083330cc61a5434d858f03b200a4142812b02622dcc07e8c56826307ec8ef84b917065194642412d98fa2e04bc5832512321a54c4a8c5c81f301dc08d800301f20334093807702360d8cc078b9d05c65044bd083330d360764142863f01322fda08dc00302350476839831f0d8a0014055824b0ad60a14aea990312d222b41d582c5057e0b6ca8d81471d15046e2038077019a049c5f68c0501520014142990312ca493ca538b6304460e24055856b0bba2e740878c1d0d42062c3a888fd0321043ec81896311121cec18b822e81f3045460b40d186c65e22066c0cd00065c7416a85dc819b101c1958c1d2e3a174c2d680c500061d04064cbf7181a4f1460b40c5ae3a17642e988030f7a0a74cd89389086206f41dc86db025902fe0868077018a03243b380bf0e7209c2064c10d277e4e0c193838f037a4a6c2d684070656307403b81150e822dbc5fb40c5821a4efc9c18327071e06f494d85ad18b60ff40738076818714c432b84d8817f136c0868077022a4a6c2d6938306ba0b94a4b889111be52840668e3a816f16cc08a84db0eb20b9413880f706ea525c44888df0a4101c6001844c80c701dc08a82b508d5013e087810b1ee5007600e80b6800751fc00180630fe64f443f6876f0ee21da4394871909c61b1403881050b3e3d442c393cf283619ec347818d04de5b6c09d81d7302e013a038c00300c61fcc3f687710ed2138ca0795ed2a664f7a031c0030ee21da438c84e30d8a51fc03880bf28b667ec0988062817f02fc001947f00ee1dc40828769063e41cc56340bf80e2000ca3f87710e321ef408287690d8a02fc3f580c3027601dcb5d81931685030e271945b33f604d403140bf8b3e04ec97b4071800602a4a3f80770ee2167c0828b870ede1da439486a1017e4bdc0f6831f20e6030c174813f1bde078c03840c3a1ee43b40bf8f96817f000c35080a928fe1dc43de8105170e1da43f580bf1c060ba402781790326046a05fc0030d4251fc03b87710f7a04145c387690d8a01f405f831f20e6051c0b140bf800651fc3b881050ed2013e03b831f20e6030c098826480071ef4271804f0ea21cdc2cf80030252) (q (ReplayFast.packedGroup 6 0x2600d8008807352b4929933a806f1a6c34a869d0106307401e8b0e8037006c16a40238ede1d440114031871a65e200ac7bd18f600546b5938f056200e44f18482805b083c12840278ea24b948ef8fe10321008e31e935327ba5c1a00dd71d0bae002200ad71d0ba60022009cc41278e3112004d3832e3a16b43b4832b10061b14001835d0012452c086838d02ea006c041801500461a4c3538013188231141ff8b6d17da30fc242819f0ece015a011c64319d256c42099730802b117400a401b88ba0a7400ac03f01460054172801b16fa2d745c083f117061d9c3a184db0bca208c00ec88500e5006e11f801b122238e40f98f0280372f5c2018743034d00566208b6d174a068c61f4013888a004c00d8015089632145c1846522fe53d41d6401b8e120b9400bc0c9080d005634b85e5002a0fcc1d683f0802b16443a08a81278a2cca009c44518fa106c6548c17170210a4360917f03d10026195800900260024b8e80030bba0314041802900ee16b4195820b2dd245fc2c887cd278a258c6208c9917822224006830d05c221dc0754013805201dc0018c93179232a462294b10712003444a8b8129222cea004c0292e3a000c2ee807710060c9c05f820719262cec0688bc8800f001c006800903be5c74471801300364f743a5971d002a0e5c73a80770f82040409e850115b20044780951b05660cdc3048f5902c2084c39b82571272009c7ac80170dfa05fc35290850105005e00b87770f121e147998229223e3dac01880230742207c80d401b80261d2c00481df2e3a001c471801500ee141c080813d02a609ea00ad71d0e9601dc3e0872709e2004419d810515b213d40a7801b026600543d2401b805a11bc04140098012004e00380130bbe040409e81068013001c00480130bbe006c00e8396805b053c75e401d81660b5c56a401b800e002400985df0e96006c1cb837d0f560074c15802d241a5fbc15384ae805b062409e943e8037003400380090026177caa7810500861b1c3a580770f820e5c141824b18f6006c3cf801d027a0c747e289c32662083401b91b50c025fbc7ac816505163a548b981532b922d144e6804f202900761cb824f26e60acc56a401b800e1272009c74b0152200cc8d81e080131d2c00384d1001202a44018524801301dc00385df0012006c37a86f30f5a0414009801c80370024aa785df00ee006c0828ad9002601ba00dc10501710026aa785df000e1f0409980e31af61b943d6810500260022003c00d003600b49c180070abe04142ef954f02d601b405c8045007604cc004404589b203e201dc7c10976541404186c7062a011475e814300d1001e01681210682006c081800709fa06ba016c02d09fa3632016c00d005a003c113914b009900b600d87c1005a200c3c387930f3a04142ef84bb007601b698993092d6e2b5201dd54f0bbe01dc00687c100760d1419d873709e25f7c041813319225414bf7904f1d7900ee041954f0bbe01dc56c81332a0a13e427e8ebc805b01dc00d800d0f82001c01684cf099601b42ef972f092e02a419580ab19d2041401f874b016a55b47bc812500762af2036c01b005a5c74aa784cf000e04140488013273500b600d86c7005a5c740cd83970186023a022c6c70c3e33a40b2402d800e01dc00d800d0bbe0314082802d2a0a01140aa814105b9011636390672a0a607c041810500ee04e476c402d8bbe02a400387c109f201b43e08157066e0a1a00dc007003600b40ef804500f204140774079ae3a1f041a380a71e0260dc9eb8dc7056603b437f9a0300c24dcc3c5954900f1029e19d810500ee001cbef409189b20e5a047c4d90dfd01160ef801b020a01dc02280070039011600d810503be05ac01680772e160a52016c1df0036041403b808f01225adc0168135008902464019341020e052405c408f90064d040ef801b020a1e4c3c380770f8213bc39b833725163ebc7fe827b02de5adc79a401b801a1f04007914b0242089c0ef808f00361bac37a86df02060a4c0e180370099006e04781df2296024400d408fa296023c9a081df0f82029c3c3879d000e3d5c8198337026d029e9a081df2736070c053837d01b9023e3d0878f0762023a00dc55f0e96048400d872919f6472a053c01b01230034007808f0d420ec467a864d2af602443639379038e419a048c78f0242003c0ef93410122072ca94976c81231bfcb46939a811f00340078227009b0134032d6e91dce022c9d580648117116c6588cbf184a32845a680a717b9006e09087c106a60d342b88797028e006a032d8cf3195013600680db0809011e77396e92f19006e56b8121020606ccb2385da801b001400d971d0d8a17e4309824506aa02443e088030302019435395e10019006e00283550d4e17e400d800f0242035498898470e6a011c02680cf03be06ac0458d8b011e0614a8785011b19023e39a87290e42091400283550f82023c112970d076e3634728817d059e4924b9c40cf8036003cc238047009a033c18e9331045a1312067c73526220354122800506aa1a9c06784c504fa5a8c097982b0c9a0572097c08b0955033e06a800f048a0d5404880050d4e1f0437886df05b232ccc15855d095501361aa8245012200140b9837d2662130c2af982a808f006c0079847000a0d5402681732662011a026c01b01aa) (ReplayFast.packedGroup 6 0x1f9c5e440219cb63104be08017822225bc242880f2af655d2004c0012a9e01dc2008cb1194231441b180e71cd6020c4ae957b2b59000e0008077024e1d2c99e80030012005c628840119622f7417195810e86227c44e9303192a22244b48c4d0106169c0c79405197e0efc34a85fb171a0bc200bc0770006002400d80170372106a00dcbc927762e9200bc003002e006cabd8220803701dc0048c1706e24eec62482050035005e3a180770006002400b8083031e305c1b893bb12da312400dcc3f1af24bec6254017982e000434d87cd12ba46dc47a80770b724cec38686a30fc500260008015184a101c3518037182e2e7404182210b72045c3a180f080070004270874b0eda01dc351800300121f0400689410426385c17380150106005c15b858f003616e470d840508960c346728876803700042008bdd043632fa00bccf50c9a1954cfe40158b4e014a004c00100ee002462883ff05362e92004c0770006002400093bb080100260008077000604543519463113a224c00485ad314e0f3ca7c92fb17ba03d466287652955002600086a3022a518c9818977113a2224d1080fb17b9000e0008cb108360a6c5e4400180060004004812680030004014800100ee0054001801708362f24a58850d11223114407800d3206084a00bc777063e41cc0008077002a16cc05b80170e76006c5d284cd06d237cc6fc84711bc9006e00b8015000201dc2d984db0eee41cc001800d0152084c39d800100ee005407b87590d8a0da4c8189631126238448a8307078a52c429193670c222f5a00bc00100ee00543bb831f20e603dc28484050e7e13340828d388003000400a87590006006c00b850d182e2e7401b8c1d09b6483a00bc01b0eee005c00280010e761ecc00a875900062e946228c492a9a136c2f2946b2709006e00b80010e760054001803d0106006c60b84b133ba301200dc0010eee056401e80832386258c3a880050d4e0a24be58ba4802f000439d8777002a142400190730042006c063838b005e04841a085ad004e1aac04180170046470a013c7770042006c063907300021cecbd88965192a008c5ce8b0f183e642c60e4023802a1d6400081590e76258c48a87830a92152c3c08969115a515c1b398db136a26ccc2283a480431ddc839807b00021cec00a87590a121dbc01197b112c6222448a87830f02151c3168e612e0e4f74013802d0716003c090802b0682080cafb8061020607ac1a68021018233da016cba516363124aa68876804f000400a850d173a2c3c9738c1c803701ec000873b0f6600543628003003664146228bed1636312c34e990312ca635c5b6838d187e10bc2d782fe803701ec00080150006143411b823d161d000600a80030836136c00080a90ede101c1ff84030bce006c0b398110e7e1012000c01b02ce0004163823b00f60fcc3608003083610bc3db8015080a1a64225818b080656e420340018036059c00a80030836136c3db87590eee031c1ff840505d21cfc18b82e30002208c03588850c5a4c5c43b81d90c32112a00dc405080e000c20d8777000a0ffc39f80150eb2136c18b835f051a22449ad81f12e4e00c41f84015802a101400d8027320625a44568963122a1cec00a877713de27c48398b9d31ae1d6c0c9948726ce2d745d2840f30a205c41c48077023a0da46c081bf12be0e8a013c0150eee27bc4f88b07000a2e940c98b9c80372f0400ac01b002a1cfc0018027188200345999427021e258c64c86a10ea25f2c60640278036297c52e80150326303200dc027002a006c171873f2cc60d8444e81c9111200b40ac8289006d009e00a801b004e0564c28828916c5009e39f801500360c5c03b802906c61d6ccde982904ea662cc878051112222a44a781bf2f424d6c1d18d5126cd006e00d80150e7e1ddc013800516da2fb413f82d3048200f404c991318920764aed9384804f006c01d8bed004e09fa01dc0150e7e4694109942712c62224016c73f1c4200a200dc0150e7e000c00d8c45001a469418b8285032a01da00dc2830036020c01680150eee009c002803d2d5631249f780892709009e170830f002a1cfc0138ee7165500b65f691a50051006e00a873f00061a6c2c8801b001a469403b82130f9a08ec4b28963212200a4141837f061e3494104401b8b221a6c5f6831705c2622200ac3fd0e7e1b1418b803b07e2005403b987f2e4e0ffa00ac03b07e2006c0418015080e0b8418b83f30006056401683ff001a084c0138e73089500ee3bb801b01060054203831f062e0fcc001985100ee0da401683ff001a0e2405583190426009caea9937089500b6001818708361cfc727801c802b174c00a802c803713843b880030836006cb6285d301960d742018757080e00ec1f8985102e201dcac08115113a50e4449854731aa379a00dc4450eee0c5c203875b05c20c7c01d83f130a201dc1b4803f0426006c1c480ab00ea0c6475081f12baa0c04837889304ae605200dc77730a2084c18f83170006106c1ff806305d25e8c7f9844b2236006a01fc00307e601dc0c3831708361ddc36287bd000a0b4c1208cef07fe018c0408ff52f423fdc0ec84710c7e02540c0403b862e1dc43bb83670076059c00283ff2cc638e444e8d25080500ee1708003083610ac3db82550d3e24cc73984030316112a00dc7510321)))) (q (q (ReplayFast.packedGroup 6 0x62c02396e900871d54a13812712ca0f349b9403f8ee600a201dcc3f198e3102018d7c10b7e1d7c4b8862b3136238409387390e0e03f2017c6c3003a00b65d2829b17d900ae3618449195a1a6c142804b0105009e00a802716da2d7400081a0804f00040118b850d8600545c58007003a089c142807706e22d748ee895d236e5f04cfc8b7d198e2de2011c001002a001c0118b8b004e01dc1b8929f12de203c0158b6d04b20a148ee8b5c8057000401180151716009c03b875d0d6e22045ae40278002008c5c5875d002a089c0d29897348a4a7c0ce8b5c8047001c011996f0002008c35d85e7002a001c03b836d004e00ac12c9567050a020c11d82c7005e0a642148e5910f100ae0008007002a008c03b836d004e1aec30787bf072a00acab280832d7619ec341802f00fa0284016402f8002323407f8bb8805b00bc2cf802c805f00042268f3c805b1db42ad874b020219da015c001072a001c00a807706da009c08992cb005616b401680a102763cba016c001191a63ec61f402b827600045e981fc804f000403b98dd3232478c2e381cd23c20e5481b809702825d0406b40238002001c011802706ba625c1b684a900ed009e011800733c6000400380d90002008c35d8015000e009c628800100ee328405e8c24804f000421d875d1af2167c27196bb01be044cc7d8c49174a4fdc1f780828047008c013800100ee178c00a800700520e540528c3f18ea1f9c5dc402980020362013c001004601dc1b685e3233a183c0038ca1191a02841ef802701b20e52013d15f2ca23cea011c001002a001c0119897004e008c09186bb0bce1d7493c897325ae5aec04184270d360fbccc08ba4804f31446508c8d242a3092011c0010176008c5ee8bc117723a945ce402380021aec3a1802319422ccc3ae8bbc8047000435d87630b3e55a4175808306ba0fbc64695b91849008667a844a802b00041f88401002a0ffc0108127000a008a010c001000e00541ff840107e20dbc0108403253e25c444980010802101c0f981b48043000420086c326e607c400e81670cfe1d84203401d82d2394200ac0010041001e0008007024e00542438001002a625c00381270e7600745c58c5117ba0b8cb31978b1b9e227434a847f11120bcc65f401d8002001c093873b002a625c3aa801d004e2db4c6f8b1a804f00040038015024e625c00e91f9042100763aa873b003a5e3435f94c516d9007634d8695010600f4624806717a900560008007024e0034013801500520074658913b170100a600098cf17160d9c612402780020034003812708020fc4011c16731d6101200ec001001a0c9c00381270e76005400e8b8b169a2f7418b811e803b52cc89d81a5079d0056000873b12e225bc48a880f2976509cbd88087169a2c1ca4c92e4800f000400a8327312e001c3bb8003003a008620083f1080e1afc11f9596803b000400e8b8b0046008461280ad2f3632fa010c00100422e2a011c00117164bec010ccc5000208fc24694f9184a03d40f987650611007600e80230d6e0084c5240238002007401190bf04722d72011c33115f60f6c5b1848126dd008697d8b84803b08fc22486bf2b2e00da00ac015174a00041ff874318a22fb40b6801c802b00040038777000606940068021169a034c0b38b07161e1afc3b083ef002a020a010c0010eee000c0d282c70042100420284070d7e128a010c001001a1ddc00181a500422f7440a8c2480431a74163823b0d7e06340108cf503b248cc12d83b510e1008602396e90ec2096c60e81db1739001e3bb80030012063401081a50d7e001c00b800d02ce2ccc59d875f0222021cabd8046802f5e146208c4507fe005c960402180021ddc0018009064e625c0008021004e112411a869b0d2a163c011808330da4d0411c957b17a9009e5be8b812aa60444960848112de55ec40793851705008e34d80832af63b9a010c3fd08da0fc43af9239047e25bc8ec92f5080d001e00481a50d7e0634003841b19261a743af825d2f19001e0d28009000e0ff4236875f349220444b981f1249e4dcc2019475080d001e0008009034a0954bda8007010500260008cb11942136c2008009001a3144612876705ca0d7c010847f23aa0004200874317b900860008ca1080255ecb808cbe801300046588401169a00242d69343004211fc011800f18a254046124023800232c40108083169a116c0138cc500464dca013c001171610ac200869d12663092011c0011716008423f808308022d346588023198a47340a58cf512ca573a011c0010ed610045c5818b00c9008636398b3090638f49b98643312662d2004c00108022d346588ca109b6002462880212af632fc2f2874130223092010c0011962328426d8401010611fc01c4009800232c465084db0802003c1138009004200e4041402180020082004c001080211fc003d57b00c9000e00081270006553c004800d000e10046588ca117ba1d0c9e28083004355ec04540078006049c004800d00ee001c0108c930fbe2cea010c1270006001c03b802117820a6c6064021824e000c0038009001a01dc10981112f8216444b78083101e55ecb749426800f000400480070bbe553c20283fd2dfa01dc203831d020a03dc1868fa0801301dc004802108360ff41ff8335080d008600080092a9e01dc0108c93188a) (q (ReplayFast.packedGroup 6 0x156c270996f1c2e009428383bf007200ec015840118a230945ee8b4d0e8660a201dc4e10d9202740d483d10492136490082bf08ee491c29d402b85d20014041802b0306021c242822107365e74a5a844b1f8a33d201cc4e105a6090499180af002648040f2853a804b65bc27080050ab61db4003800f0d92163c2d38083004a00ac991853b246e054402040258002169c041858f000a1d2c270876d1c2e156c003800f080231446128bdd0e861a6c246835f04560c34c14891f037603845a6861f0766657c182802480570004002802b07fe00d420d81670ca663841f992fb080500ae00294ad12ba46dc0158031188a2fb44b68a9b25f630fa018c00526de23c42858c05005f4bec60f402b96364dbc58740238002001c00780050012009c47880230b5a4d04c59849903fe33a49b9864907da08041bc995f2e51009e0029635002d008e34e800506ca0cb4478850b047a086443a8c050442307c35286430485006e00a83ff080e08640b340198002003400380190ebe006c00a83ff006a101c8b487e31c6a0b942ed896f019a4764abe8166801b00042c785a70032020c3af800d0cd2006c00a803508361f8c26d93fe80370444622936f182d00660008130801b417c20d8fc1188900160008007024e0034002800f32ad004e01e864a800b0004006812732ae0004006801b1962004c20081270e76001400c828517ba03cc041847f021e258c01c8cbf11122454386829e803700040068401024e113400386c90036020c8e1896300460074094828517ba5aec0878c250cf667dc65f40238002049c00699568037012cab480e8803300042d3800d0802049c2268007000a01241428bdd07aa043c65f40138002003409385ad002662842729956802700042d6800d0802049c22693e32a9e138404680130106470c4b1888917ba056c61240138b4e66c49c49641046635f2006c1270eaa004c270800d0b5a006439d801b00ee0f3c1b8802327c6023465586b726fe35e4c4d869b19520a1401e80828047000403b85c10b5a62842728c3f23f2301200dc019001a004c0938007001e65bc00d80010e7665648d385b52f3230fa00dc001000e003c39d85ad0eaa62cc2238083025a1a6c35b92a1345a58d200cc001001a049c0038019000216b403b811b0b8206f2006c127001a006c03b942312e2222420384050e7e01ca00dc001004500360938007001a003c01380830056470a006c001024e046448a802f089a001c03b862b050a00347aa862d291e006a017c013024e001ccb78077284625bc407802f0c56470c1428cff010500be0008127002665bc03b942312ee22b44b8889312e6233c1b8859f23c614243aa844d07e61af4017805f0252020c2028469080e0c7c04f83a529565afc7fc402f8002121c0934013824e004c00a802f00ee508c4b8889307fa01dc20394b1080900be00080130047049c0038019801e121a00ac00107fa16b423693e300a9004e09380190106470c4ae91b7002a004c03b91cf2845004e0008015024e00640418007001e004cbc2805b29c9004e8e1895d240e46dcd0f8012802b049c00c80832386257490391b7000e167c27180150046003caa585ad30f6687c61f4023800201dc06f9422802b00043df843b33be33bc03b80df0029006600081fd0b4e00640a692d7027e61d200cc0010032001c01180270b5a62cc9a040278002049c3aa844d0232009c074402b92ba46dc9039a21343e2fb2013c001122a24142d381270e76113400382d304823d5404992ad0c5a5eccca640238002006403b91cf0bbe0dc41c98176803300040938007001e017c0028077239e00563158284800f000400380150046009c015802f0d86006400e8031007600fc4b7880f270a2d1435080430c7a01c422686f9038e1862021d3732aee33d201fd2a7161d00ee1b786bf009e1c0c02140318002001c013802b0032048c01d804d006100ee1ae82308063000400380150046009c015802f0d86006400e8b4d0062049c39d8c33023d00c60008015000e008c013802b005e1b0c00c801d169a1a749b981f11bfe21e440788732466076467a95ac8033000400380150046009c015802f0d86048cc4b803118a200ec01f8045197e020c3a08019064a323200cc1230b9e0062026c6c12c0e323201dc001000e0054013802b004600bcc4b8031169a3144000869d328500c63d986bf00620134656823b33c2020c02787030e161d7ca13892b0075013e35f989b0cfe1cec0f8817a809b1afc58d823f2b2e2c3a018c6bf0d86048c0188045010601341f78ba4809b1d845f640458b420172018c449046a1a6c2c7805d010500be0008cc5005e312c11a858f31de326c3f38bd6805f00bc01880bb168d00c60008cc506de1afcc4d874317ad00be0008cc50ec2307a015c001004e008c00a800700ee00ac662802f189604a412c82850ce60fdc643402f8002331435f823f2b2e307a015c001004e01dc1b68015000e00ac0178c51047e00c401f8cbf0e821a5497e8c24807f000436181e717ba62ec0414031800e0054013802b005e00fc0c58030807f00043b59957024d00c60008007002a009c017802b00ee32fc3a0807e805f000401586c30252007402f828501062f7411d803f031632fc12f86c107ee3232015c07706da1afc015802f050a19cc018803b007e) (ReplayFast.packedGroup 5 0xc4d15800e802b00040058009000e00143bb800300260c9c006828500ee30945ee946f0e8622744448010801b00041c987bf0d920032009c001001600143bb8009000601dc00386c9002600740168c50802700143bb80090006572c000800b00120a140078c2517ba1d0c008888934e90046000830d05c2001443b82632a11003e000800b00120a1403b86a3001e2e74602872b23b9003e000800b001201dc35180050eee000c3df876105362ee435e804719ea156c095400b800200143b687770012000c03b8401080e002c1ff825931ba10140b383f305c20c34a3b8971111221dc22587490c9a156c072400b800200143bb800900061efc00386c9064e0e4c005800d848237dc99180852a360102005c0010012101c1728401000a01dc3bb800302ce345c981897728ee572c1f940098002001c00780050e96002c1ae80110b4e55ec04e80090eda156c27094051c2e14a41df83d104921364009800d18a21234c59891f248e190cbf8401387fe101c202844b073600643a281671116069c9568c950cca4ef2006d6e9001a2e945f68c4900e622349c2400d800e5e64bbc8c1d0eba4cdc60f862d2fe10026003800f000a0044abd800b001a0d74004801700266914b74866f2f3200dc6068b9d0ebe56ea009c41b080e1014228844b07fa00543b085e50e8a136cc42866b199d00460008083000e0014005800d06ba003c008954d0036004c2008c2508fe335a00dd54d01060ffc2428cd717d9004e0098407003237244424019861a001403981b70e8a07640104013800a1a6c11c87430fce52d48d392a1005e3032008c00117ba10145d28b9d05724dba006c00f0d92167ccf08123326a099c084969f0d1e11040d68199001a004ccb98011243e33d2009cfd70065004621f867b0b3e1efc713889b02c61c5c019400d8d920b4c008996680170014003800f00160b4c12099792402003413381090023487c134863e801b001c005997903e2004c012800f000a002400c8027030608841868058801700340128007001e0014005957b33c2002400c801b004e008cb749799161d002e003800f01d20ba400680050d9200ac0918267003e5a7c347800b0abe13640bc82528017003401580050e96002ca0d400d804a001c00780050b3e0034004400b8002020c003800f01d20ba40128159000a1ddc364813d0206140400881bb028a00acc9a82672d3e4f743478197058605e4aea82c509b21bd467a83fb0016026c740803502161a6cb7485570f8e23a44b48723115a0eac17c815f17da30943878c1c80570094003800f000a002400c801b0046021a012c001000a1d2c003800f0eda))) (q (ReplayFast.packedGroup 2 0x1d0ca588891110e0044a84828503b2007416982410c7e0e4c15f80852a35003e000800d001600143bb8009000601dc14d82f7001e2e9405898fa801f002c00480050eee00a4001400d8002002c004807708020f241fe8407080a52c444989713441002e0058009000e00143bb800300260c9c0068285002a) (q (ReplayFast.packedGroup 1 0x1ddc004800300ee002c0068007184a30345ce97c10fce25bc5f6880f04b2477414240078002003400580050eee00240018077000e1b240078bdd1942) (ReplayFast.packedGroup 0 0x1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39287 : (runProg 6 (evenMask 217) (s39287,get4 s39287 0) p39287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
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
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h48 h64 h74 h78 h91 h96 h106 h112 h120
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s39287 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 Z3292 120),Z7364,(R u1 Z4 1)⟩,⟨Z956,(R Z4312 u90 90),Z956,Z956⟩,⟨(R u4 Z1827 4),(R Z5455 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2598,(R Z6533 u30 30),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z219 65),Z3547,Z7536,(R u65 Z219 65)⟩,⟨Z1128,(R (R Z4664 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1984,Z5730,Z1984,Z1984⟩,⟨(R u117 Z2743 117),(R Z6754 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u91 91),Z3743,(R Z7704 u64 64),(R (R (R Z540 u73 73) u76 76) u91 91)⟩,⟨Z1363,Z5072,Z1363,Z1363⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6022,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u120 Z2911 120),Z6938,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z725,Z4055,Z7821,Z725⟩,⟨Z1571,(R (R Z5285 u48 48) u112 112),Z1571,Z1571⟩,⟨Z2334,Z6330,Z2334,Z2334⟩,⟨(R Z3074 u64 64),Z7200,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,Z7423,(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4388,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R (R (R Z5491 u48 48) u91 91) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2659,(R Z6558 u30 30),Z2659,Z2659⟩⟩,⟨⟨Z301,Z3595,Z7582,Z301⟩,⟨Z1158,Z4732,Z1158,Z1158⟩,⟨Z2014,(R (R Z5801 u48 48) u112 112),Z2014,Z2014⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6830,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u78 Z628 78),Z3789,(R Z7731 u64 64),(R u78 Z628 78)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u91 91),Z5114,(R (R (R Z1444 u76 76) u90 90) u91 91),(R (R (R Z1444 u76 76) u90 90) u91 91)⟩,⟨Z2212,Z6074,Z2212,Z2212⟩,⟨(R u121 Z2934 121),(R Z6982 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z745,Z4124,(R Z7848 u64 64),Z745⟩,⟨(R u32 Z1623 32),(R (R Z5325 u90 90) u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u78 Z2383 78),Z6386,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3097,Z7245,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3425,(R Z7451 u30 30),(R u4 Z146 4)⟩,⟨(R u117 Z1053 117),Z4491,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1917 117),(R (R Z5552 u48 48) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2696,Z6614,Z2696,Z2696⟩⟩,⟨⟨Z330,Z3644,(R Z7633 u30 30),Z330⟩,⟨Z1180,(R Z4963 u91 91),Z1180,Z1180⟩,⟨(R Z2052 u48 48),(R (R Z5844 u48 48) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2822 53),(R Z6868 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z687 78),Z3835,(R Z7754 u30 30),(R u78 Z687 78)⟩,⟨Z1481,Z5170,Z1481,Z1481⟩,⟨Z2239,Z6202,Z2239,Z2239⟩,⟨(R u57 Z2951 57),Z7019,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4184,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1713,(R (R (R Z5383 u48 48) u90 90) u112 112),Z1713,Z1713⟩,⟨Z2421,(R Z6448 u64 64),Z2421,Z2421⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7275,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3489,Z7486,(R u68 Z169 68)⟩,⟨(R Z1102 u30 30),(R (R Z4596 u48 48) u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1961,(R (R Z5687 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u53 Z2723 53),(R Z6672 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3719,Z7675,(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),Z5028,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5966,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u120 Z2895 120),Z6914,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z709,Z3875,(R Z7781 u64 64),Z709⟩,⟨(R u32 Z1555 32),(R Z5214 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6266,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u57 Z3012 57),Z7180,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z888,Z4248,Z888,Z888⟩,⟨Z1787,(R Z5409 u90 90),Z1787,Z1787⟩,⟨(R Z2451 u112 112),(R Z6493 u30 30),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨(R Z3233 u64 64),Z7301,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3317,(R Z7369 u64 64),(R u1 Z11 1)⟩,⟨(R Z968 u91 91),(R Z4328 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1834 4),(R Z5463 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2608,(R Z6538 u30 30),Z2608,Z2608⟩⟩,⟨⟨(R Z250 u14 14),Z3566,Z7558,(R Z250 u14 14)⟩,⟨Z1134,(R (R Z4671 u48 48) u112 112),Z1134,Z1134⟩,⟨Z1998,(R (R Z5735 u48 48) u112 112),Z1998,Z1998⟩,⟨(R u117 Z2748 117),Z6776,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3753,Z7713,(R u4 Z554 4)⟩,⟨Z1367,(R Z5086 u90 90),Z1367,Z1367⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨(R u57 Z2918 57),Z6943,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z733,Z4067,(R Z7826 u64 64),Z733⟩,⟨Z1594,(R (R Z5296 u48 48) u112 112),Z1594,Z1594⟩,⟨Z2345,Z6342,Z2345,Z2345⟩,⟨Z3085,(R Z7217 u30 30),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3375,(R Z7433 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4396 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R Z5496 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2663,(R (R Z6566 u30 30) u64 64),Z2663,Z2663⟩⟩,⟨⟨Z306,Z3615,(R Z7595 u30 30),Z306⟩,⟨Z1164,Z4920,Z1164,Z1164⟩,⟨Z2022,(R (R Z5817 u48 48) u112 112),Z2022,Z2022⟩,⟨(R u117 Z2784 117),(R Z6838 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3795,(R Z7736 u30 30),(R u78 Z635 78)⟩,⟨Z1461,Z5135,Z1461,Z1461⟩,⟨Z2221,Z6090,Z2221,Z2221⟩,⟨(R u121 Z2938 121),Z6988,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z749,Z4136,Z749,Z749⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5339 u90 90),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6407,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3101,(R Z7251 u30 30),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3441,Z7457,(R u4 Z150 4)⟩,⟨(R u117 Z1062 117),Z4508,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1929,(R (R Z5566 u48 48) u112 112),Z1929,Z1929⟩,⟨Z2700,(R Z6628 u64 64),Z2700,Z2700⟩⟩,⟨⟨(R u4 Z335 4),Z3651,(R Z7642 u64 64),(R u4 Z335 4)⟩,⟨(R u32 Z1187 32),(R (R Z4995 u48 48) u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z5851 u48 48) u112 112),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6878,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u78 (R u74 Z691 74) 78),Z3841,(R Z7759 u30 30),(R u78 (R u74 Z691 74) 78)⟩,⟨Z1490,(R (R Z5175 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2250,Z6222,Z2250,Z2250⟩,⟨(R u121 Z2974 121),Z7028,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4195 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1740 106),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2439,Z6458,Z2439,Z2439⟩,⟨(R (R Z3181 u30 30) u64 64),Z7283,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z175,Z3500,(R Z7502 u30 30),Z175⟩,⟨Z1110,Z4616,Z1110,Z1110⟩,⟨Z1966,(R (R Z5692 u48 48) u112 112),Z1966,Z1966⟩,⟨(R u53 Z2728 53),(R Z6688 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3725,(R Z7686 u64 64),(R u68 Z373 68)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R Z5037 u48 48) u112 112),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨(R u121 Z2123 121),Z5982,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 Z2899 120),Z6921,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z713,Z3879,Z7791,Z713⟩,⟨(R u32 Z1559 32),(R Z5221 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2308,Z6282,Z2308,Z2308⟩,⟨(R u121 Z3026 121),Z7185,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z913 u66 66),(R Z4260 u90 90),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1797,(R Z5417 u90 90),Z1797,Z1797⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6502,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3242,Z7305,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3335,Z7400,(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z4348 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R Z5478 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,(R Z6545 u30 30),Z2623,Z2623⟩⟩,⟨⟨(R u78 Z263 78),Z3574,(R Z7566 u64 64),(R u78 Z263 78)⟩,⟨Z1139,Z4684,Z1139,Z1139⟩,⟨Z2004,Z5752,Z2004,Z2004⟩,⟨(R u117 Z2752 117),(R Z6792 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3775,Z7720,(R u4 Z566 4)⟩,⟨(R u32 Z1399 32),(R Z5101 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2195,Z6054,Z2195,Z2195⟩,⟨(R u57 Z2926 57),Z6956,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z737,Z4088,(R Z7832 u64 64),Z737⟩,⟨(R (R Z1601 u91 91) u96 96),Z5310,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2356,Z6354,Z2356,Z2356⟩,⟨Z3089,(R Z7228 u30 30),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3382,Z7439,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),Z4416,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1900 117),(R Z5506 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2674,Z6574,Z2674,Z2674⟩⟩,⟨⟨Z316,Z3625,Z7602,Z316⟩,⟨Z1169,Z4935,Z1169,Z1169⟩,⟨Z2026,(R (R Z5822 u48 48) u112 112),Z2026,Z2026⟩,⟨(R u117 Z2788 117),(R Z6843 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z3801,(R (R Z7740 u30 30) u64 64),(R u78 (R u74 Z679 74) 78)⟩,⟨(R Z1471 u30 30),Z5147,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2226,Z6174,Z2226,Z2226⟩,⟨(R u121 Z2942 121),(R Z6995 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z753,Z4156,Z753,Z753⟩,⟨Z1680,(R Z5357 u90 90),Z1680,Z1680⟩,⟨Z2413,Z6416,Z2413,Z2413⟩,⟨Z3105,(R (R Z7256 u30 30) u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3462,Z7471,(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R (R Z4528 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,(R (R Z5571 u48 48) u112 112),Z1937,Z1937⟩,⟨(R u120 Z2705 120),Z6646,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u4 Z345 4),Z3686,(R Z7649 u30 30),(R u4 Z345 4)⟩,⟨(R Z1205 u56 56),(R (R Z5005 u48 48) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2066 120),Z5862,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u117 Z2846 117),Z6902,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),Z3860,(R Z7764 u30 30),(R u78 (R u74 Z696 74) 78)⟩,⟨Z1498,Z5185,Z1498,Z1498⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6232 u64 64),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7034,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4208,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1749 106),(R Z5395 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2443,Z6474,Z2443,Z2443⟩,⟨Z3200,Z7290,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3527,Z7515,(R u65 Z202 65)⟩,⟨Z1118,(R (R Z4624 u48 48) u112 112),Z1118,Z1118⟩,⟨Z1973,Z5707,Z1973,Z1973⟩,⟨(R u53 Z2735 53),(R Z6706 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z384,Z3730,(R Z7691 u30 30),Z384⟩,⟨(R (R Z1311 u10 10) u30 30),Z5042,(R (R Z1311 u10 10) u30 30),(R (R Z1311 u10 10) u30 30)⟩,⟨(R u106 Z2167 106),(R Z5992 u30 30),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u120 Z2903 120),Z6926,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z717,Z3883,(R Z7802 u64 64),Z717⟩,⟨(R u32 Z1563 32),Z5247,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2319,Z6302,Z2319,Z2319⟩,⟨(R u121 Z3037 121),Z7191,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z917,(R (R (R Z4287 u48 48) u90 90) u112 112),Z917,Z917⟩,⟨Z1813,(R Z5430 u91 91),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6518,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3255,(R Z7342 u64 64),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R Z7413 u30 30),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R Z4364 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),(R Z5483 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2645,(R Z6553 u30 30),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z274 78),Z3589,(R Z7577 u64 64),(R u78 Z274 78)⟩,⟨Z1153,Z4704,Z1153,Z1153⟩,⟨Z2009,(R (R Z5796 u48 48) u112 112),Z2009,Z2009⟩,⟨(R u53 Z2760 53),(R Z6819 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z621 u14 14),Z3783,Z7727,(R Z621 u14 14)⟩,⟨Z1410,Z5107,Z1410,Z1410⟩,⟨Z2204,(R Z6064 u30 30),Z2204,Z2204⟩,⟨(R u121 Z2930 121),(R Z6970 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z741,Z4104,(R Z7842 u64 64),Z741⟩,⟨(R Z1605 u91 91),(R (R Z5318 u90 90) u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6370,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3093,Z7239,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3388,(R Z7445 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,Z4484,Z1023,Z1023⟩,⟨(R u117 Z1909 117),Z5526,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2691 u56 56),Z6594,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z323,Z3637,(R Z7622 u64 64),Z323⟩,⟨Z1176,(R (R (R Z4945 u48 48) u90 90) u112 112),Z1176,Z1176⟩,⟨Z2030,(R (R Z5838 u48 48) u112 112),Z2030,Z2030⟩,⟨(R u53 Z2818 53),Z6853,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z3809,(R (R Z7747 u30 30) u64 64),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1475,Z5164,Z1475,Z1475⟩,⟨Z2235,Z6189,Z2235,Z2235⟩,⟨Z2946,Z7005,Z2946,Z2946⟩⟩,⟨⟨Z757,Z4167,Z757,Z757⟩,⟨(R u65 Z1700 65),(R (R (R Z5366 u48 48) u90 90) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2417,Z6430,Z2417,Z2417⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7262,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3471,Z7480,(R u4 Z158 4)⟩,⟨(R Z1097 u30 30),Z4552,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1942,Z5661,Z1942,Z1942⟩,⟨(R u120 Z2710 120),Z6654,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u4 Z352 4),Z3692,Z7657,(R u4 Z352 4)⟩,⟨(R u120 Z1221 120),Z5010,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2083,Z5903,Z2083,Z2083⟩,⟨(R u120 Z2891 120),Z6909,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z705,Z3866,(R (R Z7768 u30 30) u64 64),Z705⟩,⟨(R u78 Z1546 78),Z5192,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u106 Z2270 106),Z6250,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3002 57),Z7176,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z864,(R (R Z4228 u48 48) u112 112),Z864,Z864⟩,⟨Z1765,(R (R (R Z5400 u48 48) u90 90) u112 112),Z1765,Z1765⟩,⟨Z2447,(R Z6489 u64 64),Z2447,Z2447⟩,⟨Z3208,Z7296,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3538,(R Z7523 u30 30),(R u65 Z212 65)⟩,⟨Z1124,Z4648,Z1124,Z1124⟩,⟨Z1977,Z5723,Z1977,Z1977⟩,⟨(R u117 Z2739 117),Z6728,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z514,Z3737,(R (R Z7696 u30 30) u64 64),Z514⟩,⟨Z1347,Z5064,Z1347,Z1347⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6006,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u120 Z2907 120),Z6934,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z721,(R Z3914 u91 91),Z7809,Z721⟩,⟨Z1567,(R (R Z5261 u48 48) u112 112),Z1567,Z1567⟩,⟨Z2323,Z6314,Z2323,Z2323⟩,⟨Z3060,Z7196,Z3060,Z3060⟩⟩,⟨⟨Z941,(R Z4303 u90 90),Z941,Z941⟩,⟨Z1817,(R Z5449 u91 91),Z1817,Z1817⟩,⟨Z2576,(R Z6529 u64 64),Z2576,Z2576⟩,⟨Z3259,(R Z7352 u64 64),Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3295 120),Z7365,(R u1 Z5 1)⟩,⟨(R Z964 u91 91),(R Z4315 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1828 4),(R Z5456 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2601,(R Z6534 u30 30),Z2601,Z2601⟩⟩,⟨⟨Z225,Z3550,(R Z7551 u64 64),Z225⟩,⟨Z1129,(R (R Z4665 u48 48) u112 112),Z1129,Z1129⟩,⟨Z1985,Z5731,Z1985,Z1985⟩,⟨(R u117 Z2744 117),Z6761,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R (R Z543 u73 73) u76 76) u91 91),Z3745,Z7706,(R (R (R Z543 u73 73) u76 76) u91 91)⟩,⟨Z1364,(R Z5076 u90 90),Z1364,Z1364⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z6026 u64 64),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u57 Z2914 57),Z6940,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z729,Z4056,(R Z7822 u64 64),Z729⟩,⟨Z1572,(R (R Z5292 u48 48) u112 112),Z1572,Z1572⟩,⟨Z2336,Z6334,Z2336,Z2336⟩,⟨(R Z3075 u64 64),(R Z7201 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3359,(R Z7424 u30 30),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z4392,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R (R (R Z5492 u48 48) u91 91) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2660,(R Z6561 u30 30),Z2660,Z2660⟩⟩,⟨⟨Z302,Z3596,Z7585,Z302⟩,⟨Z1160,Z4904,Z1160,Z1160⟩,⟨Z2016,Z5806,Z2016,Z2016⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6831,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u78 Z629 78),Z3791,(R Z7733 u30 30),(R u78 Z629 78)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),Z5127,(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R (R Z1445 u76 76) u91 91) u96 96)⟩,⟨Z2215,Z6078,Z2215,Z2215⟩,⟨(R u121 Z2935 121),Z6983,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z746,(R Z4128 u90 90),(R Z7850 u64 64),Z746⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5326 u90 90) u91 91),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u78 Z2384 78),Z6394,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3098,(R Z7247 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3427,(R (R Z7452 u30 30) u64 64),(R u4 Z147 4)⟩,⟨(R u117 Z1056 117),Z4492,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1919,Z5556,Z1919,Z1919⟩,⟨(R u120 Z2697 120),Z6618,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z332,Z3645,Z7634,Z332⟩,⟨Z1181,Z4971,Z1181,Z1181⟩,⟨(R Z2053 u56 56),(R (R Z5845 u48 48) u112 112),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6871,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u78 Z688 78),Z3837,(R Z7755 u30 30),(R u78 Z688 78)⟩,⟨Z1484,Z5171,Z1484,Z1484⟩,⟨Z2240,Z6206,Z2240,Z2240⟩,⟨(R u57 Z2953 57),(R Z7021 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z786 78),Z4185,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1734 u42 42),(R Z5387 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2423 u48 48),Z6450,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3158,(R Z7277 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3491,(R Z7487 u64 64),(R u68 Z170 68)⟩,⟨Z1104,Z4600,Z1104,Z1104⟩,⟨Z1962,(R (R Z5688 u48 48) u112 112),Z1962,Z1962⟩,⟨(R u53 Z2724 53),Z6678,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3721,(R Z7677 u64 64),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R (R Z5029 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5970,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u120 Z2896 120),Z6915,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z710,Z3876,Z7784,Z710⟩,⟨(R u32 Z1556 32),(R (R (R Z5215 u48 48) u91 91) u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2295,Z6270,Z2295,Z2295⟩,⟨(R u57 Z3013 57),Z7182,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z897,Z4251,Z897,Z897⟩,⟨Z1788,(R Z5411 u90 90),Z1788,Z1788⟩,⟨(R Z2452 u112 112),(R Z6494 u30 30),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨(R Z3234 u64 64),Z7302,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3319,(R Z7394 u64 64),(R u1 Z12 1)⟩,⟨(R Z969 u91 91),(R Z4336 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1836 4),(R Z5473 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2610,(R Z6540 u30 30),Z2610,Z2610⟩⟩,⟨⟨(R Z253 u14 14),Z3568,Z7561,(R Z253 u14 14)⟩,⟨Z1135,(R (R Z4672 u48 48) u112 112),Z1135,Z1135⟩,⟨Z1999,(R (R Z5736 u48 48) u112 112),Z1999,Z1999⟩,⟨(R u117 Z2749 117),Z6782,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3754,Z7715,(R u4 Z555 4)⟩,⟨Z1394,(R Z5087 u90 90),Z1394,Z1394⟩,⟨Z2190,Z6042,Z2190,Z2190⟩,⟨(R u57 Z2920 57),Z6944,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z734,Z4068,Z7827,Z734⟩,⟨Z1595,(R (R Z5297 u48 48) u112 112),Z1595,Z1595⟩,⟨Z2346,(R Z6346 u64 64),Z2346,Z2346⟩,⟨Z3086,Z7221,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3376,(R Z7434 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z4400,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R Z5498 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2665,(R (R Z6567 u30 30) u64 64),Z2665,Z2665⟩⟩,⟨⟨Z307,Z3616,(R (R Z7596 u30 30) u64 64),Z307⟩,⟨Z1165,(R Z4921 u90 90),Z1165,Z1165⟩,⟨Z2023,(R (R Z5818 u48 48) u112 112),Z2023,Z2023⟩,⟨(R u117 Z2785 117),(R Z6839 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z639,Z3797,(R Z7737 u30 30),Z639⟩,⟨Z1464,Z5136,Z1464,Z1464⟩,⟨Z2222,Z6094,Z2222,Z2222⟩,⟨(R u121 Z2939 121),Z6989,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z750,Z4143,Z750,Z750⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5352 u90 90),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u78 Z2394 78),(R Z6409 u30 30),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3102,(R Z7252 u30 30),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3443,Z7458,(R u4 Z151 4)⟩,⟨(R u117 Z1064 117),Z4512,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,(R (R Z5567 u48 48) u112 112),Z1931,Z1931⟩,⟨Z2701,Z6630,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z339 4),Z3682,(R Z7643 u30 30),(R u4 Z339 4)⟩,⟨(R u32 Z1190 32),Z5000,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u120 Z2059 120),(R (R Z5852 u48 48) u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u117 Z2843 117),(R Z6882 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3854,(R Z7760 u30 30),(R u78 Z692 78)⟩,⟨Z1495,(R (R Z5176 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2252,Z6224,Z2252,Z2252⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7030 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4196 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1743 106),(R Z5391 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2440,Z6462,Z2440,Z2440⟩,⟨(R (R Z3182 u30 30) u64 64),Z7284,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3501,(R Z7511 u64 64),(R u1 Z176 1)⟩,⟨Z1113,Z4620,Z1113,Z1113⟩,⟨Z1968,Z5693,Z1968,Z1968⟩,⟨(R u53 Z2729 53),Z6694,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3726,(R Z7687 u64 64),(R u68 Z377 68)⟩,⟨Z1290,(R (R Z5039 u48 48) u112 112),Z1290,Z1290⟩,⟨(R u121 Z2126 121),Z5986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u120 Z2900 120),(R Z6922 u30 30),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z714,Z3880,Z7792,Z714⟩,⟨(R u32 Z1560 32),Z5223,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2310,Z6286,Z2310,Z2310⟩,⟨(R u121 Z3027 121),Z7186,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z4268 u90 90),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨Z1802,(R Z5422 u91 91),Z1802,Z1802⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6506,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3243,(R Z7306 u64 64),Z3243,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,(R Z7401 u30 30),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R Z4352 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R Z5479 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2634,(R Z6546 u30 30),Z2634,Z2634⟩⟩,⟨⟨Z264,Z3575,Z7567,Z264⟩,⟨Z1141,Z4688,Z1141,Z1141⟩,⟨Z2005,(R (R Z5789 u48 48) u112 112),Z2005,Z2005⟩,⟨Z2753,(R Z6796 u30 30),Z2753,Z2753⟩⟩,⟨⟨Z599,Z3776,(R Z7722 u64 64),Z599⟩,⟨(R u32 Z1401 32),Z5103,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2196,Z6058,Z2196,Z2196⟩,⟨(R u57 Z2927 57),(R Z6958 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z738,Z4092,Z7835,Z738⟩,⟨(R (R Z1602 u91 91) u96 96),Z5312,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6358,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3090,Z7235,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3384,Z7441,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),Z4419,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),(R Z5507 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2675,Z6578,Z2675,Z2675⟩⟩,⟨⟨Z317,Z3632,(R Z7604 u64 64),Z317⟩,⟨Z1172,Z4936,Z1172,Z1172⟩,⟨Z2027,Z5831,Z2027,Z2027⟩,⟨(R u117 Z2789 117),(R Z6844 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3803,(R Z7742 u30 30),(R u78 Z680 78)⟩,⟨(R Z1472 u30 30),(R (R Z5158 u48 48) u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2230,Z6178,Z2230,Z2230⟩,⟨(R u121 Z2943 121),(R Z6997 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z754,(R (R Z4161 u48 48) u112 112),Z754,Z754⟩,⟨(R u65 Z1689 65),(R Z5362 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2414,Z6418,Z2414,Z2414⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7259,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3465,(R Z7473 u64 64),(R u4 Z155 4)⟩,⟨Z1070,Z4532,Z1070,Z1070⟩,⟨Z1939,Z5576,Z1939,Z1939⟩,⟨Z2706,(R Z6649 u64 64),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z346 4),Z3689,(R Z7650 u30 30),(R u4 Z346 4)⟩,⟨(R u120 Z1212 120),Z5006,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2068 120),Z5866,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u117 Z2847 117),Z6906,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 (R u74 Z697 74) 78),Z3861,(R (R Z7765 u30 30) u64 64),(R u78 (R u74 Z697 74) 78)⟩,⟨Z1499,Z5186,Z1499,Z1499⟩,⟨(R Z2266 u42 42),Z6234,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z2999,(R Z7035 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z851 65),Z4212,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1752 106),(R Z5396 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2444,Z6478,Z2444,Z2444⟩,⟨Z3205,(R Z7291 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3528,Z7518,(R u65 Z206 65)⟩,⟨Z1121,Z4628,Z1121,Z1121⟩,⟨Z1974,Z5717,Z1974,Z1974⟩,⟨(R u53 Z2736 53),(R Z6708 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3732,(R Z7692 u30 30),(R u1 Z398 1)⟩,⟨(R (R Z1313 u10 10) u30 30),Z5046,(R (R Z1313 u10 10) u30 30),(R (R Z1313 u10 10) u30 30)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z5994,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u120 Z2904 120),Z6928,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z718,Z3884,Z7803,Z718⟩,⟨Z1564,(R (R Z5251 u48 48) u112 112),Z1564,Z1564⟩,⟨Z2320,Z6306,Z2320,Z2320⟩,⟨(R u121 Z3039 121),(R Z7192 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z935,(R (R (R Z4288 u48 48) u90 90) u112 112),Z935,Z935⟩,⟨Z1814,(R Z5443 u91 91),Z1814,Z1814⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6521,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3256,(R Z7343 u30 30),Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,Z7418,(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R Z4367 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R Z5485 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2648,(R Z6554 u30 30),Z2648,Z2648⟩⟩,⟨⟨(R Z277 u66 66),Z3591,(R Z7578 u30 30),(R Z277 u66 66)⟩,⟨Z1155,Z4708,Z1155,Z1155⟩,⟨Z2010,(R (R Z5797 u48 48) u112 112),Z2010,Z2010⟩,⟨(R u53 Z2761 53),Z6826,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z622 u14 14),Z3784,Z7728,(R Z622 u14 14)⟩,⟨(R u32 Z1413 32),(R (R Z5108 u48 48) u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2207,Z6065,Z2207,Z2207⟩,⟨(R u121 Z2931 121),(R Z6972 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z742,Z4112,Z7843,Z742⟩,⟨(R u32 Z1611 32),(R (R Z5319 u90 90) u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u106 Z2379 106),Z6374,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3094,Z7241,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3390,(R Z7448 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4485 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1911 117),Z5530,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2692 u56 56),(R Z6600 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z327,Z3639,(R Z7626 u64 64),Z327⟩,⟨Z1177,(R Z4949 u90 90),Z1177,Z1177⟩,⟨Z2031,(R (R Z5840 u48 48) u112 112),Z2031,Z2031⟩,⟨(R u53 Z2819 53),(R Z6855 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z3823,(R Z7749 u30 30),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1476,(R (R Z5165 u48 48) u112 112),Z1476,Z1476⟩,⟨Z2236,Z6190,Z2236,Z2236⟩,⟨(R u57 Z2947 57),Z7006,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z758,Z4172,Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z5367 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2418,Z6438,Z2418,Z2418⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7264 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3472,Z7481,(R u68 Z160 68)⟩,⟨(R Z1098 u30 30),Z4592,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1944,(R (R Z5673 u48 48) u112 112),Z1944,Z1944⟩,⟨Z2716,Z6658,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z353 4),Z3696,(R Z7659 u64 64),(R u4 Z353 4)⟩,⟨(R u120 Z1224 120),Z5011,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2095 57),(R Z5914 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2892 120),Z6911,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z706,Z3868,(R Z7775 u64 64),Z706⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5193 u90 90) u91 91),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u106 Z2271 106),(R Z6253 u30 30),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3003 57),Z7177,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z882,Z4232,Z882,Z882⟩,⟨Z1770,(R (R (R Z5401 u48 48) u90 90) u112 112),Z1770,Z1770⟩,⟨(R Z2448 u112 112),(R Z6490 u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3209,(R Z7297 u30 30),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3539,(R Z7527 u30 30),(R u65 Z213 65)⟩,⟨Z1125,(R (R Z4652 u48 48) u112 112),Z1125,Z1125⟩,⟨Z1979,Z5724,Z1979,Z1979⟩,⟨(R u117 Z2740 117),(R Z6730 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z515,Z3738,Z7698,Z515⟩,⟨Z1349,(R (R Z5066 u48 48) u112 112),Z1349,Z1349⟩,⟨(R u106 Z2176 106),Z6010,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u120 Z2908 120),Z6935,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z722,Z3938,Z7810,Z722⟩,⟨Z1568,Z5263,Z1568,Z1568⟩,⟨Z2325,Z6318,Z2325,Z2325⟩,⟨Z3068,Z7197,Z3068,Z3068⟩⟩,⟨⟨Z942,(R Z4308 u90 90),Z942,Z942⟩,⟨Z1818,(R Z5451 u91 91),Z1818,Z1818⟩,⟨Z2581,(R Z6530 u64 64),Z2581,Z2581⟩,⟨Z3260,(R Z7353 u30 30),Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z3301 120),Z7366,(R u1 Z7 1)⟩,⟨Z966,(R Z4316 u91 91),Z966,Z966⟩,⟨(R u4 Z1831 4),(R (R (R Z5457 u48 48) u91 91) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2602,(R Z6536 u30 30),Z2602,Z2602⟩⟩,⟨⟨Z228,Z3563,Z7554,Z228⟩,⟨Z1130,(R (R Z4667 u48 48) u112 112),Z1130,Z1130⟩,⟨Z1986,(R (R Z5732 u48 48) u112 112),Z1986,Z1986⟩,⟨(R u117 Z2745 117),Z6764,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z3749,Z7708,(R (R Z544 u76 76) u91 91)⟩,⟨Z1365,(R Z5080 u90 90),Z1365,Z1365⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6028 u64 64),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u57 Z2916 57),Z6941,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z731,(R Z4060 u90 90),Z7823,Z731⟩,⟨Z1573,(R (R Z5293 u48 48) u112 112),Z1573,Z1573⟩,⟨Z2342,Z6338,Z2342,Z2342⟩,⟨Z3083,Z7212,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3372,Z7428,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u68 Z1002 68),(R (R Z4393 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1865,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1865,Z1865⟩,⟨Z2661,(R Z6562 u30 30),Z2661,Z2661⟩⟩,⟨⟨Z303,Z3613,(R Z7587 u64 64),Z303⟩,⟨Z1161,(R (R Z4914 u48 48) u112 112),Z1161,Z1161⟩,⟨Z2018,Z5809,Z2018,Z2018⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6833,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u78 Z633 78),Z3793,(R Z7734 u30 30),(R u78 Z633 78)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5131 u48 48) u112 112),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2216,Z6082,Z2216,Z2216⟩,⟨(R u121 Z2936 121),Z6985,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z747,Z4133,(R Z7851 u64 64),Z747⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R (R Z5333 u48 48) u90 90) u112 112),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u106 Z2391 106),Z6402,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3099,(R Z7248 u30 30),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3428,Z7455,(R u4 Z148 4)⟩,⟨(R u117 Z1058 117),Z4496,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,(R (R Z5559 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u120 Z2698 120),Z6622,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z333,Z3647,Z7637,Z333⟩,⟨Z1182,(R (R Z4972 u48 48) u112 112),Z1182,Z1182⟩,⟨(R (R Z2054 u48 48) u56 56),(R (R Z5846 u48 48) u112 112),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6873 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z3839,(R Z7756 u30 30),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1485,(R (R Z5172 u48 48) u112 112),Z1485,Z1485⟩,⟨Z2241,Z6210,Z2241,Z2241⟩,⟨(R u57 Z2955 57),Z7024,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z4188,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1735,(R Z5388 u90 90),Z1735,Z1735⟩,⟨(R Z2426 u48 48),(R Z6453 u30 30),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨(R Z3179 u64 64),Z7280,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3495,Z7490,(R u68 Z173 68)⟩,⟨Z1105,Z4604,Z1105,Z1105⟩,⟨Z1963,(R (R Z5690 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u53 Z2725 53),Z6682,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3722,(R Z7681 u64 64),(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),Z5035,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5974,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u120 Z2897 120),(R Z6916 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z711,Z3877,(R Z7786 u64 64),Z711⟩,⟨(R u32 Z1557 32),(R Z5219 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2299,Z6274,Z2299,Z2299⟩,⟨(R u57 Z3014 57),Z7183,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z903,Z4252,Z903,Z903⟩,⟨Z1789,(R Z5415 u90 90),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6497,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3235 u64 64),Z7303,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3321,Z7395,(R u1 Z13 1)⟩,⟨Z970,(R Z4340 u91 91),Z970,Z970⟩,⟨(R u4 Z1837 4),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2611,(R Z6541 u30 30),Z2611,Z2611⟩⟩,⟨⟨(R Z254 u14 14),Z3570,Z7562,(R Z254 u14 14)⟩,⟨Z1136,Z4676,Z1136,Z1136⟩,⟨Z2001,(R (R Z5737 u48 48) u112 112),Z2001,Z2001⟩,⟨(R u117 Z2750 117),(R Z6783 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3756,(R Z7717 u64 64),(R u4 Z563 4)⟩,⟨(R u32 Z1395 32),(R Z5090 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2193,Z6046,Z2193,Z2193⟩,⟨(R u57 Z2921 57),(R Z6945 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z735,Z4076,(R Z7829 u64 64),Z735⟩,⟨Z1599,Z5298,Z1599,Z1599⟩,⟨Z2347,(R Z6348 u64 64),Z2347,Z2347⟩,⟨Z3087,Z7224,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z88,Z3378,Z7435,Z88⟩,⟨(R u68 Z1010 68),Z4404,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1883 53),(R Z5500 u91 91),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2666,(R (R Z6568 u30 30) u64 64),Z2666,Z2666⟩⟩,⟨⟨Z309,Z3619,Z7599,Z309⟩,⟨Z1166,(R (R Z4930 u48 48) u112 112),Z1166,Z1166⟩,⟨Z2024,(R (R Z5820 u48 48) u112 112),Z2024,Z2024⟩,⟨(R u117 Z2786 117),(R Z6840 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z641,Z3799,(R Z7738 u30 30),Z641⟩,⟨(R Z1469 u30 30),Z5137,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2224,(R Z6098 u64 64),Z2224,Z2224⟩,⟨(R u121 Z2940 121),(R Z6991 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z751,Z4144,Z751,Z751⟩,⟨Z1659,(R Z5355 u90 90),Z1659,Z1659⟩,⟨Z2401,(R Z6410 u30 30),Z2401,Z2401⟩,⟨Z3103,(R Z7253 u30 30),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3445,(R Z7460 u64 64),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),Z4520,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1933,(R (R Z5569 u48 48) u112 112),Z1933,Z1933⟩,⟨(R u120 Z2703 120),Z6634,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3683,(R Z7647 u30 30),(R u4 Z340 4)⟩,⟨(R u32 Z1193 32),Z5003,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2060,Z5854,Z2060,Z2060⟩,⟨(R u117 Z2844 117),(R Z6883 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z694 78),Z3858,(R (R Z7762 u30 30) u64 64),(R u78 Z694 78)⟩,⟨Z1496,(R (R Z5177 u48 48) u112 112),Z1496,Z1496⟩,⟨(R (R Z2263 u42 42) u48 48),Z6226,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u121 Z2977 121),Z7031,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4199,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R Z5392 u90 90),Z1744,Z1744⟩,⟨Z2441,Z6466,Z2441,Z2441⟩,⟨(R Z3183 u30 30),Z7287,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3503,(R Z7512 u30 30),(R u1 Z180 1)⟩,⟨Z1114,(R (R Z4621 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1971,Z5697,Z1971,Z1971⟩,⟨(R u53 Z2731 53),(R Z6698 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3727,(R Z7688 u30 30),(R u68 Z378 68)⟩,⟨(R (R Z1309 u10 10) u30 30),(R (R Z5040 u48 48) u112 112),(R (R Z1309 u10 10) u30 30),(R (R Z1309 u10 10) u30 30)⟩,⟨(R u106 Z2164 106),(R Z5989 u30 30),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u120 Z2901 120),Z6923,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z715,Z3881,(R Z7793 u64 64),Z715⟩,⟨(R u32 Z1561 32),(R (R Z5228 u48 48) u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2316,Z6294,Z2316,Z2316⟩,⟨(R u121 Z3028 121),(R Z7187 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z4284 u90 90),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1803,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1803,Z1803⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6510,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3244,Z7329,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3339,Z7408,(R u1 Z17 1)⟩,⟨(R u4 Z980 4),(R Z4359 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R Z5480 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2635,(R Z6549 u30 30),Z2635,Z2635⟩⟩,⟨⟨(R u78 Z268 78),Z3577,(R Z7568 u30 30),(R u78 Z268 78)⟩,⟨Z1146,Z4692,Z1146,Z1146⟩,⟨Z2007,Z5794,Z2007,Z2007⟩,⟨(R u53 Z2758 53),Z6798,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z615,Z3778,Z7724,Z615⟩,⟨Z1404,Z5104,Z1404,Z1404⟩,⟨Z2198,(R Z6061 u30 30),Z2198,Z2198⟩,⟨(R u57 Z2928 57),(R Z6961 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z739,(R (R Z4096 u48 48) u112 112),Z7837,Z739⟩,⟨(R Z1603 u96 96),(R (R Z5315 u90 90) u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z6361 u30 30),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3091,(R Z7237 u64 64),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3385,(R Z7443 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),Z4420,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),(R Z5508 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2689 u56 56),Z6588,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z321,Z3633,Z7615,Z321⟩,⟨Z1174,(R (R Z4937 u90 90) u91 91),Z1174,Z1174⟩,⟨Z2028,Z5835,Z2028,Z2028⟩,⟨Z2806,(R Z6845 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z681 78),Z3806,(R Z7744 u30 30),(R u78 Z681 78)⟩,⟨Z1473,Z5162,Z1473,Z1473⟩,⟨Z2232,Z6182,Z2232,Z2232⟩,⟨(R u121 Z2944 121),(R Z6998 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z755,(R (R Z4163 u48 48) u112 112),Z755,Z755⟩,⟨(R u65 Z1692 65),(R Z5364 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2415,Z6422,Z2415,Z2415⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7260,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3469,Z7476,(R u4 Z156 4)⟩,⟨Z1076,Z4544,Z1076,Z1076⟩,⟨Z1940,Z5586,Z1940,Z1940⟩,⟨Z2707,(R Z6650 u64 64),Z2707,Z2707⟩⟩,⟨⟨(R u4 Z347 4),Z3690,(R (R Z7651 u30 30) u64 64),(R u4 Z347 4)⟩,⟨(R u120 Z1215 120),Z5007,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u120 Z2072 120),Z5868,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u117 Z2848 117),(R Z6907 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z698 78),Z3862,(R Z7766 u30 30),(R u78 Z698 78)⟩,⟨(R u78 Z1534 78),Z5190,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2267 u48 48),Z6238,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3000 57),(R Z7036 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4220,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1755 106),(R (R (R Z5397 u48 48) u90 90) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2445,Z6482,Z2445,Z2445⟩,⟨Z3206,(R Z7292 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3531,(R Z7521 u64 64),(R u65 Z207 65)⟩,⟨Z1122,Z4632,Z1122,Z1122⟩,⟨Z1975,(R (R Z5718 u48 48) u112 112),Z1975,Z1975⟩,⟨(R u117 Z2737 117),(R Z6710 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z493,Z3733,(R Z7693 u30 30),Z493⟩,⟨(R (R Z1314 u10 10) u30 30),Z5059,(R (R Z1314 u10 10) u30 30),(R (R Z1314 u10 10) u30 30)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5998,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u120 Z2905 120),Z6929,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z719,Z3885,Z7805,Z719⟩,⟨Z1565,Z5256,Z1565,Z1565⟩,⟨Z2321,(R Z6309 u30 30),Z2321,Z2321⟩,⟨(R Z3050 u91 91),Z7193,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z938,(R Z4292 u90 90),Z938,Z938⟩,⟨Z1815,(R Z5446 u91 91),Z1815,Z1815⟩,⟨Z2560,Z6522,Z2560,Z2560⟩,⟨Z3257,Z7344,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,Z7420,(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R Z4368 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R (R (R Z5488 u48 48) u91 91) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2649,(R Z6556 u30 30),Z2649,Z2649⟩⟩,⟨⟨Z281,Z3593,Z7579,Z281⟩,⟨Z1156,Z4724,Z1156,Z1156⟩,⟨Z2012,(R (R Z5799 u48 48) u112 112),Z2012,Z2012⟩,⟨(R u53 Z2762 53),(R Z6828 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z623 u14 14),Z3786,(R Z7729 u64 64),(R Z623 u14 14)⟩,⟨(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),Z5110,(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96)⟩,⟨Z2208,Z6066,Z2208,Z2208⟩,⟨(R u121 Z2932 121),Z6976,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z743,Z4116,(R Z7845 u64 64),Z743⟩,⟨(R u32 Z1612 32),(R (R (R (R Z5320 u48 48) u90 90) u91 91) u112 112),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u106 Z2380 106),Z6378,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3095,Z7242,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3422,(R Z7449 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4487 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),Z5531,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2693 120),Z6602,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z328,Z3641,(R Z7629 u64 64),Z328⟩,⟨Z1178,(R Z4951 u90 90),Z1178,Z1178⟩,⟨Z2034,(R (R Z5841 u48 48) u112 112),Z2034,Z2034⟩,⟨(R u53 Z2820 53),Z6860,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z3830,(R Z7751 u30 30),(R u78 (R u74 Z685 74) 78)⟩,⟨Z1478,Z5167,Z1478,Z1478⟩,⟨Z2237,(R Z6193 u30 30),Z2237,Z2237⟩,⟨(R u57 Z2948 57),(R Z7008 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u32 Z764 32),Z4179,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1706,(R Z5370 u90 90),Z1706,Z1706⟩,⟨Z2419,Z6442,Z2419,Z2419⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7269,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3475,Z7483,(R u68 Z162 68)⟩,⟨(R Z1100 u30 30),(R (R Z4593 u48 48) u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1954,(R (R Z5680 u48 48) u112 112),Z1954,Z1954⟩,⟨(R u53 Z2721 53),Z6662,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3716,(R Z7666 u64 64),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),Z5021,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2097 57),Z5954,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u120 Z2893 120),Z6912,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z707,Z3873,Z7778,Z707⟩,⟨Z1553,(R (R (R Z5201 u48 48) u90 90) u112 112),Z1553,Z1553⟩,⟨Z2276,(R Z6254 u30 30),Z2276,Z2276⟩,⟨(R u57 Z3010 57),(R Z7178 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z885,Z4236,Z885,Z885⟩,⟨Z1771,(R (R (R Z5402 u48 48) u90 90) u112 112),Z1771,Z1771⟩,⟨(R Z2449 u112 112),(R Z6491 u64 64),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3211,Z7298,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3540,(R Z7528 u30 30),(R u65 Z214 65)⟩,⟨Z1126,(R (R Z4653 u48 48) u112 112),Z1126,Z1126⟩,⟨Z1981,(R (R Z5725 u48 48) u112 112),Z1981,Z1981⟩,⟨(R u117 Z2741 117),Z6748,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z517,Z3739,Z7699,Z517⟩,⟨Z1358,Z5070,Z1358,Z1358⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6014,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u120 Z2909 120),(R Z6936 u30 30),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z723,Z3950,Z7812,Z723⟩,⟨Z1569,(R (R Z5278 u48 48) u112 112),Z1569,Z1569⟩,⟨Z2328,Z6322,Z2328,Z2328⟩,⟨Z3072,Z7198,Z3072,Z3072⟩⟩,⟨⟨Z944,(R Z4309 u90 90),Z944,Z944⟩,⟨(R u4 Z1822 4),(R Z5452 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2582,(R Z6531 u64 64),Z2582,Z2582⟩,⟨Z3261,(R Z7359 u30 30),Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3313 u96 96) u112 112),Z7367,(R u1 Z8 1)⟩,⟨(R Z967 u91 91),(R Z4324 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5461 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2607,(R Z6537 u30 30),Z2607,Z2607⟩⟩,⟨⟨(R Z249 u14 14),Z3564,(R Z7556 u64 64),(R Z249 u14 14)⟩,⟨Z1132,(R (R Z4668 u48 48) u112 112),Z1132,Z1132⟩,⟨Z1995,(R (R Z5733 u48 48) u112 112),Z1995,Z1995⟩,⟨(R u117 Z2747 117),Z6767,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3750,Z7712,(R u4 Z551 4)⟩,⟨Z1366,(R (R (R Z5081 u48 48) u90 90) u112 112),Z1366,Z1366⟩,⟨(R u106 Z2183 106),Z6034,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2917 57),Z6942,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z732,(R Z4064 u91 91),Z7825,Z732⟩,⟨Z1593,(R (R Z5295 u48 48) u112 112),Z1593,Z1593⟩,⟨Z2344,Z6340,Z2344,Z2344⟩,⟨Z3084,Z7216,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3373,Z7431,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4395 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,(R Z5494 u91 91),Z1871,Z1871⟩,⟨Z2662,(R (R Z6565 u30 30) u64 64),Z2662,Z2662⟩⟩,⟨⟨Z304,Z3614,(R Z7588 u30 30),Z304⟩,⟨Z1163,Z4919,Z1163,Z1163⟩,⟨Z2021,Z5816,Z2021,Z2021⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6835,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u78 Z634 78),Z3794,(R Z7735 u30 30),(R u78 Z634 78)⟩,⟨Z1447,Z5133,Z1447,Z1447⟩,⟨Z2220,Z6086,Z2220,Z2220⟩,⟨(R u121 Z2937 121),Z6986,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z748,Z4135,(R Z7852 u64 64),Z748⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5337 u90 90),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6406,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3100,(R Z7250 u30 30),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3430,Z7456,(R u4 Z149 4)⟩,⟨(R u117 Z1059 117),Z4504,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1928,Z5564,Z1928,Z1928⟩,⟨(R u120 Z2699 120),(R Z6626 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z334,Z3649,Z7640,Z334⟩,⟨(R u32 Z1184 32),Z4978,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z5850 u48 48) u112 112),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6877 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z3840,(R (R Z7758 u30 30) u64 64),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1487,(R (R Z5173 u48 48) u112 112),Z1487,Z1487⟩,⟨Z2242,Z6214,Z2242,Z2242⟩,⟨(R u121 Z2973 121),(R Z7026 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z811,(R Z4192 u90 90),Z811,Z811⟩,⟨(R Z1736 u42 42),(R Z5389 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2438,(R Z6454 u30 30),Z2438,Z2438⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7282 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3498,(R Z7500 u64 64),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1108,Z4612,Z1108,Z1108⟩,⟨Z1965,(R (R Z5691 u48 48) u112 112),Z1965,Z1965⟩,⟨(R u53 Z2726 53),(R Z6686 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3724,(R Z7684 u64 64),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R (R Z5036 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),Z5978,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 Z2898 120),Z6917,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z712,Z3878,(R Z7790 u64 64),Z712⟩,⟨(R u32 Z1558 32),(R Z5220 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2302,Z6278,Z2302,Z2302⟩,⟨(R u57 Z3015 57),Z7184,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R (R Z4256 u90 90) u91 91),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨Z1790,(R Z5416 u90 90),Z1790,Z1790⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6498,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3237,Z7304,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3331,(R Z7396 u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R Z5476 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,(R Z6542 u30 30),Z2613,Z2613⟩⟩,⟨⟨(R u78 Z262 78),Z3572,(R Z7565 u64 64),(R u78 Z262 78)⟩,⟨Z1137,Z4683,Z1137,Z1137⟩,⟨Z2003,Z5742,Z2003,Z2003⟩,⟨(R u117 Z2751 117),Z6790,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3763,Z7719,(R u4 Z564 4)⟩,⟨Z1398,(R (R (R Z5095 u48 48) u91 91) u112 112),Z1398,Z1398⟩,⟨Z2194,Z6050,Z2194,Z2194⟩,⟨(R u57 Z2922 57),(R Z6949 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z736,Z4080,(R Z7831 u64 64),Z736⟩,⟨(R (R Z1600 u91 91) u96 96),Z5302,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2348,Z6350,Z2348,Z2348⟩,⟨Z3088,(R Z7226 u64 64),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3380,Z7438,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),Z4412,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),(R Z5502 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2668,Z6570,Z2668,Z2668⟩⟩,⟨⟨Z315,Z3620,Z7601,Z315⟩,⟨Z1167,Z4931,Z1167,Z1167⟩,⟨Z2025,(R (R Z5821 u48 48) u112 112),Z2025,Z2025⟩,⟨(R u117 Z2787 117),(R Z6842 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z651 u73 73),Z3800,(R Z7739 u30 30),(R Z651 u73 73)⟩,⟨(R Z1470 u30 30),(R (R Z5141 u48 48) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2225,(R Z6100 u64 64),Z2225,Z2225⟩,⟨(R u121 Z2941 121),(R Z6992 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z752,Z4148,Z752,Z752⟩,⟨(R u1 Z1663 1),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2412,Z6414,Z2412,Z2412⟩,⟨Z3104,(R Z7254 u30 30),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3446,Z7469,(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),Z4524,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1935,(R (R Z5570 u48 48) u112 112),Z1935,Z1935⟩,⟨(R u120 Z2704 120),Z6642,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3684,(R Z7648 u30 30),(R u4 Z341 4)⟩,⟨(R u32 Z1196 32),Z5004,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u120 Z2062 120),Z5856,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u117 Z2845 117),Z6901,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z3859,(R Z7763 u30 30),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1497,Z5182,Z1497,Z1497⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6230 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7033 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4200,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1746 106),(R Z5394 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2442,Z6470,Z2442,Z2442⟩,⟨Z3199,(R Z7289 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3505,Z7513,(R u1 Z186 1)⟩,⟨Z1117,(R (R Z4623 u48 48) u112 112),Z1117,Z1117⟩,⟨Z1972,Z5700,Z1972,Z1972⟩,⟨(R u53 Z2732 53),(R Z6700 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3729,(R Z7690 u30 30),(R u68 Z379 68)⟩,⟨(R Z1310 u30 30),(R (R Z5041 u48 48) u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z5990 u30 30),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u120 Z2902 120),Z6924,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z716,Z3882,(R Z7795 u64 64),Z716⟩,⟨(R u32 Z1562 32),Z5234,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2318,Z6298,Z2318,Z2318⟩,⟨(R u121 Z3036 121),Z7190,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R (R (R Z4285 u48 48) u90 90) u112 112),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨Z1808,(R Z5429 u91 91),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6514,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3247,Z7340,Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3341,Z7412,(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z4360 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R (R (R Z5481 u48 48) u91 91) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2639,(R Z6550 u30 30),Z2639,Z2639⟩⟩,⟨⟨(R u78 Z269 78),Z3579,Z7575,(R u78 Z269 78)⟩,⟨Z1151,Z4700,Z1151,Z1151⟩,⟨Z2008,Z5795,Z2008,Z2008⟩,⟨(R u53 Z2759 53),(R Z6805 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z620 u14 14),Z3780,(R Z7726 u64 64),(R Z620 u14 14)⟩,⟨(R u32 Z1407 32),Z5106,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2202,(R Z6062 u30 30),Z2202,Z2202⟩,⟨(R u57 Z2929 57),Z6968,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z740,Z4100,(R Z7841 u64 64),Z740⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5316 u90 90) u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z6362 u30 30),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3092,(R Z7238 u30 30),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3386,(R Z7444 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1018,Z4472,Z1018,Z1018⟩,⟨(R u117 Z1907 117),(R (R Z5525 u48 48) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2690,Z6592,Z2690,Z2690⟩⟩,⟨⟨Z322,Z3635,(R Z7617 u64 64),Z322⟩,⟨Z1175,(R Z4941 u90 90),Z1175,Z1175⟩,⟨Z2029,Z5837,Z2029,Z2029⟩,⟨(R u53 Z2817 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z682 78),Z3808,(R Z7745 u30 30),(R u78 Z682 78)⟩,⟨Z1474,Z5163,Z1474,Z1474⟩,⟨Z2233,Z6186,Z2233,Z2233⟩,⟨(R u121 Z2945 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z756,(R (R Z4164 u48 48) u112 112),Z756,Z756⟩,⟨(R u65 Z1698 65),(R Z5365 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2416,Z6426,Z2416,Z2416⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7261,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3470,(R Z7478 u64 64),(R u4 Z157 4)⟩,⟨Z1088,Z4548,Z1088,Z1088⟩,⟨Z1941,(R (R Z5656 u48 48) u112 112),Z1941,Z1941⟩,⟨(R u120 Z2709 120),(R Z6652 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u4 Z351 4),Z3691,Z7654,(R u4 Z351 4)⟩,⟨(R u120 Z1218 120),Z5009,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2078 u112 112),Z5872,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u120 Z2890 120),Z6908,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u78 Z702 78),Z3863,(R (R Z7767 u30 30) u64 64),(R u78 Z702 78)⟩,⟨(R u78 Z1536 78),Z5191,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6242,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 Z3001 57),Z7173,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z859,Z4224,Z859,Z859⟩,⟨(R Z1761 u66 66),(R (R (R Z5398 u48 48) u90 90) u112 112),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2446,Z6486,Z2446,Z2446⟩,⟨Z3207,Z7295,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3534,(R Z7522 u30 30),(R u65 Z208 65)⟩,⟨Z1123,Z4640,Z1123,Z1123⟩,⟨Z1976,Z5722,Z1976,Z1976⟩,⟨(R u117 Z2738 117),(R Z6712 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z512,Z3735,(R Z7694 u30 30),Z512⟩,⟨Z1346,Z5061,Z1346,Z1346⟩,⟨(R u106 Z2173 106),Z6002,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u120 Z2906 120),(R Z6931 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z720,Z3886,Z7806,Z720⟩,⟨Z1566,Z5257,Z1566,Z1566⟩,⟨Z2322,(R Z6310 u30 30),Z2322,Z2322⟩,⟨Z3052,Z7194,Z3052,Z3052⟩⟩,⟨⟨Z940,(R Z4296 u90 90),Z940,Z940⟩,⟨Z1816,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1816,Z1816⟩,⟨Z2575,Z6526,Z2575,Z2575⟩,⟨Z3258,Z7350,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3355,(R Z7422 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4380,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2658,(R Z6557 u30 30),Z2658,Z2658⟩⟩,⟨⟨Z290,Z3594,Z7581,Z290⟩,⟨Z1157,Z4728,Z1157,Z1157⟩,⟨Z2013,(R (R Z5800 u48 48) u112 112),Z2013,Z2013⟩,⟨(R u53 Z2763 53),(R Z6829 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z627 78),Z3787,Z7730,(R u78 Z627 78)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96),Z5112,(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96)⟩,⟨Z2210,Z6070,Z2210,Z2210⟩,⟨(R u121 Z2933 121),(R Z6981 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z744,Z4120,Z7846,Z744⟩,⟨(R u32 Z1614 32),(R (R Z5324 u90 90) u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6382,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3096,Z7243,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3424,(R Z7450 u30 30),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R (R Z4488 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),(R (R Z5535 u48 48) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2694,Z6606,Z2694,Z2694⟩⟩,⟨⟨Z329,Z3642,(R Z7631 u64 64),Z329⟩,⟨Z1179,(R (R (R Z4959 u48 48) u91 91) u112 112),Z1179,Z1179⟩,⟨(R (R Z2051 u48 48) u56 56),(R (R Z5842 u48 48) u112 112),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u53 Z2821 53),(R Z6862 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3833,(R (R Z7753 u30 30) u64 64),(R u78 Z686 78)⟩,⟨Z1479,Z5169,Z1479,Z1479⟩,⟨Z2238,(R Z6194 u30 30),Z2238,Z2238⟩,⟨(R u57 Z2950 57),(R Z7015 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u32 Z766 32),Z4180,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1712,(R Z5372 u90 90),Z1712,Z1712⟩,⟨Z2420,(R Z6446 u64 64),Z2420,Z2420⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7274,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3488,(R Z7485 u64 64),(R u68 Z163 68)⟩,⟨(R Z1101 u30 30),(R (R Z4595 u48 48) u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1957,Z5685,Z1957,Z1957⟩,⟨(R u53 Z2722 53),Z6666,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3718,(R Z7672 u64 64),(R u68 Z365 68)⟩,⟨Z1235,(R (R Z5022 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z5962,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u120 Z2894 120),Z6913,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z708,Z3874,Z7779,Z708⟩,⟨(R u32 Z1554 32),(R Z5207 u90 90),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u106 Z2282 106),Z6262,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3011 57),Z7179,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z887,Z4244,Z887,Z887⟩,⟨Z1782,(R Z5407 u90 90),Z1782,Z1782⟩,⟨(R Z2450 u112 112),(R Z6492 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨(R Z3232 u64 64),Z7299,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3543,(R (R Z7530 u30 30) u64 64),(R u65 Z218 65)⟩,⟨Z1127,(R (R Z4656 u48 48) u112 112),Z1127,Z1127⟩,⟨Z1982,Z5726,Z1982,Z1982⟩,⟨(R u117 Z2742 117),Z6749,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z518,Z3741,Z7702,Z518⟩,⟨Z1362,Z5071,Z1362,Z1362⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6018,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u120 Z2910 120),Z6937,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z724,Z4052,Z7818,Z724⟩,⟨Z1570,Z5283,Z1570,Z1570⟩,⟨Z2330,Z6326,Z2330,Z2330⟩,⟨(R Z3073 u64 64),Z7199,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z950,(R Z4311 u90 90),Z950,Z950⟩,⟨(R u4 Z1825 4),(R Z5453 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2585,(R Z6532 u64 64),Z2585,Z2585⟩,⟨Z3263,(R (R Z7361 u30 30) u64 64),Z3263,Z3263⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39287 ok39287)
