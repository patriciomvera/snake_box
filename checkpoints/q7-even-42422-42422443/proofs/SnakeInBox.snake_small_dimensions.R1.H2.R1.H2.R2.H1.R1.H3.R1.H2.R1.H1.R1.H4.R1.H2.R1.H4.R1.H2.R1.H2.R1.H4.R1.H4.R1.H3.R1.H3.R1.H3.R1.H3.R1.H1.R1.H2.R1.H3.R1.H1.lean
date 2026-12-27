import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s22057 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 139649520484396) (lf 155659) (lf 155659)) (node (lf 105015240155279) (lf 1130507971215212582) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976533143) (lf 7969840201240773361690) (lf 122609976533143) (lf 122609976533143)) (lf 1121531563521933528)) (node (node (lf 9731956877) (lf 136354072559706) (lf 9731956877) (lf 9731956877)) (node (lf 16711622825) (lf 7010402336126691033100) (lf 16711622825) (lf 16711622825)) (node (lf 8389369933) (lf 8191237164420267802660) (lf 8389369933) (lf 8389369933)) (lf 3260709)) (node (node (lf 50031738707987) (lf 9298167937122211463254) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 8117540246923703418892) (lf 14161600707) (lf 14161600707)) (lf 195720318353476) (lf 3424615)) (node (node (lf 3825541157) (lf 1022424877485293588) (lf 3825541157) (lf 3825541157)) (node (lf 121509793849485) (lf 7010609506107596963860) (lf 121509793849485) (lf 121509793849485)) (lf 1958095) (lf 2064508))) (node (node (node (lf 1253521) (lf 113261375242286) (lf 1253521) (lf 1253521)) (node (lf 11879702701) (lf 1130524464560963632) (lf 11879702701) (lf 11879702701)) (node (lf 136904298930391) (lf 7010510433512864399392) (lf 136904298930391) (lf 136904298930391)) (lf 8389369917)) (node (node (lf 14161191059) (lf 9371873831031705026614) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 7969669056758351577100) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701911) (lf 8191237165519779430438) (lf 69825498701911) (lf 69825498701911)) (lf 3227961)) (node (node (lf 6241345549) (lf 9372081032898448162936) (lf 6241345549) (lf 6241345549)) (node (lf 127008023044291) (lf 7010483402019495477262) (lf 127008023044291) (lf 127008023044291)) (lf 15638257865) (lf 3187075)) (node (node (lf 3154485291) (lf 1022425977131155478) (lf 3154485291) (lf 3154485291)) (node (lf 14966972615) (lf 5903651740395191353366) (lf 14966972615) (lf 14966972615)) (lf 679987) (lf 123157785346106))) (node (node (node (lf 11476787339) (lf 9298167915131978907694) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 1022435875420307518) (lf 12550824083) (lf 12550824083)) (node (lf 104576584816600607743361050) (lf 8117414157129253093408) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1148555360443547838)) (node (node (lf 1252047979033067543) (lf 9371954898024021098554) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 69823216705583) (lf 6936696424625011425292) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699579599) (lf 8117423177522647384120) (lf 140202699579599) (lf 140202699579599)) (lf 3342663)) (node (node (lf 123156108083344) (lf 1022425976460066828) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564270279) (lf 5903651739295679725588) (lf 14564270279) (lf 14564270279)) (lf 1941675) (lf 3277185)) (node (node (lf 26941055082509) (lf 1022439171539320858) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679505) (lf 8191183113528157863958) (lf 1679505) (lf 1679505)) (lf 1728691) (lf 138552290541646))) (node (node (node (lf 1215997189231337482) (lf 123157785346106) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 135802505322647) (lf 1022439174492110918) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321755) (lf 8560280130087163756576) (lf 6510321755) (lf 6510321755)) (lf 3293449)) (node (node (lf 3825475609) (lf 9150548944137946316878) (lf 3825475609) (lf 3825475609)) (node (lf 12819341473) (lf 6936804511016068513804) (lf 12819341473) (lf 12819341473)) (node (lf 123710025212121) (lf 8191246185913173721150) (lf 123710025212121) (lf 123710025212121)) (lf 3342681)) (node (node (lf 10847144907794660253730) (lf 1022424877082640398) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 13893198019) (lf 7969714097152671875092) (lf 13893198019) (lf 13893198019)) (lf 8389500973) (lf 117659421818926)) (node (node (lf 8707655931444491223180) (lf 1022439171941974048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6241689621) (lf 7969714100451206758426) (lf 6241689621) (lf 6241689621)) (lf 16712130775) (lf 138555109113976)))) (node (node (node (node (lf 1204363) (lf 9297996777246626889772) (lf 1204363) (lf 1204363)) (node (lf 105015105872015) (lf 1130524463889874982) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076798002144061571222) (lf 8117450182627737239578) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1121531562716496056)) (node (node (lf 10805715085) (lf 139653010145376) (lf 10805715085) (lf 10805715085)) (node (lf 34638710399003) (lf 5903624713299868942348) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103322218701) (lf 8191147093527231856678) (lf 139103322218701) (lf 139103322218701)) (lf 3375405)) (node (node (lf 119857170497674) (lf 9372062999808240975958) (lf 119857170497674) (lf 119857170497674)) (node (lf 630853) (lf 6124985643284297842702) (lf 630853) (lf 630853)) (lf 13208400242012188368966) (lf 3391851)) (node (node (lf 7046897705) (lf 1130524462681915412) (lf 7046897705) (lf 7046897705)) (node (lf 15906480269) (lf 8191201126827155750932) (lf 15906480269) (lf 15906480269)) (lf 16040911023) (lf 113261912113206))) (node (node (node (lf 1646745) (lf 138550143057966) (lf 1646745) (lf 1646745)) (node (lf 11879702673) (lf 1022424879901212728) (lf 11879702673) (lf 11879702673)) (node (lf 136904298930377) (lf 8191102054232423186464) (lf 136904298930377) (lf 136904298930377)) (lf 1139548161054703836)) (node (node (lf 12013756563) (lf 9298140897932261146678) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 6125012663782550487052) (lf 4094124077) (lf 4094124077)) (node (lf 69825364451407) (lf 8191183127821809025072) (lf 69825364451407) (lf 69825364451407)) (lf 3359035)) (node (node (lf 6241394709) (lf 1022399588180606988) (lf 6241394709) (lf 6241394709)) (node (lf 1035945575462789314) (lf 7969732108252646506510) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16712016073) (lf 3441021)) (node (node (lf 11745468587) (lf 1022439171270885398) (lf 11745468587) (lf 11745468587)) (node (lf 8781650092016033906830) (lf 6051252714582900473878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007267) (lf 139650460008506))) (node (node (node (lf 7453250302387237781643) (lf 9372062977818008420398) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638441930775) (lf 1022439173955239998) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733373595) (lf 8117423164328507850784) (lf 121510733373595) (lf 121510733373595)) (lf 8523849825)) (node (node (lf 100065759912082) (lf 8486466156383682871372) (lf 100065759912082) (lf 100065759912082)) (node (lf 12819325111) (lf 7969714092754625363980) (lf 12819325111) (lf 12819325111)) (node (lf 1144037465621479630) (lf 7969885253729721565240) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3539277)) (node (node (lf 12013838499) (lf 1022439170599796748) (lf 12013838499) (lf 12013838499)) (node (lf 15638012101) (lf 6936669407425293664276) (lf 15638012101) (lf 15638012101)) (lf 1958059) (lf 100067101294636)) (node (node (lf 103915728511147) (lf 1130494776672829472) (lf 103915728511147) (lf 103915728511147)) (node (lf 712787) (lf 8117423158830949711894) (lf 712787) (lf 712787)) (lf 2023543) (lf 136353804124246))) (node (node (node (lf 95667176464522) (lf 117661435084876) (lf 95667176464522) (lf 95667176464522)) (node (lf 9076626847213796245654) (lf 1130524467245318232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 68725718605901) (lf 7010555471708161441828) (lf 68725718605901) (lf 68725718605901)) (lf 3244303)) (node (node (lf 10805780631) (lf 8486484171881704013902) (lf 10805780631) (lf 10805780631)) (node (lf 12685090993) (lf 7010609501709550452748) (lf 12685090993) (lf 12685090993)) (node (lf 123710025179297) (lf 8560280146579838173246) (lf 123710025179297) (lf 123710025179297)) (lf 3473755)) (node (node (lf 127005875298467) (lf 1022438071222370318) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698504331) (lf 7010501419716539875348) (lf 14698504331) (lf 14698504331)) (lf 1941677) (lf 136351119769646)) (node (node (lf 1433647) (lf 1022413883442593828) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 8117306067439661121562) (lf 1761367) (lf 1761367)) (lf 17114783927) (lf 6715398563727063498796)))) (node (node (node (node (lf 1597587) (lf 9371873825534146887724) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651726) (lf 1130504673351368752) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777753) (lf 8560280126788628873242) (lf 1777753) (lf 1777753)) (lf 1040507)) (node (node (lf 1319057) (lf 139654620758136) (lf 1319057) (lf 1319057)) (node (lf 94905178115550791936065562) (lf 6936642381429482881036) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1135030266232520908) (lf 8191183122324250886182) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3211569)) (node (node (lf 2214813717) (lf 9371954915616207143002) (lf 2214813717) (lf 2214813717)) (node (lf 13691846853) (lf 5903633721598635327502) (lf 13691846853) (lf 13691846853)) (lf 9076870068535266394310) (lf 3482023)) (node (node (lf 15637749927) (lf 1022401787874983958) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 8191210134026410508308) (lf 1695823) (lf 1695823)) (lf 1958121) (lf 126456051843126))) (node (node (node (lf 1812045835) (lf 9297978763947629002798) (lf 1812045835) (lf 1812045835)) (node (lf 1450153) (lf 1130525564609478712) (lf 1450153) (lf 1450153)) (node (lf 1117015867454570648) (lf 8191147090228696973344) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 9335178535360133824700)) (node (node (lf 10201768082) (lf 9298194941127789690934) (lf 10201768082) (lf 10201768082)) (node (lf 12685107373) (lf 7010456379322219577356) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195727) (lf 8191210149419573297200) (lf 123710025195727) (lf 123710025195727)) (lf 3506491)) (node (node (lf 4093812749) (lf 1022408384273760268) (lf 4093812749) (lf 4093812749)) (node (lf 4899528773) (lf 8117414147233648443406) (lf 4899528773) (lf 4899528773)) (lf 892971) (lf 3383707)) (node (node (lf 11745452195) (lf 1022408385213284378) (lf 11745452195) (lf 11745452195)) (node (lf 1695945) (lf 8191075027137100775446) (lf 1695945) (lf 1695945)) (lf 2023651) (lf 126457528238156))) (node (node (node (lf 112711552835723) (lf 113261912113206) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855638) (lf 1022438074846249028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 8117450185926272122912) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 211114555015264)) (node (node (lf 1253401) (lf 9298140910026889052236) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 7969732107153134878732) (lf 17114325175) (lf 17114325175)) (node (lf 6510338141) (lf 8191345261806441168952) (lf 6510338141) (lf 6510338141)) (lf 3424597)) (node (node (lf 1351717) (lf 1022405085873045518) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 8191048004439824875540) (lf 1663051) (lf 1663051)) (lf 2056363) (lf 136350985551916)) (node (node (lf 103915728511141) (lf 1022420480244023328) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134467) (lf 8191246163922941165590) (lf 14430134467) (lf 14430134467)) (lf 8523800679) (lf 136354072559706))) (node (node (node (lf 113261375774858) (lf 139651667968076) (lf 113261375774858) (lf 113261375774858)) (node (lf 1405154423445192728) (lf 1022439175968505948) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8389402717) (lf 7969822192339821985828) (lf 8389402717) (lf 8389402717)) (lf 3277079)) (node (node (lf 12416393365) (lf 8486511193479468286030) (lf 12416393365) (lf 12416393365)) (node (lf 104466222612656) (lf 7231979437793722482700) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101304993) (lf 8191345268403510935620) (lf 15101304993) (lf 15101304993)) (lf 3342687)) (node (node (lf 1035927981531660455) (lf 1022399588717477908) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12249124504285601153092) (lf 6789194534027151147028) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 8523735143) (lf 1523770)) (node (node (lf 34637904994319) (lf 1022435873675477028) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232641372183) (lf 8117315074638915878938) (lf 52232641372183) (lf 52232641372183)) (lf 2039929) (lf 102266124582956)))) (node (node (node (node (lf 335889) (lf 9372080991117006307372) (lf 335889) (lf 335889)) (node (lf 11215841098488869093392) (lf 1022425978875985968) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510288969) (lf 8117306070738196004896) (lf 6510288969) (lf 6510288969)) (lf 2089211)) (node (node (lf 1812127763) (lf 9297996782744185028662) (lf 1812127763) (lf 1812127763)) (node (lf 103916399583387) (lf 8117234002149041668108) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034775) (lf 7969849215037097885734) (lf 53332690034775) (lf 53332690034775)) (lf 3424567)) (node (node (lf 1812111373) (lf 9372081016405773746266) (lf 1812111373) (lf 1812111373)) (node (lf 12027664488512367419458) (lf 7969687072256372719630) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 1908841) (lf 3473779)) (node (node (lf 12416589993) (lf 1130500273559961622) (lf 12416589993) (lf 12416589993)) (node (lf 12322920488879339945998) (lf 8117540251321749930004) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1941681) (lf 112162668904506))) (node (node (node (lf 10403029131) (lf 9298077843139431333934) (lf 10403029131) (lf 10403029131)) (node (lf 12550856883) (lf 1022435875286089788) (lf 12550856883) (lf 12550856883)) (node (lf 52233044189211) (lf 8191183119025716002848) (lf 52233044189211) (lf 52233044189211)) (lf 140204310257855)) (node (node (lf 1237015) (lf 8265069188806141919290) (lf 1237015) (lf 1237015)) (node (lf 138551150198956) (lf 8559982881516640485388) (lf 138551150198956) (lf 138551150198956)) (node (lf 140202833862863) (lf 8191345257408394657840) (lf 140202833862863) (lf 140202833862863)) (lf 3350935)) (node (node (lf 10478164998020239933452) (lf 1022418279878557708) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 7047028805) (lf 5903633724897170210836) (lf 7047028805) (lf 7047028805)) (lf 1958125) (lf 3506559)) (node (node (lf 12550758539) (lf 1022424877887946778) (lf 12550758539) (lf 12550758539)) (node (lf 15101173961) (lf 8191147084731138834454) (lf 15101173961) (lf 15101173961)) (lf 2056403) (lf 117661569302606))) (node (node (node (lf 918828891648401546) (lf 126456051843126) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 135802102669463) (lf 1044959921273897028) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 8117540257918819696672) (lf 1810525) (lf 1810525)) (lf 3383707)) (node (node (lf 5972893719) (lf 9372081008709192351820) (lf 5972893719) (lf 5972893719)) (node (lf 140200551833775) (lf 8117315066942334484492) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510338081) (lf 7969876248729490063420) (lf 6510338081) (lf 6510338081)) (lf 3490135)) (node (node (lf 11544101029) (lf 1022413881966198798) (lf 11544101029) (lf 11544101029)) (node (lf 13893214411) (lf 6789122476433113088020) (lf 13893214411) (lf 13893214411)) (lf 1024109) (lf 100067235512366)) (node (node (lf 130303739076749) (lf 1022425977802244128) (lf 130303739076749) (lf 130303739076749)) (node (lf 981902380672499858) (lf 6789122479731647971354) (lf 981902380672499858) (lf 981902380672499858)) (lf 7986798647) (lf 138553498501216))) (node (node (node (lf 3288473615) (lf 138552290541646) (lf 3288473615) (lf 3288473615)) (node (lf 12416639129) (lf 5460875833932270125068) (lf 12416639129) (lf 12416639129)) (node (lf 8389402717) (lf 7231979450987862016036) (lf 8389402717) (lf 8389402717)) (lf 3522845)) (node (node (lf 14564139161) (lf 8265123247394833252438) (lf 14564139161) (lf 14564139161)) (node (lf 103366442483872) (lf 8560145011103226118156) (lf 103366442483872) (lf 103366442483872)) (node (lf 1859779) (lf 8560289170271767347292) (lf 1859779) (lf 1859779)) (lf 3424613)) (node (node (lf 3288670247) (lf 1022413882368851988) (lf 3288670247) (lf 3288670247)) (node (lf 12249124504285601103884) (lf 6936804515414115024916) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 8523735087) (lf 1785946)) (node (node (lf 91277957943849737030778894) (lf 1044959919126413348) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610110881991) (lf 6936804518712649908250) (lf 122610110881991) (lf 122610110881991)) (lf 66527500640313) (lf 119858310889516))))) (node (node (node (node (node (lf 286731) (lf 6863008545114027376684) (lf 286731) (lf 286731)) (node (lf 105015105904807) (lf 1022424878693253158) (lf 105015105904807) (lf 105015105904807)) (node (lf 135804653068439) (lf 8117414153830718210074) (lf 135804653068439) (lf 135804653068439)) (lf 1121531563521933496)) (node (node (lf 10805715087) (lf 138553095848026) (lf 10805715087) (lf 10805715087)) (node (lf 16711622809) (lf 7969633027961332547596) (lf 16711622809) (lf 16711622809)) (node (lf 123709890977997) (lf 8191246171619522560036) (lf 123709890977997) (lf 123709890977997)) (lf 3227943)) (node (node (lf 120409073868947) (lf 9371954913417183887446) (lf 120409073868947) (lf 120409073868947)) (node (lf 8338874188302428700867) (lf 8191345237617185357836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 195720318058532) (lf 3457383)) (node (node (lf 7046766629) (lf 1022425976996937748) (lf 7046766629) (lf 7046766629)) (node (lf 14832738501) (lf 7231970434992514236436) (lf 14832738501) (lf 14832738501)) (lf 1958063) (lf 2080894))) (node (node (node (lf 1384593) (lf 119858445107246) (lf 1384593) (lf 1384593)) (node (lf 97318524526737) (lf 1022439173015715888) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709622509721) (lf 7305658338692754096160) (lf 123709622509721) (lf 123709622509721)) (lf 14020088513050138345532)) (node (node (lf 10403111059) (lf 8486466144289054965814) (lf 10403111059) (lf 10403111059)) (node (lf 9224218816401005428890) (lf 8117243009348296425484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701903) (lf 8191246172719034187814) (lf 69825498701903) (lf 69825498701903)) (lf 3277113)) (node (node (lf 6241624091) (lf 1022395190134030348) (lf 6241624091) (lf 6241624091)) (node (lf 127008023109831) (lf 7969714093854136991758) (lf 127008023109831) (lf 127008023109831)) (lf 15638257833) (lf 3219847)) (node (node (lf 3959791659) (lf 1022435872735952918) (lf 3959791659) (lf 3959791659)) (node (lf 13893165199) (lf 7969687076654419230742) (lf 13893165199) (lf 13893165199)) (lf 1666398940255895602) (lf 126456320278586))) (node (node (node (lf 13624270987) (lf 9371954891426951331886) (lf 13624270987) (lf 13624270987)) (node (lf 837769598262853778) (lf 1130522266477199422) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610379350227) (lf 8191201133424225517600) (lf 122610379350227) (lf 122610379350227)) (lf 1148555359906676926)) (node (node (lf 118207768879251) (lf 9372062984415078187066) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823216672815) (lf 7010483400919983849484) (lf 69823216672815) (lf 69823216672815)) (node (lf 9371954918371161194702) (lf 8191210153817619808312) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3375437)) (node (node (lf 2617548835) (lf 1022435872064864268) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 6125012668180596998164) (lf 15638012103) (lf 15638012103)) (lf 1958115) (lf 3342721)) (node (node (lf 33538393350157) (lf 1044959918455324698) (lf 33538393350157) (lf 33538393350157)) (node (lf 1843401) (lf 7010609507207108591638) (lf 1843401) (lf 1843401)) (lf 9224480056518695862450) (lf 139651802185806))) (node (node (node (lf 1216014781417381898) (lf 138550948364346) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 7010591510958326464662) (lf 1130525565549002822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869901) (lf 7010510435711887654948) (lf 6241869901) (lf 6241869901)) (lf 3326217)) (node (node (lf 5972959257) (lf 9298122896727891165262) (lf 5972959257) (lf 5972959257)) (node (lf 12819308721) (lf 7969822179145682452492) (lf 12819308721) (lf 12819308721)) (node (lf 15101321437) (lf 8117540274411494113342) (lf 15101321437) (lf 15101321437)) (lf 3359067)) (node (node (lf 10847144912193109426215) (lf 1130511268139532302) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14698537163) (lf 8117288049742616723476) (lf 14698537163) (lf 14698537163)) (lf 7315497005) (lf 119858445107246)) (node (node (lf 8707709976289488486540) (lf 1130525562998865952) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531274456747098180) (lf 8117288053041151606810) (lf 1531274456747098180) (lf 1531274456747098180)) (lf 16712130743) (lf 139654620758136)))) (node (node (node (node (lf 1335435) (lf 9371783753541599313964) (lf 1335435) (lf 1335435)) (node (lf 7010555477762724118670) (lf 1130525563401519142) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076770979996205891734) (lf 8117459189826991996954) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1121530463204868280)) (node (node (lf 11879456909) (lf 138553901154406) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550665770) (lf 6124985642184786214924) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135030266232520908) (lf 6936804525309719674918) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3408175)) (node (node (lf 119859250946194) (lf 9372081014206750490710) (lf 119859250946194) (lf 119859250946194)) (node (lf 112163609419970) (lf 7010429358823966933006) (lf 112163609419970) (lf 112163609419970)) (lf 13208400242012188368934) (lf 3457387)) (node (node (lf 11342766245) (lf 1022439171136667668) (lf 11342766245) (lf 11342766245)) (node (lf 130305886822541) (lf 7231979442191768993812) (lf 130305886822541) (lf 130305886822541)) (lf 17114718415) (lf 117659958689846))) (node (node (node (lf 1646761) (lf 139649654702126) (lf 1646761) (lf 1646761)) (node (lf 1450159) (lf 1022435875017654328) (lf 1450159) (lf 1450159)) (node (lf 136904298930329) (lf 7010555469509138186272) (lf 136904298930329) (lf 136904298930329)) (lf 1139548161054703804)) (node (node (lf 14161240211) (lf 9371927874227233570870) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860077) (lf 6493947545257412608012) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418639) (lf 7969840213335401267248) (lf 69825364418639) (lf 69825364418639)) (lf 3391803)) (node (node (lf 4093911053) (lf 1022401787203895308) (lf 4093911053) (lf 4093911053)) (node (lf 1035945575865450695) (lf 8117315068041846112270) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16712016041) (lf 3473789)) (node (node (lf 11611234467) (lf 1130525562327777302) (lf 11611234467) (lf 11611234467)) (node (lf 15101190349) (lf 6789122477532624715798) (lf 15101190349) (lf 15101190349)) (lf 2007251) (lf 113263388508236))) (node (node (node (lf 1155085) (lf 9372080992216517935150) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 1044959920871243838) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245066907) (lf 8191210140623480274976) (lf 122610245066907) (lf 122610245066907)) (lf 8523817057)) (node (node (lf 117657945956498) (lf 9150548943038434689100) (lf 117657945956498) (lf 117657945956498)) (node (lf 12819325103) (lf 8117288045344570212364) (lf 12819325103) (lf 12819325103)) (node (lf 1144037465621446862) (lf 8191246182614638837816) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3457359)) (node (node (lf 11476983971) (lf 1130525561656688652) (lf 11476983971) (lf 11476983971)) (node (lf 1777865) (lf 7010456383720266088468) (lf 1777865) (lf 1777865)) (lf 1859787) (lf 102266124582956)) (node (node (lf 97318390292621) (lf 1022413883174158368) (lf 97318390292621) (lf 97318390292621)) (node (lf 745555) (lf 8191210135125922136086) (lf 745555) (lf 745555)) (lf 8121147495) (lf 138552827412566))) (node (node (node (lf 113259362508938) (lf 119860458373196) (lf 113259362508938) (lf 113259362508938)) (node (lf 9076653869361651826838) (lf 1022439175700070488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869901) (lf 7969786163542802956324) (lf 6241869901) (lf 6241869901)) (lf 3293455)) (node (node (lf 12416393367) (lf 9150566958536455831630) (lf 12416393367) (lf 12416393367)) (node (lf 12685090977) (lf 7969840193544191967244) (lf 12685090977) (lf 12685090977)) (node (lf 15101321377) (lf 8560289153779092930622) (lf 15101321377) (lf 15101321377)) (lf 3490139)) (node (node (lf 819750800968704162) (lf 1130524462279262222) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 8043708269824413548682) (lf 8191093040436098662420) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16980484301) (lf 138550143057966)) (node (node (lf 26941189349391) (lf 1022418281489170468) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232775721031) (lf 8191093043734633545754) (lf 52232775721031) (lf 52232775721031)) (lf 16577781975) (lf 6862972516317008347180)))) (node (node (node (node (lf 1597603) (lf 9298167914032467279916) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715618958) (lf 1130507971886301232) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510288983) (lf 6789140497428692369440) (lf 6510288983) (lf 6510288983)) (lf 1007707)) (node (node (lf 1450129) (lf 139654889193596) (lf 1450129) (lf 1450129)) (node (lf 94905178124557991190806554) (lf 7010429357724455305228) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138553297944780) (lf 7010609516003201613862) (lf 138553297944780) (lf 138553297944780)) (lf 3244337)) (node (node (lf 2214813709) (lf 9298194960918998990938) (lf 2214813709) (lf 2214813709)) (node (lf 1630279) (lf 5903651735997144842254) (lf 1630279) (lf 1630279)) (lf 9076870068535266394278) (lf 3359091)) (node (node (lf 11879653541) (lf 1022405086409916438) (lf 11879653541) (lf 11879653541)) (node (lf 43435743043599) (lf 8560145015501272629268) (lf 43435743043599) (lf 43435743043599)) (lf 16040927409) (lf 136351656640566))) (node (node (node (lf 1812062219) (lf 8264979110216524578862) (lf 1812062219) (lf 1812062219)) (node (lf 1450129) (lf 1044959920468590648) (lf 1450129) (lf 1450129)) (node (lf 9150593986187843141784) (lf 6936804522011184791584) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2089087)) (node (node (lf 10201768082) (lf 9372062982216054931510) (lf 10201768082) (lf 10201768082)) (node (lf 16980091067) (lf 7969687071156861091852) (lf 16980091067) (lf 16980091067)) (node (lf 140202833862875) (lf 8560145030894435418160) (lf 140202833862875) (lf 140202833862875)) (lf 3522875)) (node (node (lf 6241296397) (lf 1130494775330652172) (lf 6241296397) (lf 6241296397)) (node (lf 5973286983) (lf 8117423154432903200782) (lf 5973286983) (lf 5973286983)) (lf 909355) (lf 3408255)) (node (node (lf 12550791339) (lf 1022413882771505178) (lf 12550791339) (lf 12550791339)) (node (lf 1843407) (lf 8191093041535610290198) (lf 1843407) (lf 1843407)) (lf 2023635) (lf 136353133035596))) (node (node (node (lf 112711552868493) (lf 117659958689846) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107957927) (lf 1130524465903140932) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 8560172043696106668064) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3416479)) (node (node (lf 1677910037) (lf 9371927886321861476428) (lf 1677910037) (lf 1677910037)) (node (lf 17114325167) (lf 8117306059743079727116) (lf 17114325167) (lf 17114325167)) (node (lf 53332690051105) (lf 8560289150480558047288) (lf 53332690051105) (lf 53332690051105)) (lf 3473749)) (node (node (lf 1315075283132653602) (lf 1130491476929937422) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 5302231115) (lf 8559982885914686996500) (lf 5302231115) (lf 5302231115)) (lf 1663147) (lf 138550008840236)) (node (node (lf 97318390243469) (lf 1022421579755667488) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 8117540252421261557782) (lf 14430134419) (lf 14430134419)) (lf 8523800663) (lf 138553095848026))) (node (node (node (lf 1187857) (lf 119860592590926) (lf 1187857) (lf 1187857)) (node (lf 11511308765289750265880) (lf 1130525567025397852) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 794717) (lf 8117396144929766834212) (lf 794717) (lf 794717)) (lf 3293463)) (node (node (lf 14563877013) (lf 9371954909019137376334) (lf 14563877013) (lf 14563877013)) (node (lf 104466222612640) (lf 7969849200743446724620) (lf 104466222612640) (lf 104466222612640)) (node (lf 15101272225) (lf 8117540278809540624454) (lf 15101272225) (lf 15101272225)) (lf 3514795)) (node (node (lf 1035927981531652258) (lf 1022401787740766228) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12249052438445024641036) (lf 7969786154746709934100) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 7449927759) (lf 1671244)) (node (node (lf 61026184060943) (lf 1022438072698765348) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038939215151174) (lf 6789194537325686030362) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121032793) (lf 112161729380396)))) (node (node (node (node (lf 598033) (lf 100067235512366) (lf 598033) (lf 598033)) (node (lf 11215841098488869093392) (lf 1130512369932877872) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120967257) (lf 8191093047033168429088) (lf 8120967257) (lf 8120967257)) (lf 2056411)) (node (node (lf 10134659219) (lf 8265060179407863906358) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 8191020978444014092300) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 8117423167627042734118) (lf 53332690034767) (lf 53332690034767)) (lf 3522871)) (node (node (lf 4093861909) (lf 9298194964217533874272) (lf 4093861909) (lf 4093861909)) (node (lf 12027736546106405347394) (lf 8117261024846317568014) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 8121032807) (lf 3506547)) (node (node (lf 15637815465) (lf 1022418280549646358) (lf 15637815465) (lf 15637815465)) (node (lf 13893198023) (lf 8560262109091584475156) (lf 13893198023) (lf 13893198023)) (lf 1908913) (lf 113262180548666))) (node (node (node (lf 11476770955) (lf 9298086850338686091310) (lf 11476770955) (lf 11476770955)) (node (lf 12282388643) (lf 1022438074309378108) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357961290) (lf 8560118000500578123808) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 140203773386943)) (node (node (lf 1252030384833749010) (lf 9371873833230728282170) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1564735) (lf 6125039685380314759180) (lf 1564735) (lf 1564735)) (node (lf 122610245099727) (lf 7010609525898806263864) (lf 122610245099727) (lf 122610245099727)) (lf 3547567)) (node (node (lf 1297089471455625232) (lf 1022420478901846028) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047159881) (lf 6789077440436839301140) (lf 7047159881) (lf 7047159881)) (lf 1941731) (lf 3539327)) (node (node (lf 6862972516324592599178) (lf 1022435873004388378) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679561) (lf 6936804516513626652694) (lf 1679561) (lf 1679561)) (lf 2056371) (lf 119860592590926))) (node (node (node (lf 112161729912970) (lf 136351656640566) (lf 112161729912970) (lf 112161729912970)) (node (lf 105015642841255) (lf 1022435875957178438) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321755) (lf 8191327234213792120864) (lf 6510321755) (lf 6510321755)) (lf 3178761)) (node (node (lf 2214797333) (lf 8043744299713359953998) (lf 2214797333) (lf 2214797333)) (node (lf 1144019321196298414) (lf 6789194529629104635916) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510321753) (lf 8117450201319434911804) (lf 6510321753) (lf 6510321753)) (lf 3178841)) (node (node (lf 1368103) (lf 1130500273023090702) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 6936696429023057936404) (lf 13758980291) (lf 13758980291)) (lf 893005) (lf 102266258800686)) (node (node (lf 130304812884109) (lf 1022435873407041568) (lf 130304812884109) (lf 130304812884109)) (node (lf 6241853509) (lf 6936696432321592819738) (lf 6241853509) (lf 6241853509)) (lf 7986667575) (lf 139653010145376))) (node (node (node (lf 2214731789) (lf 139651802185806) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 5903597691702104670220) (lf 16711622839) (lf 16711622839)) (node (lf 8389369933) (lf 7969849213937586257956) (lf 8389369933) (lf 8389369933)) (lf 3244321)) (node (node (lf 7969822190145161576596) (lf 9150566962934502342742) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4765294659) (lf 7969876222341210996748) (lf 4765294659) (lf 4765294659)) (lf 1859747) (lf 3457381)) (node (node (lf 3825541159) (lf 1022418280415428628) (lf 3825541159) (lf 3825541159)) (node (lf 14832738507) (lf 7969822183543728963604) (lf 14832738507) (lf 14832738507)) (lf 7449731119) (lf 1835104)) (node (node (lf 97318524510375) (lf 1130500274633703462) (lf 97318524510375) (lf 97318524510375)) (node (lf 135804653084887) (lf 8117396139432208695322) (lf 135804653084887) (lf 135804653084887)) (lf 136905775456473) (lf 123156845821996))))) (node (node (node (node (node (lf 286739) (lf 9297978762848117375020) (lf 286739) (lf 286739)) (node (lf 96218744414351) (lf 1022435873809694758) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571270) (lf 7969849208440028119066) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1121531563521802424)) (node (node (lf 11879456911) (lf 139652607492186) (lf 11879456911) (lf 11879456911)) (node (lf 1116994424628641944) (lf 8117206980551277395980) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 139103322218715) (lf 7969786164642314584102) (lf 139103322218715) (lf 139103322218715)) (lf 3260711)) (node (node (lf 120409073868939) (lf 9150621006130030886998) (lf 120409073868939) (lf 120409073868939)) (node (lf 1613893) (lf 8560280119092047478796) (lf 1613893) (lf 1613893)) (lf 1892455) (lf 3309929)) (node (node (lf 3825606697) (lf 1022435872601735188) (lf 3825606697) (lf 3825606697)) (node (lf 13758931085) (lf 7969840197942238478356) (lf 13758931085) (lf 13758931085)) (lf 17114718439) (lf 102266795671606))) (node (node (node (lf 1646737) (lf 123156980039726) (lf 1646737) (lf 1646737)) (node (lf 11879702701) (lf 1130525564072607792) (lf 11879702701) (lf 11879702701)) (node (lf 136903762043081) (lf 7969741125347505913888) (lf 136903762043081) (lf 136903762043081)) (lf 139104664395965)) (node (node (lf 12013723795) (lf 9150548930943806783542) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 8191029985643268849676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909938767) (lf 8117540261217354580006) (lf 52232909938767) (lf 52232909938767)) (lf 3309881)) (node (node (lf 2214764557) (lf 1130481581190922252) (lf 2214764557) (lf 2214764557)) (node (lf 963883583378350274) (lf 8117288046444081840142) (lf 963883583378350274) (lf 963883583378350274)) (lf 136904835915977) (lf 3375485)) (node (node (lf 3959808043) (lf 1022438071759241238) (lf 3959808043) (lf 3959808043)) (node (lf 14966972559) (lf 8117261029244364079126) (lf 14966972559) (lf 14966972559)) (lf 2023669) (lf 136351925076026))) (node (node (node (lf 11476885643) (lf 9298194936729743179822) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 1022438074443595838) (lf 1499191) (lf 1499191)) (node (lf 122610379350219) (lf 7231979448788838760480) (lf 122610379350219) (lf 122610379350219)) (lf 9408965512754617893054)) (node (node (lf 118209782161559) (lf 9372080998813587701818) (lf 118209782161559) (lf 118209782161559)) (node (lf 1432179320012849198) (lf 7231844329804901122060) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1008928926708973774) (lf 8560145035292481929272) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3457357)) (node (node (lf 11208532131) (lf 1022438071088152588) (lf 11208532131) (lf 11208532131)) (node (lf 1646789) (lf 6493947549655459119124) (lf 1646789) (lf 1646789)) (lf 2056431) (lf 95669054717996)) (node (node (lf 33538124849165) (lf 1022407286104293408) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843345) (lf 8117414151631694954518) (lf 1843345) (lf 1843345)) (lf 16980582645) (lf 119861129461846))) (node (node (node (lf 9961593105863934074890) (lf 139650460008506) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 9076653869361651925158) (lf 1044959921408114758) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369947) (lf 8191102056431446442020) (lf 8389369947) (lf 8389369947)) (lf 3195149)) (node (node (lf 5973155865) (lf 9371909873022863589454) (lf 5973155865) (lf 5973155865)) (node (lf 12819308705) (lf 8117396131735627300876) (lf 12819308705) (lf 12819308705)) (node (lf 123710025212065) (lf 8191327250706466537534) (lf 123710025212065) (lf 123710025212065)) (lf 3391835)) (node (node (lf 127005338443943) (lf 1130512367651176462) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893197963) (lf 8191075026037589147668) (lf 13893197963) (lf 13893197963)) (lf 2072813) (lf 123156980039726)) (node (node (lf 8707709974640019669132) (lf 1044959918857977888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1531274456747098132) (lf 8191075029336124031002) (lf 1531274456747098132) (lf 1531274456747098132)) (lf 17114783975) (lf 139654889193596)))) (node (node (node (node (lf 1597579) (lf 9371864818334892130348) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651750) (lf 1044959919260631078) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076798002144061472918) (lf 8117540254620284813338) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056315)) (node (node (lf 1187981) (lf 139653412798566) (lf 1187981) (lf 1187981)) (node (lf 94905178124558541550665754) (lf 6493920523659648335884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123160135155916) (lf 7969822193439333613606) (lf 123160135155916) (lf 123160135155916)) (lf 3457327)) (node (node (lf 119859250946186) (lf 8486511200076538052698) (lf 119859250946186) (lf 119859250946186)) (node (lf 13423386818) (lf 7969660050658608447502) (lf 13423386818) (lf 13423386818)) (lf 13208400242012120989734) (lf 3506539)) (node (node (lf 11879653543) (lf 1130525562193559572) (lf 11879653543) (lf 11879653543)) (node (lf 130306960629901) (lf 7969849205141493235732) (lf 130306960629901) (lf 130306960629901)) (lf 17114718383) (lf 119858981978166))) (node (node (node (lf 109962438312080) (lf 8264961095818015064110) (lf 109962438312080) (lf 109962438312080)) (node (lf 11879686313) (lf 1022438074040942648) (lf 11879686313) (lf 11879686313)) (node (lf 1117015867454570696) (lf 7969786161343779700768) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1139548161054572732)) (node (node (lf 7748434236364146507923) (lf 9371954895824997842998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107771) (lf 6789095450437302304780) (lf 8389107771) (lf 8389107771)) (node (lf 12913153249393756520526) (lf 7969849220534656024624) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3440955)) (node (node (lf 6241394701) (lf 1022405085738827788) (lf 6241394701) (lf 6241394701)) (node (lf 1035945575865442498) (lf 7969786151448175050766) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1117020816129196200) (lf 3539325)) (node (node (lf 12550774955) (lf 1044959918186889238) (lf 12550774955) (lf 12550774955)) (node (lf 1695949) (lf 7969714098252183502870) (lf 1695949) (lf 1695949)) (lf 2007219) (lf 117661435084876))) (node (node (node (lf 5167751181) (lf 102266795671606) (lf 5167751181) (lf 5167751181)) (node (lf 34638307581975) (lf 1022425980218163268) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 8560145022098342395936) (lf 122610245001371) (lf 122610245001371)) (lf 8389599329)) (node (node (lf 117659959230615) (lf 9298122895628379537484) (lf 117659959230615) (lf 117659959230615)) (node (lf 17114325179) (lf 8191075021639542636556) (lf 17114325179) (lf 17114325179)) (node (lf 1144036915530088654) (lf 8117540271112959230008) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3490127)) (node (node (lf 12013887651) (lf 1044959917515800588) (lf 12013887651) (lf 12013887651)) (node (lf 1908937) (lf 7969687075554907602964) (lf 1908937) (lf 1908937)) (lf 1859755) (lf 117659287601196)) (node (node (lf 95119232770189) (lf 1130500274231050272) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 8560145016600784257046) (lf 6107619411) (lf 6107619411)) (lf 8121147479) (lf 139652339056726))) (node (node (node (lf 927837190414786698) (lf 123158993305676) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 9076653868811560468630) (lf 1130525566756962392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369947) (lf 8117360116132747804708) (lf 8389369947) (lf 8389369947)) (lf 3162391)) (node (node (lf 14563877015) (lf 9298140911126400680014) (lf 14563877015) (lf 14563877015)) (node (lf 12685025441) (lf 8117414146134136815628) (lf 12685025441) (lf 12685025441)) (node (lf 15101305049) (lf 8117459212916736180292) (lf 15101305049) (lf 15101305049)) (lf 3539291)) (node (node (lf 1035923583082487970) (lf 1130525561790906382) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1679437) (lf 7010510426915794632724) (lf 1679437) (lf 1679437)) (lf 16980484269) (lf 139649654702126)) (node (node (lf 34637904994343) (lf 1022421580024102948) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232775720983) (lf 7010510430214329516058) (lf 52232775720983) (lf 52232775720983)) (lf 16577781943) (lf 9371729710346070769708)))) (node (node (node (node (lf 106663500726410) (lf 9298194935630231552044) (lf 106663500726410) (lf 106663500726410)) (node (lf 8781505959233624260750) (lf 1022424879364341808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120901719) (lf 7010501426313609642016) (lf 8120901719) (lf 8120901719)) (lf 1007675)) (node (node (lf 1204243) (lf 8264979114614571089974) (lf 1204243) (lf 1204243)) (node (lf 105016045559963) (lf 7305577262904345001996) (lf 105016045559963) (lf 105016045559963)) (node (lf 138553499295948) (lf 8117414160427787976742) (lf 138553499295948) (lf 138553499295948)) (lf 3260721)) (node (node (lf 4093911067) (lf 9371981937213971415130) (lf 4093911067) (lf 4093911067)) (node (lf 56630687899719) (lf 6125012664882062114830) (lf 56630687899719) (lf 56630687899719)) (lf 8781695141208057757862) (lf 3391859)) (node (node (lf 12416524453) (lf 1022407285433204758) (lf 12416524453) (lf 12416524453)) (node (lf 52232104501263) (lf 8117450179329202356244) (lf 52232104501263) (lf 52232104501263)) (lf 1958065) (lf 138550679928886))) (node (node (node (lf 5033287691) (lf 9150422825756193669166) (lf 5033287691) (lf 5033287691)) (node (lf 3959873587) (lf 1130507972691607612) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454455960) (lf 7969822190140798730272) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 8523604031)) (node (node (lf 1220754) (lf 9372080996614564446262) (lf 1220754) (lf 1220754)) (node (lf 139100906021037) (lf 8117261023746805940236) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025162959) (lf 8117450194722365145136) (lf 123710025162959) (lf 123710025162959)) (lf 3162431)) (node (node (lf 6241624085) (lf 1022413881831981068) (lf 6241624085) (lf 6241624085)) (node (lf 7047028807) (lf 8117459183229922230286) (lf 7047028807) (lf 7047028807)) (lf 614443) (lf 3441023)) (node (node (lf 11745452171) (lf 1022418280818081818) (lf 11745452171) (lf 11745452171)) (node (lf 15101190289) (lf 6936723451720333836310) (lf 15101190289) (lf 15101190289)) (lf 2023603) (lf 138552156323916))) (node (node (node (lf 94567664820362) (lf 119858981978166) (lf 94567664820362) (lf 94567664820362)) (node (lf 101717107957911) (lf 1022439174357893188) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224362949183415074970) (lf 8117459193125526880288) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3482023)) (node (node (lf 2214797335) (lf 9298167931624653324364) (lf 2214797335) (lf 2214797335)) (node (lf 140200551866551) (lf 7010510422517748121612) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510338137) (lf 7969849227131725791292) (lf 6510338137) (lf 6510338137)) (lf 3490133)) (node (node (lf 94569275629730) (lf 1022407284896333838) (lf 94569275629730) (lf 94569275629730)) (node (lf 6107537483) (lf 6125039689778361270292) (lf 6107537483) (lf 6107537483)) (lf 9224444023323630321834) (lf 139649520484396)) (node (node (lf 103915728511117) (lf 1130507970812559392) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569923) (lf 6125039693076896153626) (lf 14698569923) (lf 14698569923)) (lf 8523800631) (lf 139652607492186))) (node (node (node (lf 1140973581) (lf 123159127523406) (lf 1140973581) (lf 1140973581)) (node (lf 1405189058262794264) (lf 1044959922884509788) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 68725987057741) (lf 8191183121224739258404) (lf 68725987057741) (lf 68725987057741)) (lf 3326231)) (node (node (lf 12416458905) (lf 9372062995410194464846) (lf 12416458905) (lf 12416458905)) (node (lf 104466222547104) (lf 8117423153333391573004) (lf 104466222547104) (lf 104466222547104)) (node (lf 1013431976714764448) (lf 8191345279398627213400) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375461)) (node (node (lf 1384489) (lf 1022405086275698708) (lf 1384489) (lf 1384489)) (node (lf 12249124504285601153036) (lf 8117360107336654782484) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 7449927727) (lf 1687630)) (node (node (lf 34637770711055) (lf 1022439172210409508) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038389123694614) (lf 7969786158045244817434) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8121032761) (lf 113261241024556)))) (node (node (node (node (lf 598041) (lf 102266258800686) (lf 598041) (lf 598041)) (node (lf 1369121227842846736) (lf 1022435874480783408) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 103972048137830297584074776) (lf 6494001599448057430048) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2056379)) (node (node (lf 10403094675) (lf 9298077847537477845046) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 8559955859918876213260) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701915) (lf 8191210143922015158310) (lf 69825498701915) (lf 69825498701915)) (lf 3178809)) (node (node (lf 6241345557) (lf 9371981940512506298464) (lf 6241345557) (lf 6241345557)) (node (lf 12027736550504451858498) (lf 6125039686479826386958) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 13282196222757367775272) (lf 3252619)) (node (node (lf 15637881001) (lf 1022420479572934678) (lf 15637881001) (lf 15637881001)) (node (lf 14966972619) (lf 8191345242015231868948) (lf 14966972619) (lf 14966972619)) (lf 130857723297968) (lf 117660227125306))) (node (node (node (lf 13624254603) (lf 9150548926545760272430) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 1130524465366270012) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961242) (lf 7010609512704666730528) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1148555360443678942)) (node (node (lf 1252047977019793426) (lf 9298140900131284402234) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 34638576148527) (lf 6493974566855176880140) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202699612375) (lf 8117414170323392626744) (lf 140202699612375) (lf 140202699612375)) (lf 3260743)) (node (node (lf 15100813465) (lf 1022421578413490188) (lf 15100813465) (lf 15100813465)) (node (lf 13490512069) (lf 7969669061156398088212) (lf 13490512069) (lf 13490512069)) (lf 2056429) (lf 3178881)) (node (node (lf 1417261) (lf 1022438072027676698) (lf 1417261) (lf 1417261)) (node (lf 1843405) (lf 7969822184643240591382) (lf 1843405) (lf 1843405)) (lf 1859795) (lf 123159127523406))) (node (node (node (lf 112161729937549) (lf 138550679928886) (lf 112161729937549) (lf 112161729937549)) (node (lf 105015642841239) (lf 1022438074980466758) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332555817037) (lf 8560262115688654241824) (lf 53332555817037) (lf 53332555817037)) (lf 3227913)) (node (node (lf 3825410069) (lf 8265105228598277226574) (lf 3825410069) (lf 3825410069)) (node (lf 12819341497) (lf 7969786150348663422988) (lf 12819341497) (lf 12819341497)) (node (lf 6510321697) (lf 8117540273311982485564) (lf 6510321697) (lf 6510321697)) (lf 3227993)) (node (node (lf 56628540203047) (lf 1130504671069667342) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698520779) (lf 7010483405318030360596) (lf 14698520779) (lf 14698520779)) (lf 892973) (lf 112161863598126)) (node (node (lf 6936768500368374268044) (lf 1022438072430329888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6241853461) (lf 7010483408616565243930) (lf 6241853461) (lf 6241853461)) (lf 17114800375) (lf 136354877866086))) (node (node (node (lf 3288473613) (lf 138552827412566) (lf 3288473613) (lf 3288473613)) (node (lf 136901614297257) (lf 6124958620587021942796) (lf 136901614297257) (lf 136901614297257)) (node (lf 761933) (lf 8191210142822503530532) (lf 761933) (lf 761933)) (lf 3277089)) (node (node (lf 1269787) (lf 9298140915524447191126) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 8117450174931155845132) (lf 13356277955) (lf 13356277955)) (lf 7046996005) (lf 3506533)) (node (node (lf 7046766631) (lf 1022420479438716948) (lf 7046766631) (lf 7046766631)) (node (lf 13758980237) (lf 8117396136133673811988) (lf 13758980237) (lf 13758980237)) (lf 1958119) (lf 1884262)) (node (node (lf 105015240155303) (lf 1022418281623388198) (lf 105015240155303) (lf 105015240155303)) (node (lf 122610110881943) (lf 8191183115727181119514) (lf 122610110881943) (lf 122610110881943)) (lf 136905641238745) (lf 126455380754476))))) (node (node (node (node (node (lf 548883) (lf 9371765739143089799212) (lf 548883) (lf 548883)) (node (lf 105015105904783) (lf 1022438072832983078) (lf 105015105904783) (lf 105015105904783)) (node (lf 8191327264458147414166) (lf 8117423161029972967450) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9187586568371679461560)) (node (node (lf 1187983) (lf 138553498501216) (lf 1187983) (lf 1187983)) (node (lf 1531963) (lf 5682263784414951669772) (lf 1531963) (lf 1531963)) (node (lf 139103053766861) (lf 8117360117232259432486) (lf 139103053766861) (lf 139103053766861)) (lf 3309863)) (node (node (lf 102264984453258) (lf 9298276023513268551766) (lf 102264984453258) (lf 102264984453258)) (node (lf 598085) (lf 5903624714399380570126) (lf 598085) (lf 598085)) (lf 57731273252903) (lf 3359083)) (node (node (lf 7046832169) (lf 1022438071625023508) (lf 7046832169) (lf 7046832169)) (node (lf 14832738445) (lf 8117414150532183326740) (lf 14832738445) (lf 14832738445)) (lf 16040911055) (lf 112162400469046))) (node (node (node (lf 1384601) (lf 126455514972206) (lf 1384601) (lf 1384601)) (node (lf 11879702697) (lf 1022421581366280248) (lf 11879702697) (lf 11879702697)) (node (lf 136903762043033) (lf 8117315077937450762272) (lf 136903762043033) (lf 136903762043033)) (lf 139104127525053)) (node (node (lf 14161207443) (lf 9298122883533751631926) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 5903651734897633214476) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 8117396151526836600880) (lf 69825364451415) (lf 69825364451415)) (lf 3326265)) (node (node (lf 4093911061) (lf 1022398488668962828) (lf 4093911061) (lf 4093911061)) (node (lf 1035941177416278210) (lf 7010501416418004992014) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 136904835915945) (lf 3416479)) (node (node (lf 3959775267) (lf 1130524462816133142) (lf 3959775267) (lf 3959775267)) (node (lf 122609439662223) (lf 8191048005539336503318) (lf 122609439662223) (lf 122609439662223)) (lf 2056437) (lf 138550948364346))) (node (node (node (lf 13624369291) (lf 9298276001523035996206) (lf 13624369291) (lf 13624369291)) (node (lf 34638441930791) (lf 1130524465500487742) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350171) (lf 7969849211738563002400) (lf 122610379350171) (lf 122610379350171)) (lf 8523849849)) (node (node (lf 118209782145171) (lf 9371873843126332932172) (lf 118209782145171) (lf 118209782145171)) (node (lf 1432213954964701238) (lf 7305631306099873546252) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1144037465621479638) (lf 8191237175415384080440) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3490125)) (node (node (lf 11476967587) (lf 1130524462145044492) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 6789095454835348815892) (lf 14564270277) (lf 14564270277)) (lf 1958091) (lf 1409068)) (node (node (lf 90673421238059478307651596) (lf 1022408385615937568) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1008919579920498832) (lf 7969849206241004863510) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 16913465589) (lf 123159664394326))) (node (node (node (lf 1216014783430656015) (lf 113263388508236) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 9076653869361651925142) (lf 1022438076188426328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761947) (lf 8560036937906308562980) (lf 761947) (lf 761947)) (lf 3162383)) (node (node (lf 10268893333) (lf 8265123242996786741326) (lf 10268893333) (lf 10268893333)) (node (lf 12819243169) (lf 8191183108030599725068) (lf 12819243169) (lf 12819243169)) (node (lf 15101321433) (lf 8560262132181328658494) (lf 15101321433) (lf 15101321433)) (lf 3440987)) (node (node (lf 127005875314855) (lf 1022435872199081998) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504387) (lf 8560009907512451268628) (lf 14698504387) (lf 14698504387)) (lf 1941709) (lf 126455514972206)) (node (node (lf 8707709976289488437388) (lf 1022408385884373028) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1531274456344330260) (lf 8560009910810986151962) (lf 1531274456344330260) (lf 1531274456344330260)) (lf 17114783959) (lf 95669054717996)))) (node (node (node (node (lf 1335443) (lf 8043708252224643252268) (lf 1335443) (lf 1335443)) (node (lf 8781442908838841073806) (lf 1022418282294476848) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798001593970114710) (lf 8191345245313766752282) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1024123)) (node (node (lf 11879587985) (lf 138555109113976) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124558541550600218) (lf 6789068428839538032652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553499295962) (lf 8117396146029278461990) (lf 138553499295962) (lf 138553499295962)) (lf 3178801)) (node (node (lf 981886983751221386) (lf 9298167939321234718810) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13691822274) (lf 8117234003248553295886) (lf 13691822274) (lf 13691822274)) (lf 128108608413863) (lf 3285391)) (node (node (lf 12416524455) (lf 1044959918052671508) (lf 12416524455) (lf 12416524455)) (node (lf 8707854107422429315212) (lf 8117423157731438084116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040714415) (lf 123157516910646))) (node (node (node (lf 1006739467) (lf 9150404811357684154414) (lf 1006739467) (lf 1006739467)) (node (lf 1450157) (lf 1130524465097834552) (lf 1450157) (lf 1450157)) (node (lf 1008925627905540248) (lf 8117360113933724549152) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1139548160517701820)) (node (node (lf 1220629) (lf 9150620988537844842550) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 6936669403027247153164) (lf 8389107757) (lf 8389107757)) (node (lf 123710025195735) (lf 8117423173124600873008) (lf 123710025195735) (lf 123710025195735)) (lf 3473723)) (node (node (lf 6241624097) (lf 1022407284762116108) (lf 6241624097) (lf 6241624097)) (node (lf 1646665) (lf 8117360104038119899150) (lf 1646665) (lf 1646665)) (lf 893003) (lf 3359103)) (node (node (lf 11611234443) (lf 1022405086678351898) (lf 11611234443) (lf 11611234443)) (node (lf 15101190345) (lf 8117288050842128351254) (lf 15101190345) (lf 15101190345)) (lf 2056439) (lf 119860458373196))) (node (node (node (lf 9887797121270329483274) (lf 112162400469046) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 93696104730989123407855654) (lf 1022435875822960708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 7305793446681575456800) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 211114689265784)) (node (node (lf 117659959222418) (lf 8265123241897275113548) (lf 117659959222418) (lf 117659959222418)) (node (lf 12819292335) (lf 8560009903114404757516) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 8191327247407931654200) (lf 1843297) (lf 1843297)) (lf 3375445)) (node (node (lf 8338730055520019054755) (lf 1130485979371716622) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 8117261028144852451348) (lf 15638143177) (lf 15638143177)) (lf 2056395) (lf 119858310889516)) (node (node (lf 103915460059277) (lf 1022418281220735008) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698602707) (lf 8191237156723686408214) (lf 14698602707) (lf 14698602707)) (lf 8121147447) (lf 123159932829786))) (node (node (node (lf 113261375783055) (lf 126457528238156) (lf 113261375783055) (lf 113261375783055)) (node (lf 1515577) (lf 1044959922616074328) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 8191147092427720228900) (lf 6510321741) (lf 6510321741)) (lf 3227927)) (node (node (lf 10805780629) (lf 9371927887421373104206) (lf 10805780629) (lf 10805780629)) (node (lf 12416589985) (lf 8191201122429109239820) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961569) (lf 8117540277710028996676) (lf 123709890961569) (lf 123709890961569)) (lf 3318163)) (node (node (lf 1035927981128999074) (lf 1044959917650018318) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 51132458639373) (lf 8117315071340380995604) (lf 51132458639373) (lf 51132458639373)) (lf 15906480301) (lf 1490998)) (node (node (lf 26941189316623) (lf 1022425978070679588) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106488855) (lf 7969741122048971030554) (lf 48934106488855) (lf 48934106488855)) (lf 16577650871) (lf 100067101294636)))) (node (node (node (node (lf 204817) (lf 9372062976718496792620) (lf 204817) (lf 204817)) (node (lf 1450033) (lf 1130511270421233712) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 7231862355198526914592) (lf 53332287348809) (lf 53332287348809)) (lf 2072827)) (node (node (lf 1543675923) (lf 9150422830154240180278) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648923) (lf 7969660049559096819724) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 7231979452087373643814) (lf 1826911) (lf 1826911)) (lf 3309873)) (node (node (lf 6241394715) (lf 9372063002007264231514) (lf 6241394715) (lf 6241394715)) (node (lf 56630687948871) (lf 7010456380421731205134) (lf 56630687948871) (lf 56630687948871)) (lf 9076870067985174806694) (lf 3424627)) (node (node (lf 15637749925) (lf 1022413882503069718) (lf 15637749925) (lf 15637749925)) (node (lf 12322920488879339946054) (lf 8117459186528457113620) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1941737) (lf 139650191573046))) (node (node (node (lf 9597722763) (lf 9297996778346138517550) (lf 9597722763) (lf 9597722763)) (node (lf 3959840787) (lf 1022424880169648188) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 8117396142730743578656) (lf 1794139) (lf 1794139)) (lf 115457101795695841518534718)) (node (node (lf 1245333) (lf 9371864826031473524794) (lf 1245333) (lf 1245333)) (node (lf 16980091053) (lf 8191048000041778364428) (lf 16980091053) (lf 16980091053)) (node (lf 140202833862871) (lf 8117540266714912718896) (lf 140202833862871) (lf 140202833862871)) (lf 3309887)) (node (node (lf 6241624077) (lf 1130500272888872972) (lf 6241624077) (lf 6241624077)) (node (lf 5973286981) (lf 8117540248023215046670) (lf 5973286981) (lf 5973286981)) (lf 13355992209000642461738) (lf 3473791)) (node (node (lf 12550758563) (lf 1022420479841370138) (lf 12550758563) (lf 12550758563)) (node (lf 1695889) (lf 8117315072439892623382) (lf 1695889) (lf 1695889)) (lf 2056419) (lf 139651667968076))) (node (node (node (lf 112159850864778) (lf 123157516910646) (lf 112159850864778) (lf 112159850864778)) (node (lf 135802102669479) (lf 1130525565414785092) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 8560181050895361425440) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3514795)) (node (node (lf 3825410071) (lf 9372062994310682837068) (lf 3825410071) (lf 3825410071)) (node (lf 140200551866543) (lf 7969741114352389636108) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018337) (lf 8117423179721670639676) (lf 53332690018337) (lf 53332690018337)) (lf 3424599)) (node (node (lf 11275640994) (lf 1130494775464869902) (lf 11275640994) (lf 11275640994)) (node (lf 6107553867) (lf 6493974571253223391252) (lf 6107553867) (lf 6107553867)) (lf 1941613) (lf 1425454)) (node (node (lf 103915460010125) (lf 1022424878290599968) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 6493974574551758274586) (lf 14698569875) (lf 14698569875)) (lf 7986798679) (lf 136354475212896))) (node (node (node (lf 2214731791) (lf 126457662455886) (lf 2214731791) (lf 2214731791)) (node (lf 12416639145) (lf 1044959923018727518) (lf 12416639145) (lf 12416639145)) (node (lf 6510321741) (lf 7969840206738331500580) (lf 6510321741) (lf 6510321741)) (lf 3375389)) (node (node (lf 14563942553) (lf 9372081009808703979598) (lf 14563942553) (lf 14563942553)) (node (lf 104465954111648) (lf 8191210129628363997196) (lf 104465954111648) (lf 104465954111648)) (node (lf 1892579) (lf 8560289168072744091736) (lf 1892579) (lf 1892579)) (lf 3391845)) (node (node (lf 2751782949) (lf 1022407285298987028) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939107644646129676) (lf 8191147083631627206676) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523735119) (lf 1753174)) (node (node (lf 91277957943850287122169894) (lf 1130525563267301412) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610110882003) (lf 8117360110635189665818) (lf 122610110882003) (lf 122610110882003)) (lf 8120901689) (lf 117659287601196)))) (node (node (node (node (lf 1188989886728962064) (lf 112161863598126) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 1369121227708629008) (lf 1022438073504071728) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 123709622509769) (lf 6789149504627947126816) (lf 123709622509769) (lf 123709622509769)) (lf 2072701)) (node (node (lf 12013707411) (lf 9371864823832450269238) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 5903633720499123699724) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690001999) (lf 8560145025396877279270) (lf 53332690001999) (lf 53332690001999)) (lf 3211577)) (node (node (lf 4093861901) (lf 9372081019704308629600) (lf 4093861901) (lf 4093861901)) (node (lf 127008023060679) (lf 6493974567954688507918) (lf 127008023060679) (lf 127008023060679)) (lf 16712016103) (lf 3449251)) (node (node (lf 1400875) (lf 1022424877619511318) (lf 1400875) (lf 1400875)) (node (lf 13893197967) (lf 8560280123490093989908) (lf 13893197967) (lf 13893197967)) (lf 974899) (lf 119859250413626))) (node (node (node (lf 10403045515) (lf 9298140893534214635566) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 1022424880303865918) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357895706) (lf 7969840204539308245024) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1148555360443678910)) (node (node (lf 10256777044238889312274) (lf 9298167921729048674362) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 69823216705591) (lf 6789122472035066576908) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612367) (lf 7969849224932702535736) (lf 140202699612367) (lf 140202699612367)) (lf 3293511)) (node (node (lf 15100813457) (lf 1022424876948422668) (lf 15100813457) (lf 15100813457)) (node (lf 1646791) (lf 8117243013746342936596) (lf 1646791) (lf 1646791)) (lf 1941707) (lf 3244417)) (node (node (lf 33538393350181) (lf 1130524463084568602) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101173905) (lf 8117396137233185439766) (lf 15101173905) (lf 15101173905)) (lf 1859763) (lf 136353267253326))) (node (node (node (lf 1171471) (lf 139650191573046) (lf 1171471) (lf 1171471)) (node (lf 105015642742935) (lf 1130524466037358662) (lf 105015642742935) (lf 105015642742935)) (node (lf 68725987057755) (lf 8191345248612301635616) (lf 68725987057755) (lf 68725987057755)) (lf 3260681)) (node (node (lf 5972893717) (lf 8486466157483194499150) (lf 5972893717) (lf 5972893717)) (node (lf 12819341489) (lf 8117360102938608271372) (lf 12819341489) (lf 12819341489)) (node (lf 6510288929) (lf 8191237178713918963774) (lf 6510288929) (lf 6510288929)) (lf 3277145)) (node (node (lf 10846928735012546469922) (lf 1130507969604599822) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 13758980235) (lf 7305631310497920057364) (lf 13758980235) (lf 13758980235)) (lf 8389501005) (lf 113261375242286)) (node (node (lf 8707709976289488486564) (lf 1130524463487221792) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973254165) (lf 7231844337501482516506) (lf 5973254165) (lf 5973254165)) (lf 16712130791) (lf 138553901154406))) (node (node (node (lf 3288604689) (lf 126458467762266) (lf 3288604689) (lf 3288604689)) (node (lf 136901614297241) (lf 6493893502061884063756) (lf 136901614297241) (lf 136901614297241)) (node (lf 1024093) (lf 8560145024297365651492) (lf 1024093) (lf 1024093)) (lf 3195173)) (node (node (lf 6107389979) (lf 9371927891819419615318) (lf 6107389979) (lf 6107389979)) (node (lf 13624729795) (lf 8117459182130410602508) (lf 13624729795) (lf 13624729795)) (lf 7315431461) (lf 3408231)) (node (node (lf 3288670245) (lf 1022421578950361108) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 8191183112428646236180) (lf 112713566560397) (lf 112713566560397)) (lf 2089199) (lf 2031736)) (node (node (lf 97318524477583) (lf 1130504672680280102) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976631447) (lf 7010609509406131847194) (lf 122609976631447) (lf 122609976631447)) (lf 136904835801273) (lf 136350985551916))))))
set_option maxRecDepth 524288 in
private def p22057 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x246424d84d10e7a23da01ac7090c36183401a890f1226174428587010e3e1cd431b84a309a223b439ecdd3141100d6384861b0c1a17c401a891b093a282c402802d01220f0439e89c8900b186c30c842701ee130c4e483ad0e7b13742458a088e1310ac333c3c5005900d603c85d10a161bfc38087270e3e1c2439a863709521274328873d0e821c8438786670d2a018c10f80351b0d1a6e2d785a70c0a0bdc07b8dda8a6f0aec29b802d01ee0bda29bc2bb0a13024417b42519bca377c128827b057615442a285090422021c69645098c3218742848537118a0b0c41b4537857e0af442545098c32187444c8de1116909466eb85ff1bca147c29585191bbe0a0c13d82511a5a15142a8808d01220f1404381e303c20b746b28a13041a290c50089d512be137c0f7884084a300b404881590c3218342dc85af005a02341e283b7078214dc195869b04a202e4449850911151a6e30d86191126220c25488788a6f16e42d788130172094424b840511c5094613786190c1a1874402855d0a6e224c44585d104a114de30e886284a320240d186190c1a14dc128869b0d761cec44985710c6d14de30d86190c1a22a445a889d0ae218dc1aa8536901308d442e48059012205440288190baa08d42b8863704a21cd434cc71f0d31204e30d86190b7216bc485840b098627dc5128a6d13c6252c0e084df1025242e2dc85af092e102447147178e3e1c5c2d146dd8e3a1b7247ec7210ccd238e30d861911c6246447b84a51215238e6f488e311f937a625384ab11d914262e885710816102424b83130c6e36142844de78e061aba6f2c59b1bad1c8e15e88b48ccb1c8c3324de381ee023c0164de1858220c26ebcddf0b5e15142d3859d0c06375c0cc8dbc9bbf16bc2d38ddd8a520d2c3004ddb812200b26ecc09105f1375e2d785a70c0203e43014dd58b360be26e9c3ad0915374636783e49b9f021c0164dcd81f200b239cc22b05ed1bae30d861d021504362e984a7079a10f437586f30d621ce414785330c6d042e085810c9b97186c247410b8012042a471c4a911c5372611982310059371e1128dc58b0608426e1c0a301d6032a0a9c17f02a537066d984550aaa0f5c1ea8dbf835e06ac00a4d938c3216346c94dab8c3217942c2863e834f068c0d381529a3f36ac31f46d78e3e1b5a29bcd1f0a6d36f6049802c8523185407f846b05211ace35d86b29b77088410647038e221c0a6bdc615057e35ea6dccd210e4936de6c485549b6b02140354db38a9616f422a4db1862e14226c7c5650c5533fe2b186aa8a6f1c2429b4cfd8c3a33f41518cff047e09046c7465f8cbe007a67ec61d0aa606dc0dc8cfc9b5f1c7435046a58dde1a926d6c61d05ae190a206c61d0afe10326d5c5b505391c2e38585369b5315fc31e4da78ad236961b183649b47160c1064da1890a18b42d5844e9b1b18742e0823f0482363422b4d9f8c3a06cc16582a09b3b06cc2aa46e38e621b8a6cdc61d037204141514d99804a00a40a04d978afe190a6aac5811aa910c605180ce885b10b40148430881b0b343214407881a16cc20343658b0215521b0c36506c200526cac5e70c79364e16b863e85b30b6431f470789ee13ec0b646598cb21c1c29b4d918c4614dc39287310e0d195e32b86ea9b1f0da46c6c3670029362e00881089b0b361439a4d8989f213ec00a4d6f8e561b1638886c49a2b122468a46ab86a61a2e02683748cab0f2c231843a8ca706cc10843939ade1cba0fcc6ab0d5e194c32a868b0dfe1c2c0fc850d072614da6c3c55d0a6d361638f87009b0706940fb4d818a921514159829c9a13342429b4d7f862e14326bec22f03bd35ee11a828a9af3069411a82929aef03b40644d7588760dd437187310d8535ce043806e9ae31b8c6b7c7310e491a36388868c9adb01c403780090042032a6b5c16b0b1205ba6b4c2731acf007c351865f8e1e197a6b2c18b028a055a6b1c18d03fa05aa6b0c1d500a9357e1e784509abb028404f85c2816308f40584d5b85ce0b846558135196d3566078802c98af0bfc1ac832498a706a40d5816c989f313c62b833118a5313e19a8339189d355e101829b029606ea6aac61d035a15526a9c09d0161354660d84471831353e0c282709a9b041c084829b1a9711342aa4d49813a351e07880b09a8b06a42b78d4386ba15526a0c343005934fe0eb80549a7b015402b856f03bd34ee14a81068cff1c8c33f4d39831605140b74d37831a05c269ac6190bba34c21dcc3b9005934ce307843f0dc6196439286228d53183c35486b10cb2195c39286eb087e14bc3114d318b1a0b4c31f4d2f8c2a0d5407f8d2f0cb21aa43718291852216842204d2f8d860dd2696c281050600b2695c34d005934a630885d30792349e69386230e4a1c4e32c87130b45349e29885a305161c5c38f86ac9a4b026c05a4d23804210ba386c6c70a6e195c3864d0b879e186c685845706ce0c9a690c7310d510e5e1f783969a3f194c3994d1d8bc2181267dccfb08ad346e2f785c29a33186c1ae84549a2f185c2b5835d0c6216ac22a4d158ad618ba689c61b079e12ec1b1844e9a23186c1e784bb06c6115a687c7331a1b1c9c3554d0b86c60f3c22b4d098e4e1c22683c2350521341617e833d0619340e398872e9a03195c39c4cff88aa17041514cfd88aa33ee1ea83d70029) (ReplayFast.packedGroup 6 0x36b248ac6191b29244e0458d60921b185c68a490b8c36357a481c0451aad23fe01c8d3e91f3186469846418c32190231fc6190c7d190e30c86428c7b186431e46458c321912229c61b08a5114630d8450854b187415244578c36115a227c61b089d115630d845491ef121c68b462d8c2e18b20a7c4fb029d0c0e27c83028a2f13dc28b451589ee1452289c4f70a25144627b8510853b187414e429f8c3a0a7a150c61d05410a8e30e82a28c63185c318462f8c2e18ba315c6170c5518a630b8628917b183c45e48f38c3636ca021c0690082010c2aa48f1888e042a180c32909f20c042e148ef953e2ce408c8ba091cb170c05688e491cf15340dc81b70b860f461e883d3002923962a6854b00923622471c01100120daa366c39d09c60f1a1ccc6110aee0e6431b8d010d990e7e043839f11b90e6e0d48087011a083c69c81e085ff0e6c17f832691bb010c03548bd8c26185445e48db89f615340ab81e084ff09fc062826891b3314427e8c188c171784203840906020c9a304c6090b4a182a469caf5171e0494624431588520c52468c47d08ce2342467c111024a2ad245cc0ed01d6181245ac00f014605b413648b1916204a40968a9a91632e740928b0284fb178c295827d0c0522ae5618b5d02663122454cb1314f6046458348a7972a302408c8afc8a1715d42ec815d0a15227611781e6907f13dc41f489b8bba1c0244cc119135d222e5eb8b5702322af20fcc5750bb205740fc484597aa2aec08c8b54907f147c2ef86fa9077147c41bc57d0b390b5616a87008d971c443654819902a2b0408c8bda902b04440928aae902725fc49e812513a5202630a81a5057a0a2a402c4f302811cf611281a903c11cc634686ae8e5f05dc506471584f60b2413247018afe18fa37dc57d0a251be62c1822b0b391b9613d85e30c051b6e38886fa8cbb1c7432e801e8d431be438f87288cdb03ac01641fd83fa05b2335c6db0b4f1c843364315885600b2183c7270e2a168a01ac0351bae377c18383150b5e169c2a7cd2d0c090c566ef8dd7006a0c1c30d8091078a0f04188848b0a9e29a452989df09be0c2443643078b36147c295861b0be217fc1838073011a02441e28087076e0f0424586e50cd6153c5108a2f12d6277c4a3818501c21364017845f027607a418a867b02e21c7412286a104e51b9630d8619099119ae539854f88ca153a22fc21d00c21a5c377866a860f17fc2cd851f0a561c241834315944225ac0f78a08860f156430d831509160c442f8802d01a2109c07b80ed060e153c5298a21145e277c22f807f0dc9153e30d854f0d3711ec467454f8c36186423a864911a5117e2d785bb04d2186c30c8a530a9e1a6c32488aa860f1c0422f8a53144228bc4ef818500fe1b942a783071ad11c062328a53144228bc4ef807f0d361b960c286e503d20874349871d0d4209d2372c17102da09140098d6906520cc452f469b8b7616bc134854f0612226a2a7ca09134e092c5174315875a0c5224fc09701790c5630d86190be200b4068842701ee03cc261832b093e28c451289e3131a298c2a782f705f20aec18a454f8a9e192447f8915062e23ba2a7c90d11ce0c5c47c4315854e01fc0c2849f0c361864261861d0a9e1a6c37288dd11e222e42328d29062a08d46b446e586ae11940888d328d3723cc48183171239153e30d845f091e29ca24fc619093e15162a284990936127447245458a8a23cc25289028a8b129c25488dc893f186c30c849f122214de47384ab11f1127e30d861903e6094647f849f11dd07ce25084a311b500d66eb851f0a5614646ef8de504a200d20f5c1eb08b6118c46a41eb921e11bc46840358b5e169c30285450aa2186430d87090d3616e42a78035059e14dc107816f0026003c0f98327099235dc0f5453783d216bc2d386050e12186c30c85f1010e082401680d1084e03dc07684c70a6e28c451289ab13c6282c0c2807f04961b3e10e82730c1b36bc34945378c361c0201ac5af0b4e181430686190c3614dc38486cf006a021c016842701ee03cc372870191c60eb4245870109b213444ef47018c36186448f890f094e2402372c61b1ae60eb41d283110916263452b83e114e51b3e3848411109620fc4208845093a15c42e886370e5e1ccc39887270d9e1b9422d83cb07c610ec184835710720eb441d40358b5e169c302869b0c32186c3808709006a201439e802d076e20240f784c91449202630d8619099225b239ec61b0c3216ec2d785f101a2109c07b80ed04d21cf44a9895d12b6253c4b6807f02f6092c26183a11162229c4b283151ad11cf630d861903de28444e68a25133201dc26183a104960eb4188873c900b16bc2d386050e0218642dd861d100a238c1db802d01da09a416d48058e12186c213802d011a02441e08311091620240f789cd1442285c40289369013254c492896b12c6201626c836f11a91cf650889cd142e286c0bd80e1066235a2380c7090c3618642dc85af0a9e15140b8825f02da004c0f984c9064e07ae0f5840f11c507ce38483b7005a109c2638329075107ae30d86190b7216bc2648327081e298c3e587df062e1f0201ac5af0b4e181430c85370e1217c44ff89fb12ae06140f981eb00f200d448f864f0e821c3c34a821f0e02282c402802d011a0f04499804d11b11c0630c891f0c36)) (q (ReplayFast.packedGroup 6 0xe841934e679cce17cc2fa8a2a9ccf28cc2fb8a6e9ccb14d42204e6389f639860cb81569403156c1848a009cbf13e41864e5d8046023404988da8ddf1bbc3304e5b89ee13e41fc83289cb308b40ce859c9caf092c4c94e5581e202da729ce53128a04944c34e53825204b449349eb93d613f451449c394ea045c4e1467b8cba19ea728cd650419393e04683c69c9b16c42df84f709f6009c07c816d04d137762d885a91bb9392e25587bc94c306540ab45378c66151429b49a994c229ac1f789a89c9308942ce49c3938629d4094812d131e2534723c09d1c8b00e46c44e438b5218a2146c6ed0d660a32720c5390a82084233dc67b027538fe0c7816e9c7b05140aa4e3b847217b41334e39847e06dc14e4e378122024c17a4e35810629ca719c5990b2a15526c6c5c11b1938c62a981b703721c82717cd2d005a14ac30442ff884217841e283c31a5a181430485ab0a3e0bfc2024e2d801e055a698c57f1c4d11a62f18266887710ec2348d309c570f1427383c31a5a1822714c5c51239389e166863e9c4b179c3204e2381d603326c6c45706d23632710c3cf0809387e2258cfc921712bc485469182da0992332c6650d2138762bf89149af312e42c245018bc635e21bbce1d06ed0dc628083711c3b1b1c37e4e1b896618f270cc19702b1385e1a483109c2b17b42e14e13828a05aa708c0f3085d383e295802c9c1b024440245fd8bfa17ec2e140c3801e002406183d09c0b029c05285c28b1f00dc040805500ae37cc03483590b1e38121c0c38d07021552705c23f036e0a8a704c0ef01651b062cb85910aa91a5e36086748437198434b821a9c0f009c2194005817600140af4e058ade35c2701c0f7086538062f486409bff14fc2a981de9bfb0df41c4855484d7060406b865e84c709ac2da82629bf702a42e14df98292055a12cc4ed085d095612c82550b8537de01c80569beb166c17b4065805e01926f9c037010201aa6f8c5bf0b6209a26f7c03b011a015a6f6c19302ad37ae0ca8154803f19bc05e40078cbe007c33886c1017e001c18c4de98066018a502ca5b140a141c53746b98d7219d21e8c3d10811074e0e981549bcb03fc4f14de181e602da6efc2b31b1e06b42d682a29baf09041514dc7811201726e0c0e9019936de041806e8b0f161c2aa4db3807204226d8c5410545364e16b81b31b2616d41524dad84720b2414f4a25855e28926d4c29f054216d42a4863e9b4306cc1524d9786aa0dda6cac0a3019536462a482a49b1f15b46c3c2b70c55341e2c385eb064614422cfc59f0c6d2f561588bd49a030b341598d011a0e18aa16cc5e90b1a0b626bcc27b0b8a18122e5c5cb0e2d35de11d816c9aeb06a41084d71835215526b0c3cb0879140e184850286c30d842aa4d5f855a03fc35448e791ce0a8a6abc5eb0b8534fe01b80149a7703fc0864d338abe188a698c55f146124de2bd89369a5f00ac01384349a53154c0f14d27846a0a32354c6a90519347e07680cc9a2f0d642624d15831e05c2684c023004e0502683c5390a821c6a680c5a50b5a18fc2a4829c99f705746494cf7820a040c14d8db68c1b183410f4cd3852a042a604c0e901912f560d6829c80e301040384ba1807601522c2c5e50b0a18f2534c2cb14d12e5636d8500942f122450b4b55832205aa589c6570b4529ce01f806893330d4c4cc4a6d814603ac06446d780220c9a0d8c211042606c40b743f387e61b5c3734a6983660a72531c2430016041a52fc03f00e1295e33086970439294e28d89578ab6255a521c5f70be6334a4e4c9c9199d28c66b88622944b15843114a21817e286e2d3865a942f15ac3144a13807e01aa508c5dd0c7908a611482270059282e1698a098b1a190a500c50107c61b5437e49ff891a18a24fdc56b090e18a24f1c1a513c527de1b18485089d278e15686231b720a3a4eac56b0c5527362c58914939317d467b49ab8ad618ba21dc3cd08d20d5421d49998c1e06941568d90931b06146b4496d832605624b5c5c50c0525961e5896386ae10ea4afc0a3019125763308697043d256e25783cf089d255e184850092a71564311494f8b1618f24a5c08500dd24de0d086f0919f1b9c21e48b59a121bfa32ac3550ca922762358d2e902b186c6e047438c2635d21cdc60f1a4d088e111839a8e4f08f445a470987861c22148c3550521043630a810c8e43186c67d471f8bae36c238ec61b1b411c6e30c8d1e8d9b0dec366427f8bc209fa16ac61905a90b6630c82d88e3304a44674715824e2052388c56911391c3e11c87148e170af46bc46558c26195237bc0391a750a3e30a828e8de7185468346bd8e4e1bda342c70f0d091a0638786808d2b1c3c34a46bb8e1e1af2341c71d0d0519be38e866e8cf31aec33c46d98de61b6236ac6f30da91b1e37986c68de31c4438546d18e3e1b4235cc6b90de11b8635c86e08e0b1ae43a146c18d721b02377c6ef0e091ade37786b68d2f1bbc34b46878dde1a1a35ac7210d69168e38d85a28cc71c642d1401f8cc6007a330c661003d196e32d801e8517185414542938c2a0a4a146c6150519188e30786228c6f184431b443f8c2610fa21dc613087510f6309843c8883184c220489b8c32226a380c6190e011bee27b86fa806b185c01a49338352371a492c6191b2d247630b8d8e923718646d449198b1a) (q (ReplayFast.packedGroup 6 0x2a9a4b2c6e908b625926b8c56d1b0e35c24b2c49b12c93dbe1a98f6087cb0f241f24f6d828a07827b5c11117e93da62a585c2873708d41cd46df86761b7a1cdc3c907353d9e2d5845494830464565497f92fe29027b2c3370dbd3d8e2ef85109333157c2bd89988bb715ec378439b8bb60e6a220c0ff08813576259876282bf057c342c6850ce111061e584408dab05140b645a39aba02d2258c3630962114a1f1c3e30daa168a7b0c5730de13d7e1e785c29ebb12bc7104d9788c6365a11ec23d00293d2e07f8f4a8d6f1adc3394f5b81fe1f527acc5d70e2d0f9620a83e49eaf18545894f4b88c63d2a220c35708813d560068011020d350e2b38d429ea717ac37d41c7809a158c0e34f51970e2bb40928c409e9f158c3784e31826204cc6204d8d9c6236341514da18b66115a1c5cb7517ee046456f437f86fe0e2c2aa42d785ae36827a5c3cb1e953d365fd8c3702262b927a5c35508813d2675480569d2b3a5401c81e49e8f022c02e45138bbe144a6c5c00d1b15234e00880b49157234c4558129025a2a4a667cb7d17f60464572432186420052664c18f02d92ef60468eea877f0efc2274917999e2ef41f88cc89213245c47a84a512113d161068db504293d0e006806a8db308fc79082a487eb38c46c682a4860f176c18b83070b46093436c83f4996b32dc5ba83df19693d0601c805a99ef0d742b38cf687ab0f541b3844e877f16f42aa43b9877e0ee279fc5691e7b06b40ef4f3b9e42382a79cc5650e0216943154f378bba18fa79ac51b0a153cce0d485690aa935562b483631aa93c86005800f02111c76317853f0e39199e1e186669c1f14a47074347868e0c42473c61d11cd33de30e8cf6800f0ccc0034e8d8a763a323a1c3550e85387e0728f209c2b1c1c70a4d5f8886387a521c46d1abd272652189c891b714ec46d4f2f846a3cba791c0d91e450e261c3838886370ce418d4ef186ce3bc2286c37d0a1939662b48e589e630e946b94eb381ce3aca765c19d1d951bfe27986fe9cbb14ec72e4e4d81da393238fc5730e3d019603a806483a7064c0e949f7896227da24fc0d3093d07f60c681fc8e1f178c387470b8c2a1c2a22fc07908bd0b562f482d4939b00dc4e64e138316384a29ec0ef1aa500d629e80349e5f068c15f828a9e5b177448d471b859a1c6a795c5ed0a2d3ca61a784349b9b06646e64f2783260552792c08d00b93c8e1f78099017d3c862fc8272800f0fbc0034f1f810e0e945094f1d81163baa042c08514e53c6e04881409e3302341c38df69e2f03dc0a04e0d81ee383274bc1ef1d2d3c5629c854903bd19f634a867c9a57066c6954045808e01142aa4eb5811a3ad2789c3a5010e0f1a788c58106b23c3e2b385549e1b1c8408180149bb703a46ed4f0b8bce1c02784c5c5142d3c1e2d585b30c093c1627c84f70b7a16c420287c3867e0c9a109c7cd0f8612943ea420b842615241054f03859e099a780c45308aa0f3c2654eff8b1a0b4c0d9821105da1c6a77ec47308fe1f621c4c61b071200e44798ea89df7147c304423984720b245ea4ee984720b247744ef98106284a77bc3cf097a113a77ac22b1b893bce07780b31aa6028422a4ef1801a00441ea810708a93bbe2d682669ddb0224775c03900a9243e23f890e9dd309ec1334049835e0122773c57d0a211b7e32f86df083937ee0158027085d02ae0558dfa9dcb07342aa4ee39bfa015a770c0f31dbf0d2c0164edd868200b276dc4f102813b6619f83a306493b5e10185549d0b02347424ed5874a021c0354ed3874601aa0f3c4ef01ee10d20eec1dd0a82079a768c69706393b3e223848e9c2b003c0b5816d047a3852766c00900a93b2e07c85ff05090d0e1a183289d93022402b433d8112015217ec2fd067a0c2a1c2c385078d3b1e16c858d1b5638fc1064ec58fb61f6432387d69d8706740164ec184e63afe35286729d7b1314263858b1d7717a431f4eb9805e098603a806284bb097413085c29d6f0d041924081806e020402b4eb5870a015a759c09b01953ac62c586429d5f00e469e4ea1813a3a82756c021004a10d237fc34b01220f1a286c4eb073a393a183c3070dfe1432755c19d0a593aa601d803d0aa93a961fe8ea49d4f0d241864e3d831638f218dc2fb0a0e0c6a752c0ed1b29273604080548d37022401644c1898227320f5cea503d611c434d4ea588ca07aa468c47f11a10166046837d007a0162751c0210052159c1e340a787fe029c0654ea181e602ca74fc3a70649348e0128d228cf701fc33d4e9d878e3a6e2b3838e9a57024c6954e99866e197a74bc03300c11c5638a8a87022a2a426c3c56d0b52361a747ce8f025604544954e9583be079404580569d270fbc4d646bd8d7a1bfa524c03f1b1127e652484d714811cbe06980970175060e0c1872f13f13a46040803700d13a3e4db811312753a362a684fb1d17055c0ef4ded89f637b2744c0f308693a1e01380b69d0b0e1c02b4183830605f44f3497d92fa049c08a897292fb25f408889b69d073a0c49d812512f93a0e093812b124d396e1a08e5a9d03275c08889b892e3260c1f789709cff0f7c4c54e7d89e218a24bfc97f07be28fa73dc0ef016d39e604e80b49cef13ec5304e7589fa275a739c0d5017939c603f895c9cdf015c736c009016539ae2d885bd09ee13e420584091cd3) (ReplayFast.packedGroup 6 0x14c469086f2841f160c0d482251f52083a116c22d0d3120e630e8d9c903f049471846d9836e1b62389c61b1a851c2e0c48e1e8b9f01e474b445d8ba63f1a21bc61b1aad05260a48a6087930d5422e83748737159c2ce429385260f24326877b1cca12cc21b847f055a36ec40f855f0c461c946908809124a0aec1cd8760886f39941e4864d0e9e1dea1e4ce65052615fc48a83c9086e17c4143871309661dec24a842d083611cc778830f19de20e42e78dab05760c2438545cf886e0a4c73283c90e2612cc24a85cf107312cc12288f905a608ac69385b30a7e390478f84548e170f2421b861510721c2c4664713886e0f2473285851416173e3da83e38fbe1af43b543c98be20a4c73287130afe2454216877b086e0c441e481bd1e4a106c40f804d06122bea1e4c2931cca1c4c3bd84730afe10dc18885f1122a10b42e7823507c6106c2e782350c2a207c1e487f706120adc66c481f886e1dca1f1c5650afe24543898615054e24742d2894f11061fcc3fb83c987920f8a3d8c8b118be2d940998acc849f08d412788088e2712cc24287b10c521c4c2d285471c351ec625985390a7e386c2d9844e85271de411a85cf162637bc21b85cf0796119c11a8293057a0aec6d580ff0c2a207c32184971ac21b9c2e587b0903f163440f4b13879618545898f4a9bdf10dc0a88871110a173c11a86150796118c1f14d278afe23e4169822b0df217947d1834d1e25233e169822b05e1220e117859d069a393c288c7111f6a078a18fc5eb0afa341c2ce851104660c7c1e3453386960f1a1f1c3e30612156c2994437886e19341de877a886f1e0421b8e650ef2349c4fd85a511f218543ab8def0eed10de21b8e651e9e07a446788831416285e1d684c4919f3d3c73288cf142e23e27a7c5cf046a0a4c77bc2bd0ead39960a887829cb30d742b584870e25285e2d28a16919f173c11a861507961d3c07f846705260aec15e87cb1b561dac3ef8a0b1eb2125c4674e49857a0e6a6f7c2bd0e1536ee2598a0a9a4f121c77b4b959a8a0b6a4fbc021078d220e2f388f90ead21e615e882a90d738140644809846a20223a7c4b71c391cd60d2828a8e2f06ac0b5441f8ad2160c72443d18aee3d3a1b0c58106c10a4e30a829282a305447e143778ad21cd20a8c64b0ef60f4415f85cf046a107c7c9848508b2243430a887902a20f2c38b86e71cc905467c9848508b2243430a87f910d605441bb855b0dea0ecc4118f9f10e5107e154864b083e1dea39ac22f0e6a077220fc3d1121a107c3a782bf0b9e08d430a88791a4e03fc3bc48798d5e1ab436d8717079605463fc886b0ada054220fc64b0ef61d3c1e8890d1e5e1ab40de841e8e9f192c3bd83d1090a3e4a39acdef03bd1c76242871c8cc706a42c18dba8a67198c2f98b9487a30f44220c64b0ef5108e2b286f887a3108c1e882a70c8e0afc1d984411a4e03fc3e944418d62195c441887908ce1102211c2a707a20adc211441f8b9e107a211c2bf0846349c79780ff0e9d108e2e782350c2a1ab438b83cb0ef1107e11a86150e2e0f2c3fc8e5910d50f463238781050e121477882a70aca18a42d285ab13ee14cc257890b12b6151c1b48107001e028c1e8840f083e108c1938dc91f8a1672299c4850aca18a42d582bf0b9e08d430a8f991a4e35ec07e853308a2125c31b87350e2e0f243bb4f998eee1ab42e782350c2a3e627e3c577095618da7e2c5230ccd3f0e32387809f833eec17c4c3395c230cc0898bf89f7f06a41074fbd8a7e151c2ce4fbb804600841424fb9827a199a6b1c2f91ac60bca7d6c5210bd615f418f851087c70c241f14f7d9efa245272cc47d1cb23cd67ca86ae85270f2c23382929aaf13dc6ab4a5381fe1f3a389cfad0c511c2e0d282350b9e0f2438b86ad0e160a2c091811b0e251af679a86bd14a5368625f83631b42253a7dbc5690b3936e61458db90c453ed60d58e609f6706646ac41038482040c14f4fb181ea05023ecc6470fb13ebe1a68eaa9aaf0f3c6ab4fad8b56113a72cc2a91e5d1a660ca8f151cb1093e0ae86ad0d32093a0a8c22f02a13eae00781069f3b169448e43078ae60c1a067ce05019d22fe7ce88be9f5302040f04fa78fb2191c3ed4de78e16379c2854fa588fe0ab41cd4fa3841606440d84fa1869a0f1a7cfc1a50cb10a4e07f87171eae1ab41494f9d8c8e2302732c0ff052739941494f9b8c2a068c7a7c3531e9d3e661e487169f2f03bc0a04ec980723b227cac04d0612157436283789ba301140834713879210543898dd08a0715b431741518ab6140c4ab81510a323c542ce4f938aca18ba7c8cd210de919662bd83530cb1176e1ab85da9f1f08bc17a4f8d8a92078a7c5c56903c13e262e0823d06ce115a7c3c56903c53e1625387c69def0d7477b4f83810601aa7c0c5e905a21c0211ec23b04793df62a38f7c8d7312f470e44ad8d7212b27bfc5650c513df61e784bd08ad235623f847d11a935c60dd855486ef156c18485650c2e160c1128d7103520d446ff81e302a2012c1bb85029357121c4d546fb8bda1bea086c0ff08ce0432725ce4b0f8d351630d85831a893dee3ed87cf0f7b12a43de4d9d8b0636727bcc02f00ea013a799c5831e65243e233890e9eef04140818d88929f12fc4a74f7587760c3248ac4bd12293dce14c855486230d141884f718262)))) (q (q (ReplayFast.packedGroup 6 0x295449f82610cd21b746928a288ceb275c271820d1302349452a90030422267c41886750dc228a652a899f149a293c4eb84cf09ee3ff420e85f10bee17cc5148faf14b1400e27689d6842308341088980a0030d2c2174fd381120502781c1f108bd28de1c3849493af3c0c10689811fa2275c72a8a3709be37845274a378b6216a451b4fd181de3c6a781c5f1041a26047818a590be6293c1a58e889e0717c427b8f03149e17dc7d78a289e0708344c0834f1d113a0673680549c870eb42464df1875a132251fc3871e4928de3eb8de10c09285629d8e428e7313dc27c8738940739ec4eb485b870e1232418c099149a02f2108c0d51a4a267a106c2111d02083449f89d70252400a108c21109e220c4108854b0b7a294409a811d146e26e414a84eb089e042a418c2111fa228fa108c20d127e02247e99001145216c42d48d090282084407480f71406267c6f88a4f0c0a092c2fb885a841b049409889d7146e0b848008fd3023226e409289d7200e1c1c501813314a204c451b8a15145216c42a1854d0b7e28fc106826503da091c416863f0f0618d43248a5510620acc47847079a1208462a1854d09ee13ec0b787071e060b3c1085007826629440928fff89e2275a781c5b10b7e05040748f029fa73f4c49f812502623ffc4eb4fd3a00228a427b84fb0116401c7e98a0303fa06340b78a3f1cea03a47e88140a00f275c74081270a6228da802c18d03fe1c1a800d0052002275a802c09105ca28fc7d88fd18b62150c2758fd114a940068008125025224fc801cf1914a140064dc8e8102360bac51b45ff833a17fc7b14ffd865e16c42df85b709ee16a452783331cd63ff27efc08700d129361f484f709f20fb41f88a4f0e8629327e9d0011fbe09bc0ad85b10b7e16a42cd90030c063f4c52c84f7115e141c526833f1b91400e13785b10b5203dc07486071be2216a800c24705ce28fa7ffc2ed146d3f7e7ff85f11fbe0d3c2fb8a4e9fff17d452c4fd185763f42130c02f09ee13e41308391072a1f0c5264ffd860229327e8c6451f9718d43c1495980ee01fc4ac4f998a8614ec7e58fd11f3216727e8cfd10a761be47f8c1911ec53f4611585b10b523fc430189b5059e3f4417b4ff184f63fc204dc997013625e27f3c5430a9a3f9a4cdc24d13353fee2d885a90c0618140798e0e916f03dc45b4ff989ee13ec0c6816e9caf395c4e7401589f613e401f809d00293fde04083ad1be53fd60d18db89fcf3f9c4dac4f709f606440b749b191260ab443249919362264412589b49caf395c4e34fb581f23ed27f9c9d9138e141c4f24ff189ee13ec71f49ef949a13f44f74fef93e20f7c4bb4fed92860f7c4934feb938a27927cfcf9f143921e643c88649fd30f146964fe78456083245bc0911c1d227e44f88d7052622da7f2c48502153f8e1a78fde913322644b9c125022625ca7f0c19d1ec53f7e0cd8d7e9e4f13ec7934fdd9cee077a7edcfdb100135f62a6853b1af93f6e1558864804b00941dd80568d4315643504fd9832205b244cc89912e93f5e1a78d7e9fab00940118d7e9fa70b9c1324fd18b6216fc133826501d2150c29d84f70b3a0d3404881911c1e14b27e7c5b10b7e0b7c7e582649f9b287c4f981c1128927a60c0818513d13f2e27b84fb046208ac0b64fc98b6216a43024fc7830a01fc10f4fc58e0e37c228ec5070a393f0e4f384fd14053ed61a58dc89f53150c29d859c9ceb16c42df84f709f6099c0fe8df0938b39d44e24d6980fe35a237bc0a30ded3e7e4bc83df14293e660c8870683a313ec0e88f269493028c5244f69831a0bda108c08304213d8e1a68d7e9ebf15042a4859c8fb3192c3ec4dcf8696373a7accc19185e07045654169802605a41934d1b847a346a6ddc3631b753d3e28f8f629d8703e42174e97831e05aa38ec2b30e3908ee2f7823b0b85399602b805d0ad23aa2718c79305861da266eccd715ea04c45c746cf830a1b3a66dccdb170e0f7c66e41f78aea07da70fc2b50c5d12de25b86409c030a6c17a4def824a2ba26ddc58b0751367657984d515ed1ce619f83288baf0b4c39c45738bae15ca297c61b1ed2115a1bcc5d10c6d093e2ec824e86e70de429783729aff13dc2964d5785563cba398cdab02d907de15e880902ba1cc40fb4d43833a0a1211fc23f036e0a922b9c5731afd1c6e2bf871a9a4f36842c584bf052a190a682c61b1ebd140e15b850284a315141284ce185a2380266ccb8507c233623c5c79d05261e2a589c2930f292bee3cf82930f19266615684791b7124de2ce8093078d241e12580be91f3106c3bd48358aba24da417c10b1bee06b40f146f1905e0afc41a44638a2e14b21f3c3cb0612118c1f3459f8c2215dc1a986f10d5e1cdc2cf828a8d031a0435148cd8826241a45ac48113311a8623d89570d42188a458c36308ad220e1ae84568ddf15fc70d451d8dde14723a1c34106511bce1178f868ddb0d34761446b88d6158c02687428d9311b41e441fb831a052c0fd816a800b19bc34180048d87074471e469999c2341466f46798aca19de2e286288a63075478e450b957e04cc5ac443f916a142a02dc05b1e8206e415143c9879a12944b1413986aa03fc23b83c90d861b243718679087e136409c43c986aa03fc23b8677087e1bb435986f30a620f2233bc0ff08ee136409c83c90cee) (q (ReplayFast.packedGroup 6 0xbea18cc017063214ec2a689a903bd0c661f0820d1b0e0e5400b801503aa075c18c83f114ce0f7c73d898687e311cc487431980361ce42d8854b0b7e3bcc3838d991a1209a452782e106310f866c38a3700290e5672a8017072a13ac27982e506390e560398fb086df287c03c8968863b16c42a1863d0f060834182897f0c6a39fc535431985120c044cd4313841a0c147f54017802a005c00c820d1e322774722809d00db0f844ba4017802a0064106830509f601b400b895100f2272c0e9859b1fd508861d0831a80db006400a85bd0b7e00240568e8513ba378410683db13b5005e27d84f91a7d005600a801700da088403e8019139601cc7cb807d041a0c147cf422180320834182859b04420bbc4f28e77138908860368019044239d47fc85b10b3616a4303801b0e7237b473384f7115e229421c89b8844339d47fc859b1cae0c4c6f68301044226b2189ce751ff20b9c4cd4301841a0c141258fc31419006e2d885bd0036102a17dc20d1fde0f7c27e898e851308342d485b10c0e3fbc14484fd14dd0a2610683df11f225c4452406d802e01cc78b806c8443083418284fd1f8627ac125899480db0d2c00a807d00ea00640398951139601b42cd9005138e3fcc6e689e5132616c427b85a9139e39d4301824b0bea22ba00bc01500fa01d400c820d060a152c29d84f7002e0884279873909da139c4c98951139627644ee89e10b3640141f8836f1fe60e3c46442218b6216f427984e712a201b420740178b6216f400b840b081212d418d4017802a01f403a8019041a1ce41de8221002e264c27883db1349088610684f713b6259c50e84eb09e2166c80283eb14ce28141b788c8802f01f403a8019041a13dc00b8951139627642cd900507de3fcc18488c8802f083427584f107b608845384015803224b400a8941002e026e279809a84430fb410683090f59026e39c801b867e39aa00bc01512821ce400a8941002e252472d8019125a36647354017802a250400c892d00e616c42de8497002e3c5c20440178b6216fc2db84f70b5236641804015925208342d885bd06260bec00a8927012e026c24b83f1081e006c110828912460e5400b428987e2083417d807314260e4400b422187e2125c10682fb0b6216f42df85a90a5e005c3e3849b0f89006e4938019125a083400d84ef07c2251204dc949003224b400a807309d63c5c00dcfed041900564948019125a03bc00a83e907e20fbc4a4894309d2400200ac019125a01cc00a892300f224d400d859b129a248c189820d0b62150c2a585bd09ee125c1ca840f0752237c27e851b149a23841378ffa802b006449680ef041a0bec4948073002a24ac04c801707223b6c10683050a9614ec1c789450dfe0f6c4a1401b9302252200cc01b041a01ec03b809b0032248c2cd9005129a24c4036894105f6141c1108929063224ac04c8289093e0c7434b8e72893f01b44a083e907e20fbc4a4894309ce0d2c7084289803201ec1108929003601dc491809b200a24c42cd894d00da2504283820d05f601cc27b892705120fbc4a1834b1b9a24e473a824b10b10c66106806d12820bec00a8f1f124e25241f882899da2127a110c07b003201dc4918a49003201ec04d807712464014498859b129a01b44a08507041a16c42de854d0b7e13dc49584ad01ce0c6449d82a30f460a2449e82011d663cc42028dcf0326088218cc01900f6026c2cd894d06320832256c07b003202e218cc1d1044313f449740b992560444493401989f6026c0e98077041a166c00c896f09fa255200bc01700360c62036c3a30635006604d80191e32083472386dd006e362404a859b09f6074c03689c30172088427e8976817302e44d2422187c20832036c09b006e01cc03682211e3910e6106830513de141c7e14019806e026c00c8db4863713dc27c87c2803300dc04d859b09f6074c03985b10a860e9421c8019095a19147e58a4a803313ec04d81d3006e0e441d283a30b7e16c4802801900e6083418285430a9a13dc2568645054a1e0c03481e91f8613f44f7831b13da141c35f87a30d0e0afc0b144ad840201a221cc20d13ea13f453b4319863202f20afc15f017502e605c8017003608341c883a5074620c452e80bd05f60c6633886bb0631026e03f8959144e00dc04d8e85143d026e03f8959144e026c01b8d89012a005c10683e112f2391c4d98a5507220e941d18a231432134c21c83f1095a02f252aca271be625624cbc129022e25e472389b2813700dc6c4809b132e1b7408889b294a317dc3eb4a4f9f9235fa526c92f1cee24e2515c9bd0222261a4c2ca6702522612514ca29022e045451d4a29937a04bc4db4a2780fe01ec49a496192c22972501c0e11455275e2d885bf09ee13ec0b6816f0412099a4dcca6f1d2629924cdc9fd1336289a4d4c4fb1a12055a4d1c0e9028126862d8854305ce18fa22fc02f08bd267e1c884a31ef526062758fd092c3299c1f789a4927f16c42a182e10c7d20c65388a5d07e2269229bc54503e707cc29b43eb935220c41f583ed134120c652d83f113451b860748d948dbb028c722420d841a0d1472f467592ea2774099892c84c3139c108c0911e2d08361088a51041a2604130809d1372045c5014261841a02d44c0421193ae3ffc10689810cea26e4750801512c208444eb84e31e32) (ReplayFast.packedGroup 6 0x187c328864f06f2018443f410d8cf238a46f084d31c3209f42f88b6b1722060416f82e116ee2d9413a86a30d2a3f1c0e083871535040608080dd01c22e441708b648203330c5bf82e101b630e2002c4d30bbe38a4153827d12ee3c2433c84871e5a0014280810d08b21e0c69d8776800b0dcc29485df0656134c70c852b0cf2121c784827d0be238a430b85fb085e034407680f7000a0bec72687c702ee15143bc8679090e38a4159810b12ee09f42f88e290cf21164080417782da096c009800f07b217f2080c10101fe2ff2002cf090cf20dcc294842f01ee03b40688e291bc2177c1958f2d09a63864295848712ee09f42f8845905660a9c2b28617000a1bf41bd8387021604340f981770a8907ce2c18f991dad05de0808c3915ce044c5fe4005854e05c42a28005021b07cc4424005854e04046488cc719862dfc61c8ccb178205dc27f82df012e0cc4654867b000a39c403f85a70346295c05e810d0bb504061538181046e040464e8ca3194230a416f8331191209d403f826b0d4508de0c08bcb17a22ec45e782df06622ee413a807f1acd04061258ec104961c1c05d83cd046e0404146454598fa31d46408c1b190631945d982df066205ec1258d6918dd0dce33c84871e1209f471482b30aca134c2e286e50df20dcc40388b7122225ac30485e1098615146fd815905b622e2488c281050623a61dd83c1005922e666f8ceb09fa31f245bc3730b8a1b9433c84871e1225dc13e8e29054e177c269888503e617844b58281078218041418ede83e707cc45b837904a223a245bc7331a1a1fe42bbc1a31af62152128c5770c6e11741bc85d5114507ce0f982511221201e1c186788a6f14dc10946c78b3a1604299450998c6327c27e8c9686e738a427482df11350bee17d8500840f081c1cf855484fb177c2e282bb06e614042f1827b0dca09f41a782fb0f8e22e47078dc90a110bee45b82fa86e7201c4bb82bf05820aec33c84590bbe134c30b89790d8e0dcc784881b0dfb14a42c1822b1f460eb41e08fe700811b1e15f874886e7213c28c89570dfa1b1c184804d06e525e62b286f9103525de71482b30ee1201e15d889b0f051fb640382bd0fd91fa616082bf0fd10bfe1e784af05fe115a4b8c449021125be6f78b8092cf13cc09f813d078638ba4b2c3c5078634b46fa86088c2734043c145db910a184c43d85db12c925061598879891a3e4a40ecb5d02562a4a316c62d0c5e16b46d8471790f20afc161881c8d0f06a438b466b833206540ee4669811a073432fcea91dc5196e03e865e88c33c8c1998a1a883b036420e866b0d0d057e239877a80c3118424e8d6101fe2502002c0db00fe196a001c179000a19a403080010006057a2efce290aca177c28f883b05d225aa1bcc57106f11bee159890c8dab062c36a45238c2e15f42b2855482cf059c29186fa8393072415981ba86b70d6c18149598bba34c24aac039020d25466b7862282bb0b0c0ae494d8bc23d724a0c2b30f4524f60b881730056004c193493b81b2037c59f45738b6a18120aec15d0ae5225e0f181af035a041a378c6f105860b0444b436b808e0daa2b9c5731b0a1172067c5bd0b6616e42d580ce8e630b643984939869636f249ac0d7017522be4578e129263085c7d44251899e0942107c569041d24be1748fce925318cc4cf423b89f608ea127c2bd049d249e0438ed2896f179c25b4923897e36ea48fc0f101e61822487c22f05623cfa46fc0451a990f4630883d0877f186c1df400781b2001a0cdc34f0336378a46cc1850cf5232e7bb88f2919316942d5840a915f34e428f841f1c79220e1fe8d1e88eb23e43eb825588261f22075c7a10f3211d43d340a781d6029c12a80c9019a100c702483f8ace12b441f84f7006a20ec1dd81fb18ae38ca037c523106d01061cf806f00d60f1c02085831e1d0cee0bc80d90676086a35bc0dd04e10b1605d86b7058920c601c844702111f1e1318d7704cd1cbe25587c48e0f05ec12582731d7e030235fc1f103de326a35dcb2f165607b45994697890211dc48f468b80f201f4542468781b202f232ac56d03ba078c0a381568c5334ac6e686028c0f092439745db910a176c43d45b7963e07d460e451b824a044455541f7834a07da277c15d0ae513a62b2857f0b39043e224810e89a717146c744ad8afa3d3a232c4650abe28c432a42fb84560b3c17d449f846a36e221ec5630d1510e65b08ac902322f82146c28d08790f865b18a4117c50e5646c8c6086df2a445ad811316910c660708b7a860315847fa42fb84f60bda0e5cd6b1aea05aa040c1cb1741005e24a8883091d00560408019002e264c00a82fb070e371c6c3849485f7005c4d2808103a714ec2d482fa8103006400b8993010214ec2d48e7c8137113c46840818032005c4c9854b0b7a13ac27883bd089e23444d24017802a152c2de853b0b52005c1ca81d3013613ac73e84f109e6113c1f583010b360ef404088d106dd0c0610685a90b7a16c4302840b1cce0c241de88ca85f718a477e41d3802a0bec7928387139a074c1b7807300aa150c1c482898a7616a431483f083a7005417d8f25070e01cc02a80091dd60e5400b84fb03a6166c73a8ff91e2e006c704873905120c044c88a2d023a25ea17dc01700e63c5c1f08d87002e005427d8efd14ce0c640e9859b1cf6))) (q (ReplayFast.packedGroup 6 0x1afc35d46c7824a04a457f4699985e1a645ab46b18a7e34a229cc5391f19181e36386070d622a2409b8b628d8f1b1c0958127025e2a62363cf51025204b454846b1826a207c56546079582207c5ad40d38c0e034a353cb67159e04645f3469f825204b454e469b824a04a4542469982662af234ac133159d06c62c681b08cff2eec65d824d191507660ec8ee481a7034c59c80d716b1195e124824d191d19462f487c68c6f06140bc8c1e8c0f036c31b43198a120c62069c0dd01b6034c5d540758c0e2c7c03a8abc8c6f038406a8b3a8c0f01ec03b8a7e869f0d3c219449b893618da2fdc0db0bf517f603c807d14f517ee06f80d31759177e06a80e31679176e0f681f11611176630c861b098d1756564811f17c1174e2e98ca702fe31ca2e9c181030a31b21ffcc2702f630da067c3ff019d17460c6816a8b93034c12486071d7e09c22e2c04d0ea116861b7812b0e29167e2f5840a8b17046c08f8a8886df20641b7400383de000a2bbcadb16e204645f943f39a120be21e4c3cd07e60f222b8c4b91d6115764b283c3078a1c24696823105ed151607a80910dd914d60a381548a13037c07180e516b10e9e56281c1182d0e160418e9f074e3d0a1a2c08d068a0e12280c0f7085d13fe0078009037505362e1814d0aa907ce5a58bdd024a2ac20d3c1a703e5134e7ad87a88943045c0888b9c893b08d442f449b8baa17442e988a283e707cc40544118232044c5ae43e7898e13142c58f3686e7294c3d0427584ea0dcc3ed424384862c0c54d811d156d090e1218c0f02662d42121c11902422e720a6c14d0376002412143d9832200b21e8c0e111b10e66098812b16c90dce7c287ce86e30dc45618c3d02622d721b8c96f024e207217dc72f0f750afe5778b89024a310a147c3090dd21b9c36286d11b2e04c41f3428d8e2e213213ec1c115d509d613a87d509321f3213ac4a1093a1f12135c76f05861d5a0f9c7eb0586200a0d3c7e90fd905de0bb88c1115a0af4421417782ee20cc161889482ef0b0415f882c80bf0b0415e8796800b177c02f800509a638a413e8977034e17142808177049e0a9c3f9886f109e21b44388f2f1a1e07ca127c5dd11360b7430241f386f2128c250886710d207cc68e405f82ee069c280897704fa19e422c8e29054e177c2e2805f049e0b7430486050a3217242ee85e104d609d442b8859051e214a127c97700be05dc0d3850104fa19e422c8e29054e177c2e2889b049e182430285e104d60a3442c8f351e5d0a3628c828d06f20bec42b84a110a50bee28c8275854e3cbc13a86ae84d7068c42f82351e6a0a2a127c89b00be156c0bb81a70a0225dc13e8e29054e15942ef826f05d209ac1b882fb0df216742c0837310be093c415437383460dcc42884a30b3d0dce0d18615049e3cbc4108f6f0d5d0dc6153885711123cbc2b881f30d5e3e6c43a426b834618541538859111a07cc797887704d61aba17dc5191c520bac44d81a704fa1e0c146837909b21354623405f82ee069c280897704fa38a415385df09a61ff43f787fb0bb20bec13782dd05d207cc127889b0fea1f9c40083530946160c2118fa300be0e6217dc4d3034e14043f785df0ffa17640bb87fb04fa171430486050a3217742f088010fee0a3e2b884a10c6e0a3639b82758db6255a0f9c3b1076e34b20bbc1a70a0225dc13e867908b238a415385df09a612140bb81f30ff21ff43f783cb1e9608d42ec8f5683e7068c7ca86af0dd20a2c11a8f4b10a9069e0d381f284d715741a983d11ec220d44468d35104d07e672584a309421ee20f9c679000a07cc0fc8233046f13b429941f989a6177c71485650cf209f400281f912d617842768d230d8d07e61a38de1050209ec76582eb05ba0ba40ac86f91a2a3c9427686c700e6021c28481f904d609d411b84fd024a2bc213acc4d09fa3112135cb9309fa2e2a11bc12515f107e663f8c1516d231a463c8b270672061c06d81ef14ad07ce0bb81a71c5216042b2859d05be0bb400284d31e4a378413e8309068e2bc45c581251889069e208897704fa19e422c8e29054e14640bb855b12ae0c2450086f506e216846908535051505de3b98005875a0012030cc9909be3082002c6170bbe38a41b9800504f6187c2f8867904fa134c70c8ecb05d60b741748f09054e25dc24386fd113601842648ce5189631f465880e300fe137c0bf86510e7e1d0432e8e9906661a62002cf090cf2121c00284971e5a0432030c0610aba05dc4428889093621ea0bbc177093a1ef20bbc1a30c2a208c43f88730aee07e442a410d9ef61e0c494849d0f7501867bd875512521274407400580c20012080c3c11c1d01861b98679090e3c242e283c11c1e132426285dd084e1812002c679070609f471486790b8a00142f086051bc201846618b7f05c230e41c3812515cd0186714827d0b8a00142f086051bc2040421384d306e63864294852b0be2018417082ed18fa32c40c082750d461a540bb81c10d362bda030c3730b8a00142f086051c5209f433c8de10202043421384d31c3214a429585f100c2306c625818105be09d461886a30d2a05dc0e08387159905de10f80730059018626983731c3219e42438e2905660184088810b17d501864bb827d0be238a42ef82a7030209d434f86a70cfe1c1408881a7051e1ac435986570e76) (q (ReplayFast.packedGroup 6 0x23361178fb68837106c46642558836095246ec8dd0ed125fe10683050f9d25ee0d48e50806700cc78149358a3e3f62493c5e30c0a16b4134434986920f62237c47108dd2426493800d1db1021611580848b77092449a4031806600c454143bf8b7616a429d8631077e0fc413a84c714e10efe2dd854d0a9614ec2a183bf11e6132c106830512f624245de87ce92132424479497b875a23cc2a689770de5221e0d686f287b70f6c66d47fb910e0abc3fd45bb8b761dea421c8430c8e21024bcce170c1125ae560812117b51c4669682f88d630eb426543dd8bc63ba21edccd907b60f745c145bb8b76134209ac13516c116ee35884c684fb02342dd8f2480ef01dc6168b23186a2eb43828c2480ff01fc63b827d195516ee5d08dfc8b5f16bc2dd82668cd72f4c1268ca48a0f25ac62c41e39576141c56741ab845e15a438881e30cd606ac0ab4389871201524bbc08d1bed25ce2f187c6837f2b8c550824b15ad01fe03f8add038a31aa03fc1c3037e2b4203bc97300fe01dc5964973985a01e4591471784d61c5c42f478b8f161f22283c507158d259620d84131079245613d86088d632454268896519fa357c358890892df06cc1658ef48d6315a41178d5509961ac24b5c127173125964b28915875a24524b2c4d1099625941b1845507ae02d4091496589a2132c1db8df70b02186c3038d49013a0be42cc8dd0929b375430449478b8e170a494c27904ee00b248ac4cb09a11ac630d844f0a8e1ac46ff48c5918a1f82488c4df14cd242673c8f410c0d23961d084ca89a3134447248fb9c1e1802476c02913ed239647284d509b23162358c6690d61238604e8dd089a31344470446f88de1ed2475c61b1b4d239667a84df18bd238626d84dd18b51e5e3f187a905261e5a1b2c56906c923763ac82930eb523163d381510f291c8e4258723118923662ce83b707b1230e3d88eeb094123064ef8113128d1b9e3738bae917322ac34d81f5116522de0e78e4f06fa155234dc69b164922ce56c8b6f024a309a09dcfc700fe04ea456cb8f180e046457a48a38c9a224a44ac2d11b561fb47b482629117222c5b28acd02322f9238cc8950e3122660c3817f02f2319a38cc71903da07c453e47198e322a0244ac5db0232223644681ed03e22c52446cb1703de2fb22edc5db16da07bc585488b91162d440898a9a911704940888ab68083021c0204885866a0ce4676487b8b063e8c2ce407b80f630bc03e8aca80f701fc03d8ade89171cd414581a30e8904060808427084a3722080c5e1084a001443d84c1020215fc380891505c23784669848b1c9e0f82080c87b084e15fc080839a88bf07c422f447f88fe254a43fcd2d0c0521ee43d87830c921dea43dc0050f0121de00282b890eb002c7d5436986d23e22439c005091d128e3c484a30f2d21be1e78d188e5f08f4133443d88fa10f218cc0db0631127624e8864821f011c08744a989521cba35bc1810d6d041e054810690db03bc7e945df81b6177a291c4f70a4521a6210894c90cf11f47ca4859852a0bda3dec9890f7a277a42acc1303822afa429c11702262512428cfbb1dd5213e5cb8c0b02322bfa287c50f1279213653d8133160d203e54f81c117511fa61248247176d1c660f78ad4896312c446e84528de311fc23e87b488cf11fc23346c78de21b1c46182bd11651b1e37888488cfb1b1c38c44ab921212ac25484a711c112ae47584ab11f504ee33e813a8f7b04a408889be824721343de812316c604545a741238fd2048c5a047bd909a203c09387bc909b21345ad87e9170d21364078c410222300a06ac0e101aa2efa250c84d09422f9408e8b64894312840948b50909b303c5ce811118bd20ce78e8606905b036c5be4719952a04b45cb43e187c21c644168aa702662d02416c121023a2a22413cde91d722a9a401c8031779208e5878a8502322c6a410c00b029634f234fc08714e51a5604e8db287a30ce41e8446788ce23b2321c69f18c21a545b34641840e010a2fec6410c8616d46c840758bfa01d239dc73b02260444547481f82de0b640b6481d888e334a14bc29705e520661588a62852f14c417b410780720a5c083480f826a1fa408e8bda836336ac16c81b09017052c0b5480786ba345a401c56f039e15523fec7810e8e0aac3b8451b8a36222a3fcc5a90b7e16f447247f59396265c50f47198e320f8408b812d150d17f603f85fc8fe7046408e811b15d91a1e3438e1303c10806100894a8deb1bf437a8c408c53022c31447ed85b21942219c43301f20bda3f5c1d51e8d1f3600284948b43398c0f043e18b420f8235fc52700591aee35f86bb0f9a32ba3f4c129025e045c5a447e78a1e09a23d0c3d51b151c1606b87a08dfb1bf43828aed0226300a09bc123026e2a9a37ec115025e1bf234fc69f173e049458246998d321f9c096812915191d06085836e8e0f1c1c3f48b528a371d0428d811315191fa60928ab88d371a6c58747e795be04945ba47cf8a76152c1c747cd83ea321a3e2c44709211ef608d8be28f43092c00145a18e322d3c0898a988b1703e4142436f8b420dbc2c58f7116811d0628d8b448e772ab40928b468e2b00ac70347078222044c54e40b9913224b44b980b88e0b04b408b8aae8dfb04ac55a46f59596047c5f146e79546049459f46db93ba274409189ae8d7f) (ReplayFast.packedGroup 6 0x29644368705056e2622382ce550e09269e7858a168e0b269c436866905ee18ec382808d151e015a382c86d1a4a073c02882f705a63a4430c8dfd1d0a3e641f887f5140e26944b487051459269e43689899caa0be2334c4c9151a19a41d68dc68cd319a442dc85b0a0519a6546808913463ec44368d991a12132433482e103ae0eb42c08fb7092207ac6bf85d3134e3992334ca8d10da132408583ad0b023edc2b4849103d60ddc73189890cd12a3626486e3151a132408582b703b6073c54987bd875a2a2c24881eb001600243de89b306c12a4e2648a8b151f002405a4a8d8992042c5468a8f14b22a4651f8122951f390c2814a8d8992042c5468dd302452a3617c84c91a8e0024545c3b7075a015a544c48f019b0fc44d940cb8196033400780a50d212a1e0ed85d907a6201c7a4497b92f638f2540cefd091e29ae35d88dc932729ac4c94a3d892207ac3fe880286470c8c2cf4989931226fc08d8a3c94ff1edc3d9879902a21e1a161c8dd0f2e0b0c160878494fb29f406d80e3173529f662e80df16cd04960928c2c94f70b743034929891e0fc430388ab0d360ba434c896f03e21c8a001c0751156000c34c4843869610d2391c68710861f5a37cc6a70df217cc36341778e4605da19dc6bb195e326c6748bc91666338c03c833a80071b9c001824d11651c9e13b85ef12661c9c7d6808d12511c8e363864b0c9a1c8a0a2c14502d9299635d86868c5f18bc31581e712d5286e19f88b70afa0c9a397c5ef0e5d22ee2f98a1a8e0f06b45d0467f94ca19fc5e1824b1925135626a888a887322ec21c46a78e0e1a9a2dcc5ab0b7216cc2de85a2949f16742c083c6927b17d4321484b8bc23c1c205484980460f1a423ca4f023920de447885680df01bc0b54687906e1a1c42348378c96193442546878c92212200fc9cb030a01ec525821f01ae007c34944d98ad21a1a26ac4d909aa10e2287c5651efe16942d5840b0a1e20dc49e468794c61a1c037c06f02e529e60898b0094ef01dc26d86de8bd7189400d834d0c2e02dc2d180270bd614b2535ca6b023e04c45a34a6b951e046c5564a658cfe09241238bb494c7052c7b64a59816e02d40108ecc948f2ba40998b808caf195c3f48bbe945f2de457081331979117e0c2845e934f262451789a70b92291a416ca5901c220b252ccc3701ba2d8a52ac12d025229e20c7c18f0395197e046865e91cf10244b585c111cd294e37e8bfa949f22b41c58823030a00cc781802f156929364998ba11b89292e5d78aa302262e92524c3cf080e10242f58d0a948329245208abe949304540958aac9483047c5ec49cd8c3a288c79e420b8416198c4e64a318bde1f1a515c0f11a85289e5fa811315b920865aa8e131041288e73181d893ef05e40c28c8c930318747b945fb8bbe17ea092cb73024a2b72422c54b13211426284884487a7073c0ed8554815b0f4c12080ac92d716942d5840890072bb44018c029277015c00683268dfb2e9458d8bf70e0a2fc208ecccf0dfa048408e8a8e8dfb2ab40998b468deb0cc41998cee8007224c49d86e70d36000c45941378dea1bf409b896a8dbf2c946138baf186e1c1461745fb8bf6260406c8b388bf317e436f48bb91762a5c0898b4c917704940888ab28a131424545811316851426092811115510c6618c850914451ffe5f7811315ad1fc661f89f7180102ce009800f064e00a405945cd8b9a22ea3f7c7f10ffe0a4c3f7428d971a046c60241a7834e0aa41464a23986a03740708b60943b05f40c38c849437061c36f49f593ea30fa35fc427084a00b2292c5250d7d22266008aeb02322e1242bc7d71112215c0a88860943306fc0898c0517de09345d14a019d1e27424fbc11315d505260a482a2828b051441049f5970a049457541f5992a335c0fa8b30818702dc05a8de1018527be7ce891a8103022c0408380900704645c3437d86fa200a4f6c1191731227626d84dd159204cc5b04893973231640928b00912339e405a83d71a31068e15481a3009a158c44e488f91221924325888e8933223c15787fe88d712641e6846a9123224c326889093d70ac4487887d9e76055a344c68910f9279644982af1001277e6e482f09397272c4ef812d022e2aaa4efcbf702262b7a4e5cbd7185e048455e48f59e9a23d40968117155923d647a8bd88a17142c5be8c37024a2b92285c50b025204b454748f582422afa289c51303e51fde73c86068dc70eb479243718c6a0dc2344c2af0fed149e1588f8e8523166c30441c78346071c34486e31a420a42289c635111505960b285270a2522860f082b88b9b23d414988a088db11b41e4c3cd0b9a129418b896307921ba438185f30e3d271e246862e828f16046c382b7119a0ddc0a388ea8e7717cc2fa8cbe8a4317b4290833f1dcd114600b845087331cec1cc49c5808a35c245bc569116d26e633e8c549083191c4204433869610ca29bc537118526ce51589dc935b25f44e849a981e639b24c5c48d07c21fac091441193c2262c092894883e707cc2088ac302222a4a1cccb59157e04645ec42bf87320afa4cfc35d1d350e661cc8acd024e2a6a382c0790e09266e2d585b30c05265e5ff8b8102322ba2420c2c1108126564c8845493272b845bc811917f1264630d853f0a8e0d747a4498f9d2e358a4c0c5df0bf62d820a3c1471cc1))))) (q (q (q (ReplayFast.packedGroup 6 0x3512000c10b000202f417782e9027239541b74139800202f40cc82e305d20bbc1c681391e7226221fecf11034504e66928d4701e2003c04f813905090e36000808b017a0ba4177810b09920ff402a8ba100ba002c0048d4702460e344c4861713aa16a41b043fd845e000210ac81f04290fee42d87a487ef023c7cb4359943230d20a8c1d514b105363f881158baa04ac08a8ab2817b0004085822f017a05440f1814d05da18ec191c3ad0347131478584c8829b042c00080bd02a2078c115822f073207cc0a68f811b563c2c69b84c50a120eb412387850f0e1e340d18748829b054405e810b00020e64117836f0572187c1918439017208ac1f0862503c607cc08b82310992131c1fd83f707fa05343e3859b1a0d05362b28617029a1b1c3bd83590bd50c8e08581e303e608ac2fb859b0d4e0c8c3198f811b56193c69b873f0a1236bc123870a8647042c26483ad1315078e17382df06dd054605e8117000208bc119810b00aa01742b3815103c60bb44d183230c2e1fb448e432385da08ac11787fd064618642d7817714690c8e117823300aa01742b38ea9134239d441b41e3846608bc02e856700aa045c17982b90c2e3aa451f8a1482a308bc08b82e705be048c0a8827d0c2e123a0a8c5a9123a2a2205ec001045608c4692846b05be02f47c08ebd099216e45188de1064502f6000822f08d60ae416f80bd0e023c2c2d284c51c863dfa067c4df019e17cc2fb8c3a819f033c0f187dc817b0004117846b054e13243bd83ad02a2192c05e446b800208cc1178a591f2e349408581371bc211ac7c084c9098e123c2b2856b138d11ae085800104663e5c117811714b204dc179822b05b618642358565123a271c2d480b5001e00240dd837b0aa911ae085848f026d0dfe23a843883ef1c542c5400183ee00041bf810b022e09b41b783e10a360b742878f811b56269c7858491098a0adc27483a51f463454235450f83ee0004287826d81223ec20fbce55000104e613b8ebd0bde1cc413641178afe16042644001822e00041bf810b02720edc26284c91e160b841f083c1091904e66ec8000822f045c00040cf8b8a1eca021c2db02da17bc1344001819e010c78b8d090b1e04e4000837f02163e042bf863b054e0ae417084e91b563c2c7d083a51f4605c40fb857708d71c643b2875d0e8a1d8c235876083ef19743b487dd0f261e9438c81f68cbb17dc32a87190ead19565b98bf502322b7231dc879021628f2067c0431e2e34242c7813900020dfc0858f81134e0b844c981590efe17dc03f87ee808704e41bf810b07c212341bf8139021602e42c782f70c76000417c82b907c2189c30c82d3008601d430f86250a360e640c2863905a218cc1d683bb098a1b340a680cf07ee034c21c85f70fae193c39f84190cb915ae2b5862b0b4a16ac1d0840a8b1f000426483ad0b1d17ae32581508b1f1dec0a885398c961dfa287c4c902160dfc72183e082a31f543d487b703461d5209ccf9705ee04e41698d25112a000417c82b90c2e0dfc08584e902a23e841ce848d142a1b0427f80b489b3276c4dd81131285054617c8d25075a37842628d730bd6143c47a877b14ee137426f8a790df904e62638d250b7213240008f9705f20ae46f08565075a0e8420585a513fd02f63d988810f4a1e4c2e28138803f1d2c3aa874902a21d42000c37f0216018c00f8491000202f404883e0817b045c000c37f00c6007c0f584910002042c26c83e11b3215a42bf88cd1e2602f226cc37f00c6007c0f584910002042c6928f9711ea272c0c282f705a618ec03d8895037a233426c821f1f421a3c1c883a511fa1b7c37e81131bd22a1200fc00106fe14e400f82e1134d007e1bf801f00c6042c24783e08a7315bc29c83f38a223eda00fc01f022f008405b401f9a4a00041bf80631f2e0bdc44a82d31a4a06f408583ad09b235cc26283e9091e23d46f0801f022e17dc26d87d6822f045c559812d17c1045e08b81211591007e525801f01321bf2000c37f00c6042c26480011be212440f583e11b3215a41db8a4f074a02f628882e1108d018e15b83f30ca9000626483b706fe1324263858f056e34941f48391037a042c7cb8df1092207ac47a89cb00f6292c0c280d7043e1a4c34783a50cde23f405e80010132018c58d458f9cf60be21bfc6690e0a0dfc7c08fba86ff0dfc38282dd0b1e19a44d3805c8e0b163c1bf86690e0a0b844d38dc690b703fc3e847058cd20bdc31d858f06fe0ae430c8705142a09f2382c58f147d0dfe2c787050cd2042c1bf8a531043186417a812305a218ec7dd8ba100ba0e042d489ad13aa1ff21bfc61905f20bc46e3833d0c760dfc2b589d50fdb16a4754437f81122e846e38f170ffa123c77e8a3b06fe0f6a3dec39b1afe09f22c7c85b0e0a19a4085882103b6073c2c782eb05ba3c2c3de84c48b1f20843348619142e3424044893f05c2268c2c78dab03621fb40b88a80942f20840ed87050cd2186408582f70c76285c24880cd011a3d2250bc1cf0216285c0668dfc942f042c54483809043208450b8a5381123ec250bc7051313042c2478122904319a417c82f11a12022416882d313463a44410849103d6015c005816b1311208617c80890cd20bc44d1863b091e0be404482f105a63a44168839b10423bf44c4c10b14a61de407f87708e0b) (q (ReplayFast.packedGroup 6 0xc9409982b911da0f1c1a78e5d0616057c37a889d11a9007600e8001009201bc00f40bd855a1dc203fc61b11e6264403f406f81123664684850d00de02f451f8e850ad2002c01d8e8a817b186c479807f9e0216041d68e6480df018c15b8a3f0dc63c02031c2b9039e28dc019c8f311d63c0200fc049003a366400f8001012a159403180331f2623dc48e82f1088a079c2d285a91a1205644c98d990c363c6c0488f1301a223b452784bb0b020e84360852d0a2e080c0a5806f048a01fc12a8a5080ff195403f80b1030a01e410f86931b5e353a019c01d05c2025403185650002012400e8d991a12007c30d8f1b012203dc0328445090e23b47898a4f09763d8c3608535005f11d432a80b1017a00bc0c2817f18e100be7818033005e2aca05ecc0515e604645c640b196322a0c08c8b0c80cb3bc47bf85ab044604e2029cefd1005012600e800100ca3bb47648049056e26aa024c06512aa02a400e8eed01123c5c4d18ec910ea0004225844d1eaa3664684861b00923a3402981cd03b20d942be80bd05e1014e000844d0c3600740328eed12aa34240248e8d1e6602a40448f1713463b2401c887508963d546cc8f1515160bc446684cb017a0b6c05887e70b3d01264aa80891e2e268c7648eed007221d422584471eaa3664684861b05c22a2c02984cb1f061cbc0e58eed037a006c77e804902ee0cea060cead1e2d01960328001088e02ae7c98095911e3b12032c0950002111c7aa801d1b32342400f82b9142a15940ac830d089a111c1c78d990c363c7c78d809104c23a740688a4f072216041d0877b0d823744022800f037607a423985d3196a1a2c10e8a570d1e23f437a8aff00ca2cd204ac01d1a1202540ee85691c5a225a04ac01d1b3234246ed8001089a186c46d8f331c6a15a4225844705c20adc04a84cb015615242be81e1146234e477e8a650ef502ae15b82e11b3234246ed861b11b615a47aa80450e5e20da04ac2b705c23664684861b11b63ccc71a85690b0237444668efd0093171c29680ab1c2a17b435d868710ad007600f8001012a111c06086990a160614303804906c612ec30d8581003a0ae42b282f7142a10b478f83a111be01142aa831900ea04cc00781bb03d21dec52b889d0666224a00ec0c10002025422380490b02007c34c83630c3615a478f807505ee23340a381bd0a16061410f86931b5e15a4799815f05b60074122827082bf06f46e880a301a62572099c9b90cfa2d7c0998ac6828f15342d040c1809202541d68976812b007c04a8001009212ec05dc42d06fd025600080490c3616041d683b71e4a39940a385bd0175012600f80010092111c10786990a1606142268f5505ee0be426583e90c363c7c03a82070572159450a8f7f0b4a16b411188ed062203040f484230b060b3c10e8f2911be15543bd895f0d260c6404a8903113a19bc3738907116503062b28f1f00ea1a64285818507d20b6c12280c101463a94200825b11be0c6435285910cc2190c62783350cf9030616d82450aca1a64285818501a609a448185550b22190c2fa82730d3a057c2d380c10dcd088e7ba899e840f01d434c850b030a0bdc30d81bd00c615a410f86931b5e097420f8583059e3ccc1038fa109ee088a12ec50b05b6091412e87d704e611cc416425d9f4e1f64451425b8a16028c75288df0632164449e8272841f01244aa800f05ee0be437b81071be600047aa84cb079e186c4bb8bbd0162081c16d82691f32286c1be840b0afa34bc02142078b0635147cc8fbe80930bdc17c800109960f3c00f861b071a0f8422280490aca121c31288ed108623b428d8399030a0f8422280b909960f3c30d8319087217dc3eb84df040e091416785ef04ba083c6b98d0508161a7435180751152096c17e88fd1d3214242e78bde840f146c05c82db03d2160c103855500ea080c3678509049623bc201886a8093146c1cc818501720f8426582b9092a06f4799838305b635cc12280750092087c3498daf041e0fe41ad85c71a350e3617c800109960f3c05d808d056e017451f886e841f0e6418c84390bee09ca105c08d132106662b485830cc625ec39e416191ba1e5c35d8479118902ee0468a3711e62652058c5b10bde2e52033cf6b16e5007e73c8e7b003d00963f086490fc5007e05880251a4a00040cc8063016a02dc6f08011001e002404a8029004e0c2c0aa80d10042009c01482f70aca293c29685051e2623b403a8391097601441d081bb03d20b3c101820b003e11d44fb87ff043a1a4c347868311fa058403381431651007e31b821d14ae1a4c347866f11fa02ec00f8855074e203c198824b1845082e23a81db944e01da0ccc0b1000202d405b8495014204e622a836311d902ee05d8827162102c60008e79075a132c2dc8d251a3239ec05a80b71bc2121c17c82f70022003c04f8029004e0ae405e85c7086d014627b861b06c6161a012c00114b221b417c81db039e075c17b8051004a04e416d8a591a4a02c47e285210331009630d82cf083e160c10789b51d5200940ccc8eb1c9d02c652c8d250c360b6c0588fc51b4d01460288a588273008c0138e6e80a7014c1058a4d13ae3512059c09d12a902c626585b91a4a0b6c2f780b11bc2102a058c2db1a4a02cc02180b10052008449d405180a23a1444840bd864e132c20580430b62) (ReplayFast.packedGroup 6 0xcc4c9808f1e2e0b9c3fe8889132e17dc01281588067000c01b88f1003a000c04789a305da21d417782e7045608bc0428f930ffa28bc0a580331f0236ac0b98efd0fd207d440d4033911e056200ec049003a00040018033024608bc51f40498006000400e8033006f08bc78e403386de111c303401d8006000411782b9003a14c448987eb007a012200ec0030002007416f81f305d20e641158033097a36ac7c0842d1a6e10e428485f7048e1f5c20988a48067000c11582df003a07cc38b8001000608bc15c801d07c2189c312848705d2186c115823304620f8422183990b361a9c2fa87d7017612ec11d831f078e08dc0b6833f019e10e200ec001000608bc15c861b089a111c43a801d045615fc037401d8006000422382e90a160b7c4558875089a08bc15c861b003a08ac03786c70b2624f200ec0030002111c11782b910ea113430d82df05d208c4115806f1efe15f42d285ad0d21000e001801d14a63954001801d000201cc01b8fbb0066017402988f7104220da029c35d00a500ce00e8037000200cc00184bf007601cc03080b30245018600e8037000200cc25e80031f760b742bf87010b622a1a019c01d006e01cc000861b00660bd409182db088a06a42b48fdd1e6500ce00182b700e60004019844500c500ee014802b050900de7c08003006e01cc01d800080b31dac3b686470ed100ee3718a3f00b23c0201bc001003a000c03980b1006609e413b808d1d0a002c01d8037005a1bb46e2832f0696148466481bd05ea075c15b872301b6018407585b709be019a075c88d0bb607b40f881111639018603080eb195a137c61540eb911a176c0f781111641036e3eb815901d617cc6568c47143a2e3406d8e7081d732cc6268a7d113239c2019c8f30246073c105803281630074039800305ba2a44039801d05ba048c00182771d0a0e1c005815706ed01ce0018001088e113400e8073097a00e430d8f810afe3eec0fb8df71dd60e6c7f08eb507a60f6c23a8507025e04d2039c0030002113400e861b00e60bd40588fbb05b637dc77585830352107c2b38a2303bd02c613b827911d225da039c00312aa00e443a8001088e007416e8bbd056e2a2c0398df3031e24cc6f981610ef501ce01c8a8b099637cc3934003803a395400e80731f023eec7d88001097a07dc1bf8fb11f0212fc25e844710ea370c50980b11b5638fc3bd889d000501ce00e826d003a395400e800101d60dbc1f0815f0572189c24382dd03e601cc7dd81911f4214cc37c8438832312ec0bbc43306fd01ce00e80010c3603ac05c836f07c2057c15c8625014e189c24382dd03e6110c28d827902ee132c2f785c304a614240f6807308461d5a039c51b03e614240f681791f423ca403984390bf6295c20c877a82ef16041d083b111b216747958eaa82bf007472a80eb003a000430d83e10172146c1b7844508863ccc16e82b70e4607cc0f681770a12094c12b894681d7007413680ea82b31f5c45f88410fb5052e5238cd681d70004223801d1a9202c407588751bd622ac0a584471eaa125c78f8223061e1dec476884300ea1a6444e88930d36137c0f88d5116c63d64628817f01be0cdc10d414b800200746a48447016212ec219877b113a11d444940eb9a921a6405888ab0a060664391817703e209dc13c814b14be1a6c47480eb05821a5c3db414b8b020edc37688cc81630b9453d4053857201262438f6713f500c607480ca803f17cc2fb8cc4803b01246cc8d09003e000400e84bf0afe00c404480b30c3623cc4c88e650ace20543de4031803a15fc00080491b32342425f80311b563c6c751852d0b3900c6000801d003e012425e80530afe3e0425f82e105a618e46db84451b8236647018d090c363c6c0778ea311da1fe42aa89ab101600c403cc7fd08ea2222018c36d037a237423a8655016227dc03c821f0cca00c2029c4bf00a61c042d98f1b1a3223b2029c2e11f26052c3fe8fd100a5052e2bf856907e5051e60680d394f23162024c01d0afe0be402484e9009f3edc15c4049803a0be417b863905a615fc7c0801f000212fc25e834d0092111402780b3870e393a024c34d0c3623cc02488b704f9013e30d8d730b2e10b405988d31d0e0d341928d7f0aaa202c231403181a600c40278a8303de2b5a069cb191ef22aca059c0750172146c1cc8555030a0c6421c85f70fae137c45480b303de14240c8880a8167295c20b883c80930f84024880711da02da024c8f30c3611542d585a2803f02cc000801d097a3d5425f801f1b320c9477c8e030a7a3424223844d0c3615fc4678f9305e23c6c02480d11d4623b43de83450b3a06f45118efd0ba61dec0698b7504aa356a069c0d300f2095459b40d392ba1bd45cb8ced07be33ca024c8750c363c6c75188ed0b3a25fc3898511009102ce000801d097a12fc00f8ef90dc23424223844d0c360b840d88dab0ca2342417081b110ea36ac0b9857f00de3bf4535401f85f221d40008447089a3d5400e84bf097a186c7c0857f05ee10c4169806f057206f4466801f069a02cc1e9832501a608343fa80151ec610b40ba895d02730cc419b8a5a80df159415b8a151389012602281ba803f007417b8001097e0b4c52f857f0572233473c84bd1eaa12fc15c856900ea15fc223861b0d32007c753899e803f142c0c28f55069a))) (q (ReplayFast.packedGroup 6 0x13b4055c0ab015a0ef476440ad815a029c27a40b3930a276a056cf190157029c26785f10b6216f42a6853b0b521804302819d0156022407a80bb1a82101413d82eb05de370473183eb03be1a240168a39136e26741978099083902ae2d485b10b7e16f4053852f016602341c380bb0925029e27580ad015613840538074815716c42d48605019a03c46a980aa819b02b427584e3006d02b627380ad0157153405585bf054616a42d8860505ba0a92055c4e3015503064d6897d135e046c4ba40bb9e12361c02e40b182fe05e44f340ab816202ac27584e7016714ec33b88f30b6216a43008605069a067404683bd11a235644d940b1815602b61de8976815713ac055807509c202e42d485b11caa181203ac075125a277409089ae815713ac47880a7806e16c42d48ea11a921812045c2a9038d020604580811cc902160ea8a3e80ff00dc298802080f3150c29d8fe10b3901d642989bd025a24aa039c5430a7616747f082f680df205c02688d680cf390443d40538bb2014a032c2270429018e03b81bf03b61ffc08981ef163101862a485510a82238202dc11315b100be58089ed1819004630d8d4a8007000c00885bf0a9a000401782a3177a004401780338a8635f41178e631f6d00be00082b3002216c42a180011c4e0252010c8f30199004601980110042000c00080610c5a36b402d85ad13aa00ba02dcdad0c3a016c151854903721c1c040833d1f81018600080211bbe0042019c01105660002017cdc700ba3d1c7e04011805e00840008011012900be000861d00060ac404a857f04f900860018039000218740108d0901123b2477687070ade0ac40178e1f088e20c41c08f21048236040ab82e71a7900be000800300423bb415880890e0e1c6c04a402180060004010802f052a00cc16680aa805f149c4288296804308e45de4011859a36a2001c0110006000469882cd0b6a179c6d48d9317aa08fc15281b91fbe00846cc8d0905da0bac70181551fa200ba010c0010022000c6c982cd1a6216d415285411f0217946d485e71a0215fc030802105d228ac2ce40219a4a000c000823f02e600846f0806308ea0d62031cde10006349423a8a19175a09246234061800200440018d93059a34c47c085e5047e05cc6d485e71a0214240f9817705d20e6412380218f261e3c3268794802300447e880610002000c010801100ca00040018e0b1a12367c6d6816b1b320b9c6ed80ad012a030448e80630b5a232426482a31b360c842968f5e80c30084001800100c2019614f85ad123a0252030c0030042000400884cb1b5a36647058d091b3e05ac173806100c7160448e856507421694231859c80c3132c1d68021092a02aa008c02100060dbc72a80610042000c1b78de10002367c7058dad131e37547a980951a4a247405a80b7119200440148e6880c30084001836f0002131c03082f30206351a030c02100060dbc0008dad00c2018c1718a2b1a8e3d7c6eb4063948230ca030c4cb0b02000c010836f1bc205340008d9f1c1636b44c7888704de17dc3eb8dd5075a0e8428a80ce80a7131c6d284ca808f16041ce855480773a0c49689d1026225d2012c047089a0422001c025000616fc2a68001053a0acc01d87c50b62111c6988df0807700ec6cc8d0905da35fc77e8931143d00ee73c80379ca619d2012c001006e0b3422384c9075a009201bc001052a000c2a1853b0fee366468482e71afe1672019c44700660092001c0030002111c012832300671874166829b1e221322012c44712821f12001c0251a1214f40018001050e221c7c980331c7200dc119822b010a0bbc4d18f17028200ec068816b01563c2c77e8cdd00a62f145c3867f03ea025c16240538ff6014c20d866b10b9014e3268498806f00cc0128003006d012615787468077098c71d816c806f09b4178403380063e4c00082cd012900963fb800380020a5414c82b30c3a000c22383fd0f89000e00182eb05da34246cc853d00020a5415980211a623e046d585e71b82380c78f8efd1dfe05c435d877b12ca33345e98ce3173232dc4fb85c8804300041598094803b11bc46a40038002187414c801d052a068c78882b307e23c846c58e791d9e22ac1588f1f073a38cc1d883a1000601d417b869906161b0409981f1125237ac32183350b8e3c2c1ca8187014e10b42ef8a56803b39e4000844d052a0a6430e8e33003a0bdc6938f810afe3eec01d8713078d007614a84471156113414c82b30c3a3c7c719896f0d321c8c0f880038d362954426400180020074019802514b2008430d8003046608ac7cb8137088a012448e80b50b5200da024c001004a008400e803314b2000c1198f97026e1114115861b0ffa280405a8037801e00240dd8e3280430074000800302a2009401982b9016e02d46f0877b0012003c0108027045607242b283d700520bb4174861b0b3601942ca86cd090e189449b85550a4638541d080cf09b100ce1178002804b39e400ec001003a000c0478033004a08bc7a38ba1006e15fc4d08712806f28fc03f4025800600741768033011e3c5c1738001045e009479c84bd00f10096001822f0456007417782ed0066264c0478f1713460b9c6cc8001004a24744d585a50b5a099c3bd8037034e0a341e38d1104a900de44489970bee1b1a012c003045e08ac00e82ef05da) (q (ReplayFast.packedGroup 6 0x16f427583b30a8a246c2278a711e0a00cc2554001806e0d2c00d80211d120834000806d003100ee0108d2f0075000600a8019003600842a585bd0a7616a402e863107e2113c465800080bb005402e801b003201cc1448015041a0c1428c87cf011a150c47983890a623eda039c01b006e00540108d2f0076270a02ec019006e006c00a8021085a3ab42998d130161006600a89dd003200dc00d8021085a3ab469783e91dbe083400a803b14ea0ce427b84fb01a203cc07c80ed130e28b44d2809703122884122824b02de281a01dc0211fad00de00a801b01661dea019c01514ce17dc516401b802a285400d8033077a139c2a585bd002a026a019c543003616c4273863d0f060054106853b09ee13ec4ee8a71003218d41d98a4506362974198803314ea16747da81fd145a281c08080e10bea1472019c20d002a0c6c52e833113ba00640108fe30bfe3d8c7f88a1f145a05d40cb80e11ce2295c7e68df30205006e2d8854300760ef400d8e1b11a200cc00a8a3b13ba01fc0958695128900ce00a80328037005401d80371a4a006c1d9805d09e900de00a83b3077a0f1427a8037002a152c4ad88d1006500de00a84cd11e637dc01b403b802a13d411080ad099e16c42a1803b1c3618fc66980731caa34941de88d114ce26f451689a512c202642fb841c80e700541de88d1136500ee00a84f50076349400d83b300bb133473c88f28077005427a854b078a0ef41d9803b0b36074402e895b11a2038a02ec015099a232c11782b880770054010820d0a8614ec2ce8f63032e00ec468810514cd00ee00a88f3119637dc03a401580f200ec00a83f700e6030405380790076017400a80210a9a02ac0498e670fae03c405d40938a7616a431580931cee3ecc05d833f017101ce03c82ed00f20ba406080a700ba005401085b10a8618f473387830fae0b7c115892f1c6201ca060c59b00f102e62d885bd080a150c31e878300421f5c75983eb0c8e240203ccfa9007601e400a80b91f2d01e603c8fa8814f00ec02e8015004216c42de842d1d120d04692840e80f301e4053805d0b62008448d8f63004e00ec02e80150b6216f42df85a90186354c29780c080f301e47d440c184ea03aa03cc015091e00847b1802700ba00ec2a585bd00f100ee066853b0b5218ac06082ed0075033602e8015004216c42a1863d012903067d4803b002a00846848f6280e727e44e9403b815600ec039805d01560b7c2a185b10c8a04843c140b980423f52039c5430a7601cc2ce80211fc23752039c53b0a86167400a805d0a8616c431e878300e6361c1598a3f01723964220811a80e70084039801500ba3d8c0cb80cc8177083418984df14de13f44f840ab802a02aa03ac54d0a76228202ec0150042000a00ac4cf09e213b4271805d0b36024c05d83c3045e3ecc6e48f2700ea399c073859b0042083427b8015003639d439c8ff907d6060c4828f65140902ee27880bb01823c6401d40cf8be612aa05dc05d09da138c16f831c80bb008429d854300ba16741e18e871afd01e66a9845680bb138c27880210a86153429d83c30b3a0ef403c83c51afe065c02e81e105f2138c27880bb090a0acc05c40bb8a9616f424982b9019e115a02ec5b10b7a16fc2d4805c8173042c05c405d9e3214bc05d805c8243104431a88128237008410683090f65044615583008207287c50381ef12d10406080818902fa27f2080ca3302f62832078c6f31e4d038e10689f309fa29d206dc421020103362a185bd0a9a14ec51b8495091e005c0f08cf7057102ce05989db09b62772059c4dd122102c650a81ea815b04e4106407581c6280c4ed402180ea02b410880ad1bc2008203fca290db500ce51d89dd024e261a010c021007603040198bbc804302cc50a80ad00ea0d2c08080b31d8600dc046802111fe2ef40de807f0fea083427b84f90e860334198842f01da00540688f9901622572066c9d9130604a452e40b3800a040c0598411017201d4247854314221e0c27b84f9015a01d408087430696152c0fc83a90d3e021c06785b10a7616a415c8d2d0e7a398c30140b3800a040c05c80751d9d02b62d885a9015a1812058c0b101b502b672a80ad012201d42d885a91f621812056c075041a152c2de80cd01e202b4227803701662ef46c383f1020b0f7c4c340ad800a377403a8495078202b2081c075015503c606680750b6216f42df85a90a5e21cc07840cd819a00dc07886dd003625dc5de85b10b5218042cd81050b520eb41278102820b153429d8e6303bd040e03a84ca81e301d40028020819b01d42d885430b5202ac01d80b9103a111c24686010c0a377431f83c1033a19b41d6801b098502ae51b80a79b0e28fa03ac0cd09e6029c0668ea1015613b403a40e381ca038c4e740eb93c22704089894881b727a450740a78156036c01b84f30156036c01b820d060a152c29d838f0b7a029c22785b10a8616a473e8a110c0a23443c18a7105ca18d452240db89da0332067c54b09f613e40828f0c819b37741e280ad8b5216c42a740ab8156378405640bb9b0e124a056c0ad0156033c066854b0b7a029c2278429085616c42d4808d0c5221fc0858bbd0a86152c29d80ba819f13cc05540cd814e26cc250854b0b7a029c22784210a8614ec50886770f06234425483ab08cd02ee15889cc815b) (ReplayFast.packedGroup 6 0x165c2c88667006e34b40bb80c505b604cc0978fbf115e1cf2058c17d077a124c0bf842109d602c20bfc421076614a4295851f09ea376c305417d8a52147c2108869095e0ecc19383d512ce02a20bbc84b01f6234c193416b8bba046c380413b92ce05ac17c411b845e046a093c2930f7d046e093811b027605c6149877e82770b8c16f82e7027605ae4a6842b0852372209dc13b024e046c16982d1059a0aec00285dd046a1ff424586af0d661c0c396816b07e200744a7883f017905ae4a987808277049c08d82e305be0b4c16882cd05ce130411982311c3a1ae43a7849702761dec06788dd0c2a0a4c22d83cb0f7e1d444b18357106a1ba20afc2930fb90576326882482771afc4a6412785a21dba092c0031235048e18a894c82370b343b8411585be0b9c091808103c5018627284e100c103fe1588f3c81fb25bc1cf812681e3109406d842713bd03ae27080a881cf16b413240c38426030c17d40cd89da02a2061c2130952129c3dc40bd81861dd205dc11b073e24ca058c037078a0f0c05887108167069424f40ab8f321e1c14987b28153018405480ab091202cc11782b705f20ddc0d5822d02ae002c74240b38ee61dc47a586e90d8a0d5421e87468153018405480ab890a1de2054c06109121dcc309848509120d5403b82b3123a16b4534874700f3158c3088757087a15e40d0870c80ef0ad479d856d035a377c74a81570046064c41740638892362c1b5406180f2120c05584e30076161430c8459141635cc0738ce100c23df4059832d00ee0f142bf8925025a23743c580b9017603ac05e802702e2033405484150da6053438182df05ba245c2fa871f00c61e4205ec07901ce138c01d8ce100c201dc24180ab141611647be83c3078a18642bf812d123616cc05c88dd01761e2c22b853f1b9216743768dd5054e11fc39486d1015101de16685fc80c3138c01d8ce101ce02ac50580790906161430c84591e32112420683c30e9e15fc492832b08621e2c05c88dd057621d40b980fd1ae602ec03b80f101f2018405e80fa81e3155c4f187850f461af43cc40778786354c6e48077017b0b7405e841513e901de2fd84cf05f20ae40de841500ee245c09d812481771efc3d288b50f6502e63d38b130fc102c62cd80ba80f301e405584e30076161422c80e70e9e02e203cc0ab09c600ec2c2861908b2282c07383c50e9e15fc492840d1f020ef409682bb021603c407580b101fe01e43d6879d116a1d82058c7bb0f5e1e7c45a876280f303fc1ab86c9094a1ba405880ad087601e4365857b072e045207fc7ab0f361d7c2af8de481e31e4c3d287bf0fa21f2415680ff046a129435440eb9d66388c05340e789c63cb401d40ab89c600ec1d783b50156368475884c10b0a282c1668a7300de0ca449140ab8756124a01dc03b0f0101be7aa80b2807700ec0af83bd092605740b3403b82be0ef4249815d079e0f0c1e284e308b200ec0598a4908ae039c6928351108a10e43cb836f07ea00cc16e83990bee01ba01dc15f077a124c0ae83b30786138c22c8f19089202ac7aa80e7113e00ec2e640e7879e0ecc1e185ef1c42102419380c501e100ee2af861b0076046c073403b85b603ac11782f705ea29b401d840712d610dc19340eb8abe039e7ed86230e561b14355875481570ef41d9803301d602ac4f286230e561b1440086ab10e102ae4638811144a219c395406f91ae157c055806f01ce34ca0aec3b307860f146968efb05fe21a430483270b3605747aa415f8f06057c0b3c6470efd05962c885970b361bac6c5810b06d605540a58e0082c322bc7df415f877a0ecc1e183c51a5a00dc30485191baa0a9c0af82bb0eea11fc3928d0308ba1a843d6415f8c12146402e415d90b20be20acc1a5087d004607f87a680030004008415580021b02040c00101010546000865e80a70004029406180020182023c001008d052e00089808293000413e413980020d9209ac0011ba104ce0008f48825f0004320404180020102096c0011cc904ae0008d04825300041b04127800220e2022c00100890486000871282370004799410580023c42081c0011c6504060008dfc81f300042aa40f182ce199a075c5610abe2032073cd6f06e9038e32387a481c3191c3d940cf95f61f42066c79b055a1ee43cd87891c921d7a061c7770efa1dbc2778756818308bc15889eb05020be205dc2e30c1102e63e987df0f961f041e487e080cb019432940ad815a1d7a024c0490f0102ce006801306ce1c82058c7990f5e1e1c3ae8235057a290a056c7690ece1d8c1e487608157205c1578920815310541f280af0871029e21c85f70731007e00f873b19cd01b603687e48137126c1bc85790ecd024e487822f056206b40a482f880ff298c0b64079974e2a940898bb080eb0da422b40738b5a15ca036c7c10f961dac3ca815d0fbd01763db86a10fc900ee0548818806f259c2ae40338562221a010c58902c9006e06c8460803320cc09140158ab60a3a000c015000200640e940018042006c00085430a7616741a582311bc5008600c803b0037000473d801514ce04141064019877a005450a8015003200042a585bd11a213ac2274019802a006453a801b002a299c00080210b62152c2de84eb0766246c2278a711e0a033a00cc019003713cc00040198042000400a85b10a96)))) (q (q (ReplayFast.packedGroup 6 0x1dfc173802905de066c47c8cbe817f1dfc2fa85f7017e092c5e3819b17990206014808f05de3c5c148402f832200ba02dc22b012e0914014808f00b605046cc8f1701d21dec00282ed00520bbc173822f1f2625b43bf801f0fde159430b85930102000c3178d9d04aa33540e28c7a815f3bec25680f71db9016e057809700520bb417782e7042e016c06482350e6a1abc34680d301a2056c6c185790f05034604780d081a709140478dab1a6e03464d1867e819309140648dab1a6e33ec3d140c990c2218c3248864817f17d42fb8c9f03363262057c75b015e00a417380bf105220943bf8649113620aa05fc15d105102be0028170814b00143b5409980e616b42da819b0c05025e115824500520b9c04b826b0c261dec3c187810c9a226c3bf40979dee1dc2041c0050efd01f62fb877e80f708ac2e840778cae0292034c71d00ed016e11787fc805f0a7c1208c08805b1694073402984623ee2010c3bd0de1006e0108525062a1822006c2db006d001e7fb800d156a00b46928ba50036020c0778f9700522fc402d8bf700fa05e400382e505c22fec60180d70496070c0a18be900d207a4017406984360864197869302ee36bc0cb82730bea3042003c02d003603bc736800d00b62fdc016801b00522fc46038d25174a09340bc8ab500fa020c7cb8f83072213cc1d180071819016e016801b010603bc7cb8e0900123e0c03483af045100a604180ef005207fc017ce6d00d100a604180ef1f2e34945d28ab517ee01f426784eb09e605f46078c0d182203641f688ba803700b4547801a800f001c605401b9daa00b40068de1181e2f8c60684d709ea1dea006c097005e04dc16e800d005e006c01688c1031200a405b401b805e006c006804b89a21dea00dcde10059003601788f5076600bc04b82011396061403d802d1a4a012c06b8099010e35cc03581e90412003402d824b0192034c00d80af12121f0c1f48505017e1a140b140c9805a021c4d4806a815f31540898afe814b326c32b8bc90496330204bc02d012e2bd40898e7b1891016e02d8c26812f00bc01680971caa23d204bc02f005a34940258099026e09bc12480d70b7619cc3528097014a09cc0bd818513961b0c02d83fe814b00bc052802c812f00bc0168d25009602642dd86730d4a035c1248097030209cc052c5f71bc2034a04bcc1902262b4a025caa302262eba020c5e101b61812017ce7b0059004600887d2805b0f84041802d012e0bb417582e10716047445680af008203a40a0802f048a091c0648dc100960024052890b096e01a47c18205096a0a94121863509a500be1f0802d0106025c176838b05d6047417088ad015e01040748141030a037401785f701ca09cc34e86b509d6090c25880d10c6a3d6c31a82c681bb0f840168083012e0bb41c582eb023a0b8445680af008203a440240d18ae2282c25b8d6c815f06141f0809901ae09242dd86730d4a09cc2fb802f09e63c5a04bc8030fe6047c54c404b95b204645b74041967e0464551402d80822d3c55a81311006012c1f0808305da0bac170838b023a22b40168097069a304204bc3e101062ad45a7804b008204c440182ed07160bac08e82e1115a00b419780dd00fa17d44c6402d81ba061403e802d012e2fa435b81c10c19025e0c5819717e230440f685f50d9d01065a78ab50262200c02583e101a203a407a8ba5023a025c05780bf0ce2010417681cb0715010606f83e101ee00bc01489bf0666213c1d1804081bf04f41f040af87c203dc01780e9174a00a41f483ed07de303c1c2884e809702bc025813110060f8408c81d1115a037c5d2824905d6047206fc0af009604640988803027e054c01783e10106091407481411b820bb41f4838b00fa037a0a9c1d1115a0f841228153174a220c6e082431c4a3f2a0a9c1d1115a054c124811c83a30b841f0415385d60f8209fc04b015e208c057804b0262200c02583e105da0bac170838b023a117c45640df81be133c057804b0262200c1f0811905da0bac170813f027a0e2c08e88ad030a17dc2fc82471eca30445f88349114d050e0bd814302a61a04138418383a213cc07b818283a30d2c0e841d589e23c6a0e9c0f3127107462798500839f0d2c12c41cd87ce11542a383631e6e132a0e5c1850cb5071e11281a91f1503f64f780eb1f2501de03b80798df61dec30980050a7101de03b856501fa184c3a387790ee60d5403c41258bce0492078c0f101b6109471b8d2c8203073c08041bf8216030c25041bd9a4a378405b80b5081600a436b41bb8b4a3bba0d1cc530daa0792097c087025d063620088e4830f0f74387827b0592068c0c382f7031a069c1484187812203a40be8915069613cc0c341a38e1e09ec16482f10b3606340d141b18466383a0d3c0ed1271068e48a827b0696378c17941a189e202a20cec2a305ca01ca0ccc58106c60ea207cc57f01f103ae27280ea8297052c09a41298c2e159409441939a6a000c5054191814630220c7cead01b6348a0c4c3a50081061e06d85008307036c21a417d869a0f620bbc13f027a00b20b2c47b1a6502c621080b102671824060c3c31fd102c6002817d077a124c058813308420ecc294851f0a56259c06081651e4a0f143338d2d02ee05fe69283e0826710841d985290a56147c3a783bd006a259c15c83c50b36) (q (ReplayFast.packedGroup 6 0xac13d883b030e178c01a8011000a1824783803b09ea00062c883c51de204b402180011f1635940bf89268087154c02d8042808f004c00b802903d200ac13d82f70ad220ec0c38005008e3c1c027806f08a221d40ab816d124e1bdc0518dbf1f15013e13d80471e0e004c00b802903d200ac0c38011000a013c0288553031a014c35884951de2016e22a80a31b7d014e2a98f07018a031c4748dbf12f20c0a028c27b008e004c0f480110052005c0278d2505ee097c30480730ad2061c0028053018a383c0288157011a3e2a028c14f10ea075c1e0849507c1013e30485290ad220ec493805b01f605b4629806d00f6014a023c013002e00a401585691076061c13d85e3002200141a580db085e03b402386b100a612547788042808f00d413d8013002e00a40f4802b000a061c2b4883b01b60d2c21780ed0bc601bc021804704d205b443a84511336063c531884502a9011e6fc8075020e3e2a021cc53035e08f4134402b805209ec00b818700220014015804301620ef41d98493099a1c2427a4043821615a441d803507e2123c0218073009e012c26483b7008e383c629827e809f042c2638275181e13441b940439bc2036c2638275094100ae0148187002e00d400880051ebe24547de8fb70272378406d8709022e123c0df4017830e09ec01a8029002200ac01180270a5638bc05b8f5f1f7a266c06d8139030610bc0e78e2b089e06fa009c02904f60be44b38013042201ca009c27b00520be44b380771a1236640c38011000a07a40178efb1e0e004c24a83ad009e005c3588051124e010c03dc1691095014617c8d091b32376a027cd0910ea05b404889a3124d004e0f4827b0c123bec01482f91cf6259c6848d99030e00142cb80911bb6249c0b681450346004c3fe8ea707b500be13d802905f2259c108401180a201ec28f85191f02177448d89591a6a00140178615009e1e543b587df0ab615d46f3815900220d4c25f87c0809f00bc03d805106da14647c08005055a02bc017804f00f60ab44b3877b00a211dc1b68d350a32226c15d8959000a02ca028c051005d01ee2bf80290736013c4b3889b05ca18241a586ff09821402028cf810ede014402789670ef6069444d82bb000a1e0411a85591331014602789670bba246c24b889b05763e042bf8d35000a1dec3ae876b0eb2156411a8a4313321d8c0cf8120809f013c03d85dd1236125c7c089591a6a001402887950eb21e1c3c2860f034a157c0b284650e4a1e3432c84bf0f1101462bf8029000a34d44ac889b057601ec02785dd1236007405985191f6e3e0400e8050809f013c2bf89590052001415382f90ffa3edc0d5808d0dd9013e03d889b05763e042ee891b12b234d4014800505060be4153801d009e02cc057404f80520a0c17c80050afe256428c804e803b2344259801c816702cc3da87a70ed6255c7c8880881671a842ac875d01661e62057c7950d421e1a03dc89b05763e042bf8d3500520eb42b3839b107614a41e08d2d05f20a9c03d86b90242067c017876f046a0a2c3578703017902063a687530e923e943a5407b805215fc2b383c1073614a469682f90bba14ac474883b077a00d448d83ad113625640028cd3091e13142138f07057206f408083e080a31dbc3b887470f0208d4088402f92b21dc2014c16b045e08ac002802900f600bc16d8031857201da017c03500a200c41198029046201ec04086b1075a20fc01780050b360e0c1bd83bb1336040c19581b703720d6c786848e81331bac09a40978e9e049203ac5c100e9023e27681a080ef0bc400f82f280db160446c4051846608c403d80810f9a00be0478de1005e08bc00f8018805f023c11881a700da025c03d801f005e026416f8233046200a4040822b000a02bc1f080770ba234dc0fd8f210b320142057c099012e08cc00f822b14e60f8203bc01d00ee22e43ac406d8132025c16f82330462023c00f802900f60204018822b000a132c1f087a11d6e12b469b806c805f026404b82df046608c4047801f005201ec0408031045620fc0178d3701da0eb441f80050d6201b63bd806d11561ec423c86570945026604b82df003e08cc118807b010200c401a822f052e2e843f58149020a164c4cd8d19039a14da017c231005d025e047823100f603cc017408f80f60a42040c315052101ee14182e9006208c4002801f0cce24e44748495077d00c6118822f0466001400f80b10bc21afc01882e91a5a0a0c47d88e9067e2324692808e806308cc11886bf052100a613d85e3006200a413485ad0b361b92014c22b04f608cc117802905be00c402d8187000a007c118812300f605b42be80810216240c090808f892a0062040c22b04f608cc117802905be00c402d8231003e061c03d816d0afa00d408a407b801621d402a836e80b702dc05a8de1123e003c49a8926806308c40d3801f04f600a416f894c805309ec00f82f3030e08bc43b401f85ce0bbc047822b0462016c04c80af003e178c23480e9036218240788030803f0b9c02d889b000a007c014877b0f2a192442f405b80521dec176805b123a0b9c79c801f0052023c177877f0c96217c4d181ba80b700a4173809500062492017cd2b1272182200fc2ed05ce016c71c824500f6016c04b808105ce0bb4122802f05de02fc014808f0efe032478b801e8193) (ReplayFast.packedGroup 6 0x15fc75d889b1b5612dc2b8803f0eb61d843b387630ebe1d643b483cd046a0f242e583070c421ab4117848a807f36ac2bf8ebb1a6e249425980eb0ae2252c01740238e02000e1668925000600fc2da85710046010c2f485e5096603ac36c8173005f00241de802f0d7500fe01185dd000615c402385e5003a1d9c3af876908da35742064023800615c42f285b50b1a06cc16b89190966012401f8a131e8a008c36c881e8093000c48c84b30db206cc2c685e500c9000e16689250bba000a021c04314be0a92023c5e70eed01162c18569035205440e34043836601c2002c00500b101060028048807b0014057403b800a020201cc005017100c6002805c805f0014468401f800a22f200ec0050ed5005600287a6801f00143c04007800e00141de874f0fc21f2c00a800f0f820b342068dab096600743ef83c90fa500560028f810171003e00282d50f2a0ef43da84b91af224641f14007800a0ef43a78f810de2003c166840d1b5615c425980610db2001c00f81730d7602b2007cf81076600bc1de8f8101561d3c3c5800f0bca16143778497019e1b2400a843a801f00141c883bd1f0202ac3a7878b0de200940078317006212cc030810b019e302c1e483fa80633e0450588dd116a1e9435e8784801f003c3c840278ea2191c3aa4007859606cc0048da312de05bc71f802705ee075477c8006805b03843db4017805a005c326879308f20ab440486b30e5a254a016c0110c920a1c30f89b1050e192400b849d00be1cd4359872d08e2254a00bcf81099e07a430f802d0129001600b8004805f1e6c0938788802f023c1de80170ee500961e1832a803f297c0034019862a13d2002c08308821e0c0028019003e005c07e84ed05c202a200fc019002e03ac4924005800a000c00c836d002e1234309806f0aca161400286170afe1ae4004892509d20d0c1a6812f0a5a066442440198f061dcc004857f0aca16741a68005012e020c30b83bd085a000c2c289ef124a39642968eab056e334c1708027029202dc0534013802606b47068019003e022475780251c72298403b4025802606b47068019003e022475782e51e0e00944228f19089d00961728609032e21f200fc19d054100667068239002602240d6861d00320a841518d8d059a0b942da82411812239c00f8057007a009479f81970272030c4e4877e804b006470581571e7d007e00c8e0b0ade03fc00f81568033004c00c8ec9003f0ef46844019802602240d68eaf1c5a004c04481ad1d5e006401c8ec900ee0b3408489ab012a04f41dc4019847203d40ca8284802706b47c3400f82be1e8a004c029001200940228013001e0ba416f8009005e08bc11882330052007c2cd8ee11156142c46186430c6a17d43f14013846608bc5d08f4700aa0d7c2b38019005e00240098f1d003e00c422986e309420ef40864031801200a4012c4e70005006630c80f8802703cc740400f801200bc1178231003e074c00c4009805e08bc11880290062000c2cc83bd1e4a16543338009003e00641f082e90dd603ec05180250295002601d801f005200c4001802f078608cc7d9822b076608bc1de8f251cf202d409b88f5001e002447180410de2004a020c6170392040a01dc01f005200c4001802f078608cc7d98d25077a08bc79284b31cf202d409b809f01420b7c22a8553054a0ae400b8f7f037629fa018c02f003e13d4025402f805e007c014803b008a033404a402f808e02140208047056600c400f8029007601140178487075a042c086888a805f01043bd80470c4a0acc16f85650c2e00c400f802900760114115822f042e013401784490b2a010c081402f805e07cc21682c30bde01d4095404d82160132020c04705660b7c018801f005200ec022822f042e0ef424280411e8e01362898050808f00c400f8029007608bc0238069121a12147a38740808f159430b8031003e00a401d822b045e011c78e82bf009a271c22485950206010c14d83710c2501364d580790215011e018801f045e28fc1b74031803e00a401d822f0062378469280a9008e2964026814d123a25ac23a404d803e00a401d8de10152011c018822b045e0acc026804e80a31f543d487b701161d52027c0b5016e123405088b111d9013630b837b016a13fc0814047803e00a401d80451bc202a404a404582362492018c01f1d4202a401886171b9500c600f8ea101521dec6a4801f1d4216642ca809d00620bcc0228971029500c600f8029007616642ca80a905be011c081803106f6112479d806302521242023c29b0131010e27f809880830acc7f2403b81d6000a018c4d1021e040a017c00309a900ae01482f68043116433c8020802f140c1b68f2506da11f41888747009a0c2457e401380fa051a000c031005a00a40c3827b000a000415c82f90026259c4124001805209ec00b896700020be200bc031005a1dea000c56904f6005c304852b1e0e3bec01a80290022061c2f1800512ce0ef401d84f5000200aa00bc041005e005c018802d0e121dea020c187000a0ae40174031830e09ec00282cf008200c2016c187000a010c009802d0571010e052864900221db2020c035059e02ea016c01304f600a40f485691076005c021896705c225cc07485e301960504020808900fe00b2021c013002e011c38485690052011c1de8013002e))) (q (ReplayFast.packedGroup 4 0x1c1438019083e0014000800c800b002c0038019083e0ecc0078775005a22d40024019801e002c00c800100610066143800b000e006c00c802680370a1c00580070032002c0174019899e02c409980210052259c066842b1a3e3ef41a380c10cce0f141d9803709ce266c0ba82db089e006c061802518be32e467c888501aa19ea005c0110015001e00f80090032001a00fc00f003e006400e80230063009c017c2ab005715841de83b3005a1dd4240895119fd007e00780190006007a00cc00f0a32004400080b100420ef44b380cd0a3e14ac0608559027600ac15382bb005e0b2c1e28019092e00c43118393013500be4b380c100560aec01180010276003c295851f019a004428c83c50766006424b8775054e0ef401080b1006200f401d82510e6e1ccc3628d0d19fe355c3cc4023801215a40118011000200d44b380c100560be415882db0b0601140978160802713ac0094023801e0024003801f82ce1e0a00ec0e30f51002e00580068007000c698400b82360074115801d05b228246d5857100ce021c03584eb001606d476385d6803b00742f48700803b008c49284b301d612dc6d58571003e226c17b8d151ae60072011c4eb1249007601787610ece00743b1875f08da1da200fc57f1d76226c011803900462494259801f092e) (q (ReplayFast.packedGroup 2 0x61de8009001600040038005001a004c020801480270ac40094015801600040038005001a006400a8013806625dc0098092802b002c00a401980160ac400ac00f0056009a006c01d0029001626780b1026600840148967019a0d1c7de80c10766139c4cd844f0186317c6688cb919e20f4467c40018016) (ReplayFast.packedGroup 1 0x1000600143c140038022000c3bd800f0c9a1e9400b81930ed100163bd8649001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22057 : (runProg 6 (evenMask 217) (s22057,get4 s22057 0) p22057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5980 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h26 h64 h78 h79 h90 h96 h104 h106 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z4057 u15 15) u26 26) u79 79) u90 90)
  have u66 := (R (R (R (R Z4058 u15 15) u26 26) u79 79) u90 90)
  have u3 := (R (R (R (R Z4059 u15 15) u26 26) u79 79) u90 90)
  have u67 := (R (R (R (R Z4060 u15 15) u26 26) u79 79) u90 90)
  have u14 := (R (R (R (R (R Z4735 u15 15) u26 26) u78 78) u79 79) u90 90)
  have u42 := (R (R (R (R (R Z4942 u15 15) u26 26) u79 79) u90 90) u106 106)
  have u50 := (R (R (R (R (R Z4946 u15 15) u26 26) u79 79) u90 90) u114 114)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have u58 := (R u57 (R u50 (R u42 Z2954 42) 50) 57)
  have good : Claims4 f s22057 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5087 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1163,Z6416,Z1163,Z1163⟩,⟨Z2233,Z7357,Z2233,Z2233⟩,(R Z3099 u128 128)⟩,⟨⟨(R u68 Z361 68),(R (R Z5394 u26 26) u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1438 96),Z6722,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u14 Z2368 14),Z7543,(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3493⟩,⟨⟨Z618,Z5800,Z618,Z618⟩,⟨(R u65 Z1700 65),Z6874,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R u50 (R Z2581 u49 49) 50) u58 58),Z3787⟩,⟨⟨(R u4 Z984 4),Z6138,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1959,Z7128,Z1959,Z1959⟩,(R u120 (R u117 Z2835 117) 120),(R (R (R (R Z4950 u15 15) u26 26) u79 79) u90 90)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5197 u26 26) u90 90),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1210 96),Z6480,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2274,Z7414,Z2274,Z2274⟩,(R u64 Z3174 64)⟩,⟨⟨(R u65 Z422 65),Z5463,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1497,Z6759,Z1497,Z1497⟩,⟨Z2407,Z7609,Z2407,Z2407⟩,Z3583⟩,⟨⟨(R u14 Z661 14),Z5872,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1805,Z6937,Z1805,Z1805⟩,(R u120 Z2698 120),Z3866⟩,⟨⟨(R u53 Z1027 53),Z6206,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 Z2008 104),Z7173,(R u104 Z2008 104),(R u104 Z2008 104)⟩,(R u57 Z2928 57),(R (R Z4972 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5296,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1280 121),Z6582,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2320,Z7449,Z2320,Z2320⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z5571,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1568,Z6783,Z1568,Z1568⟩,⟨Z2444,Z7701,Z2444,Z2444⟩,Z3651⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6002,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1853 68),Z7053,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2741 117),Z3890⟩,⟨⟨Z1088,Z6282,Z1088,Z1088⟩,⟨(R u120 (R u104 Z2072 104) 120),Z7245,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,(R u121 Z2944 121),(R (R Z5010 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),(R (R Z5333 u26 26) u90 90),(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨Z1386,Z6642,Z1386,Z1386⟩,⟨(R u14 Z2352 14),Z7484,(R u14 Z2352 14),(R u14 Z2352 14)⟩,Z3357⟩,⟨⟨(R u4 Z563 4),Z5722,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1635 96),Z6829,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2481,Z7779,Z2481,Z2481⟩,Z3732⟩,⟨⟨(R Z940 u3 3),Z6070,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u117 Z1909 117),Z7077,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2762 53),(R (R Z4928 u15 15) u79 79)⟩,⟨⟨Z1125,Z6338,Z1125,Z1125⟩,⟨(R u42 Z2154 42),Z7302,(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u121 Z3028 121),(R (R Z5054 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5113,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,Z6436,Z1172,Z1172⟩,⟨Z2238,Z7373,Z2238,Z2238⟩,(R Z3103 u128 128)⟩,⟨⟨(R u68 Z371 68),(R (R Z5402 u26 26) u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1450,Z6733,Z1450,Z1450⟩,⟨Z2388,Z7575,Z2388,Z2388⟩,Z3527⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5815,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u50 (R u42 Z1729 42) 50),Z6888,(R u50 (R u42 Z1729 42) 50),(R u50 (R u42 Z1729 42) 50)⟩,(R Z2634 u49 49),Z3803⟩,⟨⟨(R u4 Z990 4),Z6156,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 Z1966 104),Z7134,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u117 Z2845 117),(R (R Z4955 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5206 u26 26) u90 90),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1216 96),Z6502,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2285,Z7420,Z2285,Z2285⟩,(R Z3205 u128 128)⟩,⟨⟨(R u65 Z430 65),Z5486,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u14 Z1508 14),Z6766,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2415,Z7640,Z2415,Z2415⟩,Z3589⟩,⟨⟨(R u14 Z665 14),Z5962,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R Z1815 u67 67),Z6954,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u120 Z2709 120),Z3876⟩,⟨⟨(R u117 Z1053 117),Z6222,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2029,Z7188,Z2029,Z2029⟩,(R u121 Z2932 121),(R (R Z4978 u15 15) u79 79)⟩⟩,⟨⟨⟨Z225,Z5311,Z225,Z225⟩,⟨Z1347,Z6590,Z1347,Z1347⟩,⟨Z2330,Z7457,Z2330,Z2330⟩,(R u64 Z3267 64)⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5675,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u96 Z1580 96),Z6788,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2451 u79 79),Z7713,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3679⟩,⟨⟨(R u65 Z845 65),Z6018,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1860 68),Z7058,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2745 117),(R (R Z4906 u15 15) u79 79)⟩,⟨⟨Z1104,Z6300,Z1104,Z1104⟩,⟨(R u57 (R u42 Z2086 42) 57),Z7261,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z2999,(R (R Z5026 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R (R Z5354 u26 26) u90 90),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1391,Z6676,Z1391,Z1391⟩,⟨Z2356,Z7503,Z2356,Z2356⟩,Z3385⟩,⟨⟨(R u68 Z577 68),Z5727,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1643 96),Z6839,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2487,Z7792,Z2487,Z2487⟩,Z3738⟩,⟨⟨Z958,Z6086,Z958,Z958⟩,⟨(R u117 Z1917 117),Z7086,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u120 (R u117 Z2783 117) 120),(R (R Z4934 u15 15) u79 79)⟩,⟨⟨Z1129,Z6354,Z1129,Z1129⟩,⟨Z2189,Z7316,Z2189,Z2189⟩,(R u121 Z3038 121),Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5147,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1179,Z6452,Z1179,Z1179⟩,⟨Z2242,Z7393,Z2242,Z2242⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R Z5416 u26 26) u90 90),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1472,Z6738,Z1472,Z1472⟩,⟨(R Z2398 u78 78),Z7585,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3546⟩,⟨⟨(R u14 Z653 14),Z5822,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R (R Z1764 u66 66) u106 106) u114 114),Z6902,(R (R (R Z1764 u66 66) u106 106) u114 114),(R (R (R Z1764 u66 66) u106 106) u114 114)⟩,Z2660,Z3830⟩,⟨⟨(R u68 Z1006 68),Z6170,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1977,Z7142,Z1977,Z1977⟩,(R u120 (R u104 Z2891 104) 120),(R (R Z4961 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5220,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z6524,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R Z2291 u106 106),Z7431,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3209⟩,⟨⟨(R (R (R Z487 u66 66) u78 78) u90 90),Z5501,(R (R (R Z487 u66 66) u78 78) u90 90),(R (R (R Z487 u66 66) u78 78) u90 90)⟩,⟨(R u96 Z1528 96),Z6770,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2429,Z7657,Z2429,Z2429⟩,Z3595⟩,⟨⟨(R u14 Z669 14),Z5978,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u4 Z1822 4),Z6997,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2725 53),Z3881⟩,⟨⟨(R u117 Z1062 117),Z6242,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z7199,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R u121 Z2936 121),(R (R Z4997 u15 15) u79 79)⟩⟩,⟨⟨⟨Z264,(R (R Z5316 u26 26) u90 90),Z264,Z264⟩,⟨Z1364,Z6614,Z1364,Z1364⟩,⟨Z2344,Z7464,Z2344,Z2344⟩,(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩,⟨⟨Z546,Z5685,Z546,Z546⟩,⟨(R u96 Z1586 96),Z6801,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u64 Z2457 64),Z7727,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3710⟩,⟨⟨Z864,Z6042,Z864,Z864⟩,⟨Z1871,Z7065,Z1871,Z1871⟩,(R u117 Z2750 117),(R (R Z4918 u15 15) u79 79)⟩,⟨⟨Z1113,Z6310,Z1113,Z1113⟩,⟨(R u121 Z2123 121),Z7275,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3010 57),(R (R Z5033 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),(R (R Z5362 u26 26) u90 90),(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨(R (R Z1415 u26 26) u32 32),Z6690,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u42 Z2360 42),Z7517,(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3427⟩,⟨⟨(R u68 Z586 68),Z5733,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6848,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u104 Z2495 104),Z7812,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3757⟩,⟨⟨(R Z968 u67 67),Z6102,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R Z1945 u40 40),Z7107,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u53 Z2817 53),(R (R (R (R Z4938 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨Z1137,Z6382,Z1137,Z1137⟩,⟨Z2207,Z7328,Z2207,Z2207⟩,Z3052,(R (R Z5074 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z5192,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1203 u32 32),Z6466,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u42 Z2253 42),Z7407,(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u1 Z398 1),Z5429,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1481,Z6744,Z1481,Z1481⟩,⟨Z2402,Z7600,Z2402,Z2402⟩,Z3575⟩,⟨⟨(R u14 Z657 14),Z5837,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1787 u3 3),Z6927,(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2666,Z3839⟩,⟨⟨(R u68 Z1013 68),Z6188,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2001 u40 40),Z7163,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u120 (R u104 Z2901 104) 120),(R (R Z4967 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5256,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1274 121),Z6550,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2299,Z7441,Z2299,Z2299⟩,Z3256⟩,⟨⟨Z493,Z5535,Z493,Z493⟩,⟨(R (R Z1551 u78 78) u90 90),Z6777,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2435,Z7682,Z2435,Z2435⟩,Z3613⟩,⟨⟨(R u14 Z676 14),Z5986,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u4 Z1834 4),Z7038,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2737 117),Z3885⟩,⟨⟨(R u117 Z1069 117),Z6262,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2067 104),Z7235,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u121 Z2940 121),(R (R Z5003 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z277 u66 66),(R (R Z5322 u26 26) u90 90),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1377,Z6622,Z1377,Z1377⟩,⟨Z2348,Z7479,Z2348,Z2348⟩,Z3341⟩,⟨⟨(R u4 Z555 4),Z5707,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1597,Z6814,Z1597,Z1597⟩,⟨(R u64 Z2464 64),Z7743,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3722⟩,⟨⟨(R (R (R Z916 u66 66) u90 90) u114 114),Z6054,(R (R (R Z916 u66 66) u90 90) u114 114),(R (R (R Z916 u66 66) u90 90) u114 114)⟩,⟨(R u117 Z1900 117),Z7071,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 (R u50 Z2758 50) 53),(R (R Z4922 u15 15) u79 79)⟩,⟨⟨Z1121,Z6322,Z1121,Z1121⟩,⟨(R Z2131 u106 106),Z7296,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3014 57),(R (R Z5040 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z5371 u26 26) u90 90),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1426 96),Z6713,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u14 Z2364 14),Z7531,(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3458⟩,⟨⟨(R u68 Z592 68),Z5789,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6854,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7849,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3778⟩,⟨⟨(R u4 Z976 4),Z6122,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1950 u40 40),Z7118,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u53 Z2821 53),(R (R (R (R Z4944 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨Z1155,Z6394,Z1155,Z1155⟩,⟨Z2220,Z7343,Z2220,Z2220⟩,Z3072,(R (R Z5080 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5088,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1166,Z6418,Z1166,Z1166⟩,⟨Z2234,Z7358,Z2234,Z2234⟩,(R Z3100 u128 128)⟩,⟨⟨(R u68 Z365 68),(R (R Z5395 u26 26) u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1439 96),Z6726,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2376,Z7549,Z2376,Z2376⟩,Z3501⟩,⟨⟨Z644,Z5801,Z644,Z644⟩,⟨Z1706,Z6878,Z1706,Z1706⟩,(R (R u50 (R Z2585 u49 49) 50) u58 58),Z3789⟩,⟨⟨(R u4 Z986 4),Z6142,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u104 Z1961 104),Z7129,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u120 (R u117 Z2836 117) 120),(R (R (R (R Z4951 u15 15) u26 26) u79 79) u90 90)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5200 u26 26) u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1211,Z6482,Z1211,Z1211⟩,⟨Z2275,Z7416,Z2275,Z2275⟩,(R Z3183 u58 58)⟩,⟨⟨(R u65 Z424 65),Z5476,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1498,Z6760,Z1498,Z1498⟩,⟨Z2409,Z7615,Z2409,Z2409⟩,Z3585⟩,⟨⟨(R u14 Z662 14),Z5954,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1808,Z6941,Z1808,Z1808⟩,(R u120 Z2699 120),Z3868⟩,⟨⟨(R u53 Z1032 53),Z6214,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 Z2010 104),Z7183,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R (R u57 (R Z2929 u49 49) 57) u58 58),(R (R Z4974 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5297,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1282 u90 90),Z6584,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2322,Z7450,Z2322,Z2322⟩,(R Z3261 u128 128)⟩,⟨⟨Z523,Z5585,Z523,Z523⟩,⟨Z1571,Z6784,Z1571,Z1571⟩,⟨Z2448,Z7702,Z2448,Z2448⟩,Z3671⟩,⟨⟨(R u1 Z814 1),Z6010,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),Z7055,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2742 117),Z3892⟩,⟨⟨Z1090,Z6286,Z1090,Z1090⟩,⟨(R u120 (R u104 Z2073 104) 120),Z7248,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R u121 Z2945 121),(R (R Z5011 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),(R (R Z5338 u26 26) u90 90),(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨Z1388,Z6644,Z1388,Z1388⟩,⟨(R u42 Z2353 42),Z7492,(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3359⟩,⟨⟨(R u4 Z564 4),Z5723,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1637 96),Z6834,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u104 Z2482 104),Z7787,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3733⟩,⟨⟨(R Z942 u3 3),Z6072,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u117 Z1911 117),Z7078,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2763 53),(R (R Z4929 u15 15) u79 79)⟩,⟨⟨Z1126,Z6340,Z1126,Z1126⟩,⟨(R (R u42 Z2157 42) u58 58),Z7303,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,(R u121 Z3029 121),(R (R Z5055 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5114,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1176,Z6440,Z1176,Z1176⟩,⟨Z2239,Z7379,Z2239,Z2239⟩,(R Z3104 u128 128)⟩,⟨⟨(R u68 Z372 68),(R (R Z5410 u26 26) u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1469,Z6735,Z1469,Z1469⟩,⟨(R Z2395 u106 106),Z7578,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3538⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5816,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R Z1760 u66 66) u106 106),Z6892,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R Z2635 u49 49),Z3806⟩,⟨⟨(R u68 Z999 68),Z6158,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1969,Z7137,Z1969,Z1969⟩,(R u117 Z2846 117),(R (R Z4957 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5207 u26 26) u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z6514,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2287,Z7425,Z2287,Z2287⟩,(R Z3206 u128 128)⟩,⟨⟨(R u65 Z431 65),Z5487,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1509,Z6767,Z1509,Z1509⟩,⟨Z2418,Z7647,Z2418,Z2418⟩,Z3591⟩,⟨⟨(R u14 Z666 14),Z5966,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R Z1816 u67 67),Z6967,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u120 Z2710 120),Z3877⟩,⟨⟨(R u117 Z1056 117),Z6224,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z2058 104),Z7191,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u121 Z2933 121),(R (R Z4991 u15 15) u79 79)⟩⟩,⟨⟨⟨Z228,Z5312,Z228,Z228⟩,⟨Z1349,Z6594,Z1349,Z1349⟩,⟨Z2334,Z7458,Z2334,Z2334⟩,(R u64 Z3270 64)⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5677,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u96 Z1581 96),Z6789,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2452 u79 79),Z7715,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3684⟩,⟨⟨(R u65 Z849 65),Z6020,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z7059,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,(R u117 Z2747 117),(R (R Z4907 u15 15) u79 79)⟩,⟨⟨Z1105,Z6302,Z1105,Z1105⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7262,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u57 Z3001 57),(R (R Z5027 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),(R (R Z5355 u26 26) u90 90),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨Z1392,Z6678,Z1392,Z1392⟩,⟨(R u14 Z2357 14),Z7507,(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3388⟩,⟨⟨(R u68 Z580 68),Z5729,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1644 96),Z6843,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u104 Z2489 104),Z7794,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3739⟩,⟨⟨(R Z964 u67 67),Z6088,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1919,Z7092,Z1919,Z1919⟩,(R u117 Z2787 117),(R (R Z4935 u15 15) u79 79)⟩,⟨⟨Z1132,Z6358,Z1132,Z1132⟩,⟨Z2194,Z7317,Z2194,Z2194⟩,(R u121 Z3039 121),Z5059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5176,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1180,Z6460,Z1180,Z1180⟩,⟨(R u42 Z2243 42),Z7400,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z5417 u26 26) u90 90),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1473,Z6739,Z1473,Z1473⟩,⟨(R (R Z2399 u78 78) u106 106),Z7588,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3547⟩,⟨⟨(R u14 Z654 14),Z5830,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1765,Z6917,Z1765,Z1765⟩,Z2661,Z3833⟩,⟨⟨(R u68 Z1008 68),Z6174,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1990,Z7143,Z1990,Z1990⟩,(R u120 Z2892 120),(R (R Z4963 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5228,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z6526,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2293,Z7434,Z2293,Z2293⟩,Z3211⟩,⟨⟨(R (R (R Z490 u66 66) u90 90) u106 106),Z5507,(R (R (R Z490 u66 66) u90 90) u106 106),(R (R (R Z490 u66 66) u90 90) u106 106)⟩,⟨(R u96 Z1530 96),Z6774,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2430,Z7658,Z2430,Z2430⟩,Z3596⟩,⟨⟨(R u14 Z670 14),Z5980,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u4 Z1827 4),Z7005,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2729 53),Z3882⟩,⟨⟨(R u117 Z1064 117),Z6246,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z7212,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,(R u121 Z2937 121),(R (R Z4999 u15 15) u79 79)⟩⟩,⟨⟨⟨Z270,(R (R Z5318 u26 26) u90 90),Z270,Z270⟩,⟨Z1369,Z6616,Z1369,Z1369⟩,⟨Z2345,Z7466,Z2345,Z2345⟩,Z3331⟩,⟨⟨(R u4 Z548 4),Z5686,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1588 96),Z6802,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2458,Z7730,Z2458,Z2458⟩,Z3712⟩,⟨⟨(R (R Z885 u2 2) u26 26),Z6044,(R (R Z885 u2 2) u26 26),(R (R Z885 u2 2) u26 26)⟩,⟨(R u53 Z1874 53),Z7066,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2751 117),(R (R Z4919 u15 15) u79 79)⟩,⟨⟨Z1114,Z6314,Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z7283,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3011 57),(R (R Z5034 u15 15) u79 79)⟩⟩,⟨⟨⟨Z334,(R (R Z5365 u26 26) u90 90),Z334,Z334⟩,⟨(R Z1419 u32 32),Z6692,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u42 (R u14 Z2361 14) 42),Z7518,(R u42 (R u14 Z2361 14) 42),(R u42 (R u14 Z2361 14) 42)⟩,Z3428⟩,⟨⟨(R u68 Z587 68),Z5737,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6851,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u104 Z2498 104),Z7823,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3763⟩,⟨⟨(R Z969 u67 67),Z6106,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1946 u40 40),Z7113,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u53 Z2818 53),(R (R (R (R Z4940 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨Z1139,Z6386,Z1139,Z1139⟩,⟨Z2210,Z7332,Z2210,Z2210⟩,(R u64 Z3069 64),(R (R Z5076 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z5193 u26 26) u90 90),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1205 u56 56),Z6468,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u42 Z2254 42),Z7408,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z415 65),Z5447,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,Z6745,Z1487,Z1487⟩,⟨Z2403,Z7601,Z2403,Z2403⟩,Z3579⟩,⟨⟨(R u14 Z658 14),Z5845,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R Z1788 u3 3),Z6928,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u50 Z2668 50),Z3840⟩,⟨⟨(R u68 Z1015 68),Z6190,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 Z2004 104),Z7165,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u120 (R u104 Z2904 104) 120),(R (R Z4968 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5266,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1276 121),Z6554,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2316,Z7442,Z2316,Z2316⟩,Z3257⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5541,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1553,Z6780,Z1553,Z1553⟩,⟨Z2438,Z7688,Z2438,Z2438⟩,Z3620⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5990,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1838 4),Z7042,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2738 117),Z3886⟩,⟨⟨Z1070,Z6274,Z1070,Z1070⟩,⟨(R u120 (R u104 Z2068 104) 120),Z7238,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R u121 Z2941 121),(R (R Z5004 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z5324 u26 26) u90 90),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1378,Z6634,Z1378,Z1378⟩,⟨(R u42 Z2349 42),Z7480,(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3351⟩,⟨⟨(R u4 Z557 4),Z5717,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1605 u79 79),Z6818,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u64 Z2466 64),Z7744,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3725⟩,⟨⟨Z917,Z6056,Z917,Z917⟩,⟨(R u117 Z1903 117),Z7072,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 (R u50 Z2759 50) 53),(R (R Z4923 u15 15) u79 79)⟩,⟨⟨Z1122,Z6330,Z1122,Z1122⟩,⟨(R u42 Z2147 42),Z7297,(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u57 Z3015 57),(R (R Z5041 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5372 u26 26) u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1427 96),Z6716,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u42 Z2365 42),Z7534,(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3471⟩,⟨⟨Z595,Z5793,Z595,Z595⟩,⟨(R u1 Z1663 1),Z6858,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u117 Z2551 117) 121),Z3780⟩,⟨⟨(R u4 Z978 4),Z6126,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 Z1952 104),Z7123,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u53 Z2822 53),(R (R (R (R Z4945 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨Z1156,Z6404,Z1156,Z1156⟩,⟨Z2221,Z7349,Z2221,Z2221⟩,Z3086,(R (R Z5081 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5100,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1167,Z6430,Z1167,Z1167⟩,⟨Z2236,Z7365,Z2236,Z2236⟩,(R Z3101 u128 128)⟩,⟨⟨(R u68 Z366 68),(R (R Z5396 u26 26) u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1444 u90 90),Z6727,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2377,Z7573,Z2377,Z2377⟩,Z3503⟩,⟨⟨Z645,Z5808,Z645,Z645⟩,⟨Z1712,Z6879,Z1712,Z1712⟩,Z2613,Z3799⟩,⟨⟨(R u4 Z987 4),Z6150,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u104 Z1963 104),Z7132,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u117 Z2843 117),(R (R Z4952 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5201 u26 26) u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u120 Z1212 120),Z6484,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2276,Z7418,Z2276,Z2276⟩,Z3203⟩,⟨⟨(R u65 Z427 65),Z5478,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1499,Z6761,Z1499,Z1499⟩,⟨Z2412,Z7623,Z2412,Z2412⟩,Z3586⟩,⟨⟨(R u14 Z663 14),Z5956,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1813 u67 67),Z6942,(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2700,Z3873⟩,⟨⟨(R u53 Z1038 53),Z6218,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 Z2012 104),Z7184,(R u104 Z2012 104),(R u104 Z2012 104)⟩,(R u121 Z2930 121),(R (R Z4976 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5305,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1341,Z6586,Z1341,Z1341⟩,⟨Z2323,Z7453,Z2323,Z2323⟩,Z3263⟩,⟨⟨Z529,Z5586,Z529,Z529⟩,⟨(R (R Z1574 u15 15) u32 32),Z6785,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2449 u79 79),Z7703,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3675⟩,⟨⟨(R u65 Z840 65),Z6014,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z7056,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,(R u117 Z2743 117),(R (R Z4904 u15 15) u79 79)⟩,⟨⟨Z1093,Z6294,Z1093,Z1093⟩,⟨(R u120 (R u104 Z2076 104) 120),Z7253,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,(R u121 Z2973 121),(R (R Z5021 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z304 u3 3),(R (R Z5339 u26 26) u90 90),(R Z304 u3 3),(R Z304 u3 3)⟩,⟨Z1389,Z6646,Z1389,Z1389⟩,⟨(R u42 Z2354 42),Z7498,(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3373⟩,⟨⟨(R u4 Z566 4),Z5724,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1638 96),Z6835,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2484,Z7788,Z2484,Z2484⟩,Z3735⟩,⟨⟨Z950,Z6076,Z950,Z950⟩,⟨(R u117 Z1913 117),Z7079,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u120 (R u117 Z2781 117) 120),(R (R Z4930 u15 15) u79 79)⟩,⟨⟨Z1127,Z6342,Z1127,Z1127⟩,⟨(R (R u42 Z2159 42) u58 58),Z7304,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,(R u121 Z3036 121),(R (R Z5056 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5137,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1177,Z6442,Z1177,Z1177⟩,⟨Z2240,Z7388,Z2240,Z2240⟩,Z3105⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z5411 u26 26) u90 90),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1470,Z6736,Z1470,Z1470⟩,⟨(R (R Z2396 u78 78) u106 106),Z7583,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3540⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5818,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),Z6896,(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,(R Z2639 u49 49),Z3808⟩,⟨⟨(R u68 Z1002 68),Z6160,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1970,Z7140,Z1970,Z1970⟩,(R u117 Z2847 117),(R (R Z4958 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z5215,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u120 Z1221 120),Z6518,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2289 u106 106),Z7429,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R Z3207 u128 128)⟩,⟨⟨Z436,Z5493,Z436,Z436⟩,⟨(R u14 Z1510 14),Z6768,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2423 u15 15),Z7655,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3593⟩,⟨⟨(R u14 Z667 14),Z5970,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1817 u67 67),Z6977,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z2716 u114 114),Z3879⟩,⟨⟨(R u117 Z1058 117),Z6226,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z7197,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,(R u121 Z2934 121),(R (R Z4993 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z5313 u26 26) u90 90),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1358,Z6602,Z1358,Z1358⟩,⟨Z2336,Z7459,Z2336,Z2336⟩,(R u64 Z3276 64)⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5678,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u96 Z1583 96),Z6790,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2453 u79 79),Z7723,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3686⟩,⟨⟨(R u65 Z854 65),Z6022,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z7063,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,(R u117 Z2748 117),(R (R Z4912 u15 15) u79 79)⟩,⟨⟨Z1108,Z6304,Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z7263,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3002 57),(R (R Z5028 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R Z5356 u26 26) u90 90),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1393,Z6680,Z1393,Z1393⟩,⟨(R u14 Z2358 14),Z7508,(R u14 Z2358 14),(R u14 Z2358 14)⟩,Z3422⟩,⟨⟨(R u68 Z581 68),Z5730,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1646 96),Z6844,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u104 Z2491 104),Z7799,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3741⟩,⟨⟨(R Z966 u67 67),Z6092,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1924,Z7098,Z1924,Z1924⟩,(R u117 Z2788 117),(R (R Z4936 u15 15) u79 79)⟩,⟨⟨Z1134,Z6366,Z1134,Z1134⟩,⟨Z2196,Z7323,Z2196,Z2196⟩,(R u121 Z3040 121),Z5072⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5185,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1181,Z6462,Z1181,Z1181⟩,⟨(R u42 Z2245 42),Z7402,(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z387,Z5424,Z387,Z387⟩,⟨Z1476,Z6741,Z1476,Z1476⟩,⟨(R (R Z2400 u78 78) u106 106),Z7593,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3548⟩,⟨⟨(R u14 Z655 14),Z5831,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1773,Z6919,Z1773,Z1773⟩,Z2662,Z3835⟩,⟨⟨(R u68 Z1010 68),Z6178,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1995,Z7148,Z1995,Z1995⟩,(R u120 (R u104 Z2895 104) 120),(R (R Z4964 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z188 1),Z5232,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u57 Z1248 57),Z6536,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2294 u106 106),Z7439,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u64 Z3221 64)⟩,⟨⟨(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106),Z5508,(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106)⟩,⟨Z1535,Z6775,Z1535,Z1535⟩,⟨Z2432,Z7663,Z2432,Z2432⟩,Z3606⟩,⟨⟨(R u14 Z671 14),Z5982,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u4 Z1828 4),Z7018,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2735 53),Z3883⟩,⟨⟨(R u117 Z1065 117),Z6250,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u104 Z2065 104),Z7217,(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u121 Z2938 121),(R (R Z5000 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R (R Z5319 u26 26) u90 90),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1370,Z6618,Z1370,Z1370⟩,⟨Z2346,Z7470,Z2346,Z2346⟩,Z3335⟩,⟨⟨(R u4 Z551 4),Z5691,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1592,Z6809,Z1592,Z1592⟩,⟨(R u64 Z2460 64),Z7736,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3713⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z6046,(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R u53 Z1879 53),Z7069,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2752 117),(R (R Z4920 u15 15) u79 79)⟩,⟨⟨Z1116,Z6316,Z1116,Z1116⟩,⟨(R u121 Z2126 121),Z7294,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3012 57),(R (R Z5035 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5366 u26 26) u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1420 u26 26) u32 32),Z6694,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2362,Z7519,Z2362,Z2362⟩,Z3430⟩,⟨⟨(R u68 Z589 68),Z5751,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6852,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R Z2503 u128 128),Z7843,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3775⟩,⟨⟨Z970,Z6110,Z970,Z970⟩,⟨(R Z1948 u40 40),Z7114,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u53 Z2819 53),(R (R (R (R Z4941 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨Z1146,Z6390,Z1146,Z1146⟩,⟨Z2215,Z7338,Z2215,Z2215⟩,(R u64 Z3070 64),(R (R Z5077 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),(R (R Z5194 u26 26) u90 90),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6474,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2267,Z7411,Z2267,Z2267⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z418 65),Z5452,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1495,Z6746,Z1495,Z1495⟩,⟨Z2404,Z7602,Z2404,Z2404⟩,Z3581⟩,⟨⟨(R u14 Z659 14),Z5846,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R Z1789 u3 3),Z6933,(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R Z2691 u56 56),Z3854⟩,⟨⟨(R u68 Z1016 68),Z6194,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 Z2005 104),Z7167,(R u104 Z2005 104),(R u104 Z2005 104)⟩,(R (R u120 Z2907 120) u128 128),(R (R Z4970 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5282,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1277 121),Z6556,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2318,Z7444,Z2318,Z2318⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5564,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1564,Z6781,Z1564,Z1564⟩,⟨Z2439,Z7693,Z2439,Z2439⟩,Z3647⟩,⟨⟨(R u96 Z803 96),Z5994,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1848 68),Z7048,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2739 117),Z3887⟩,⟨⟨Z1076,Z6278,Z1076,Z1076⟩,⟨(R u120 (R u104 Z2070 104) 120),Z7243,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,(R u121 Z2942 121),(R (R Z5005 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R (R Z5325 u26 26) u90 90),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1379,Z6638,Z1379,Z1379⟩,⟨Z2350,Z7481,Z2350,Z2350⟩,Z3353⟩,⟨⟨(R u4 Z560 4),Z5718,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1633 96),Z6824,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u64 Z2470 64),Z7759,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3727⟩,⟨⟨Z935,Z6060,Z935,Z935⟩,⟨(R u117 Z1905 117),Z7073,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 (R u50 Z2760 50) 53),(R (R Z4925 u15 15) u79 79)⟩,⟨⟨Z1123,Z6334,Z1123,Z1123⟩,⟨(R u42 Z2149 42),Z7298,(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u121 Z3026 121),(R (R Z5048 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z5388 u26 26) u90 90),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1429,Z6718,Z1429,Z1429⟩,⟨(R u42 (R u14 Z2366 14) 42),Z7536,(R u42 (R u14 Z2366 14) 42),(R u42 (R u14 Z2366 14) 42)⟩,Z3472⟩,⟨⟨Z599,Z5794,Z599,Z599⟩,⟨(R u65 Z1689 65),Z6859,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u50 Z2576 50),Z3782⟩,⟨⟨(R u4 Z980 4),Z6130,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u104 Z1954 104),Z7124,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u120 (R u117 Z2833 117) 120),(R (R (R (R Z4947 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨Z1160,Z6406,Z1160,Z1160⟩,⟨Z2222,Z7350,Z2222,Z2222⟩,Z3092,(R (R Z5083 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5101,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1169,Z6434,Z1169,Z1169⟩,⟨Z2237,Z7366,Z2237,Z2237⟩,Z3102⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z5401 u26 26) u90 90),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1447,Z6732,Z1447,Z1447⟩,⟨Z2382,Z7574,Z2382,Z2382⟩,Z3505⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5814,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u50 (R u42 Z1726 42) 50),Z6886,(R u50 (R u42 Z1726 42) 50),(R u50 (R u42 Z1726 42) 50)⟩,Z2623,Z3801⟩,⟨⟨(R u4 Z989 4),Z6154,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 Z1965 104),Z7133,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u117 Z2844 117),(R (R Z4954 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5203 u26 26) u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1213 96),Z6498,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2278,Z7419,Z2278,Z2278⟩,Z3204⟩,⟨⟨(R u65 Z428 65),Z5479,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1500,Z6764,Z1500,Z1500⟩,⟨Z2413,Z7639,Z2413,Z2413⟩,Z3587⟩,⟨⟨(R u14 Z664 14),Z5958,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R Z1814 u67 67),Z6950,(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2701,Z3875⟩,⟨⟨(R u53 Z1041 53),Z6220,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2021,Z7185,Z2021,Z2021⟩,(R u121 Z2931 121),(R (R Z4977 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5310,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1346,Z6588,Z1346,Z1346⟩,⟨Z2325,Z7456,Z2325,Z2325⟩,(R u64 Z3265 64)⟩,⟨⟨Z535,Z5662,Z535,Z535⟩,⟨(R (R Z1576 u15 15) u32 32),Z6786,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R Z2450 u79 79),Z7709,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3677⟩,⟨⟨(R u65 Z843 65),Z6016,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),Z7057,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2744 117),(R (R (R (R Z4905 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨Z1100,Z6298,Z1100,Z1100⟩,⟨(R u104 Z2078 104),Z7260,(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R (R (R Z2998 u90 90) u106 106) u114 114),(R (R Z5022 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z306 u3 3) u15 15),(R (R Z5352 u26 26) u90 90),(R (R Z306 u3 3) u15 15),(R (R Z306 u3 3) u15 15)⟩,⟨Z1390,Z6674,Z1390,Z1390⟩,⟨(R u42 (R u14 Z2355 14) 42),Z7499,(R u42 (R u14 Z2355 14) 42),(R u42 (R u14 Z2355 14) 42)⟩,Z3382⟩,⟨⟨(R u68 Z574 68),Z5725,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1640 96),Z6836,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u104 Z2485 104),Z7789,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3737⟩,⟨⟨Z952,Z6082,Z952,Z952⟩,⟨(R u117 Z1914 117),Z7080,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u120 (R u117 Z2782 117) 120),(R (R Z4932 u15 15) u79 79)⟩,⟨⟨Z1128,Z6350,Z1128,Z1128⟩,⟨(R (R u42 Z2161 42) u58 58),Z7305,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,(R u121 Z3037 121),(R (R Z5057 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5140,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1178,Z6450,Z1178,Z1178⟩,⟨Z2241,Z7392,Z2241,Z2241⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z377 68),(R (R Z5415 u26 26) u90 90),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1471,Z6737,Z1471,Z1471⟩,⟨(R (R Z2397 u78 78) u106 106),Z7584,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3545⟩,⟨⟨(R Z650 u78 78),Z5821,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),Z6897,(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R (R Z1763 u66 66) u106 106) u114 114)⟩,Z2649,Z3823⟩,⟨⟨(R u68 Z1004 68),Z6162,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1975,Z7141,Z1975,Z1975⟩,(R u117 Z2848 117),(R (R Z4959 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5219,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z6520,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R Z2290 u106 106),Z7430,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3208 u128 128)⟩,⟨⟨Z440,Z5500,Z440,Z440⟩,⟨(R u14 Z1520 14),Z6769,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2428,Z7656,Z2428,Z2428⟩,Z3594⟩,⟨⟨(R u14 Z668 14),Z5974,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1818,Z6978,Z1818,Z1818⟩,(R u53 Z2724 53),Z3880⟩,⟨⟨(R u117 Z1059 117),Z6234,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 Z2061 104),Z7198,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u121 Z2935 121),(R (R Z4994 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z251 u2 2),(R (R Z5315 u26 26) u90 90),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1363,Z6610,Z1363,Z1363⟩,⟨Z2342,Z7461,Z2342,Z2342⟩,(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5680,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u96 Z1584 96),Z6791,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2454,Z7724,Z2454,Z2454⟩,Z3707⟩,⟨⟨Z859,Z6036,Z859,Z859⟩,⟨(R u68 Z1864 68),Z7064,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2749 117),(R (R Z4913 u15 15) u79 79)⟩,⟨⟨Z1110,Z6306,Z1110,Z1110⟩,⟨(R u121 Z2121 121),Z7269,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3003 57),(R (R Z5029 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),(R (R Z5358 u26 26) u90 90),(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨Z1394,Z6682,Z1394,Z1394⟩,⟨(R u42 Z2359 42),Z7509,(R u42 Z2359 42),(R u42 Z2359 42)⟩,Z3425⟩,⟨⟨(R u68 Z583 68),Z5731,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1649 96),Z6845,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2493,Z7808,Z2493,Z2493⟩,Z3756⟩,⟨⟨(R Z967 u67 67),Z6094,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1942,Z7103,Z1942,Z1942⟩,(R u117 Z2789 117),(R (R (R (R Z4937 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨Z1135,Z6374,Z1135,Z1135⟩,⟨Z2198,Z7327,Z2198,Z2198⟩,(R u121 Z3041 121),(R (R Z5073 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z5191,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1182,Z6464,Z1182,Z1182⟩,⟨Z2247,Z7403,Z2247,Z2247⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u1 Z389 1),Z5428,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1479,Z6743,Z1479,Z1479⟩,⟨Z2401,Z7597,Z2401,Z2401⟩,Z3550⟩,⟨⟨(R u14 Z656 14),Z5836,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1782,Z6923,Z1782,Z1782⟩,Z2665,Z3837⟩,⟨⟨(R u68 Z1012 68),Z6186,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1998 u40 40),Z7154,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u120 (R u104 Z2897 104) 120),(R (R Z4965 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5233,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1254 57),Z6538,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2295,Z7440,Z2295,Z2295⟩,Z3237⟩,⟨⟨(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106),Z5531,(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106)⟩,⟨(R u96 Z1541 96),Z6776,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2433,Z7678,Z2433,Z2433⟩,Z3611⟩,⟨⟨(R u14 Z672 14),Z5984,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u4 Z1833 4),Z7027,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 (R Z2736 u49 49) 53),Z3884⟩,⟨⟨(R u117 Z1067 117),Z6254,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u120 (R u104 Z2066 104) 120),Z7223,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,(R u121 Z2939 121),(R (R Z5001 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R (R Z5320 u26 26) u90 90),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1376,Z6620,Z1376,Z1376⟩,⟨Z2347,Z7472,Z2347,Z2347⟩,Z3337⟩,⟨⟨(R u4 Z554 4),Z5706,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1594,Z6813,Z1594,Z1594⟩,⟨Z2461,Z7737,Z2461,Z2461⟩,Z3719⟩,⟨⟨(R (R (R Z914 u66 66) u90 90) u114 114),Z6052,(R (R (R Z914 u66 66) u90 90) u114 114),(R (R (R Z914 u66 66) u90 90) u114 114)⟩,⟨(R u53 Z1885 53),Z7070,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2753,(R (R (R (R Z4921 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨Z1119,Z6318,Z1119,Z1119⟩,⟨(R u121 Z2128 121),Z7295,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3013 57),(R (R Z5039 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z5368 u26 26) u90 90),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1425 96),Z6702,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u14 Z2363 14),Z7526,(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3451⟩,⟨⟨(R u68 Z590 68),Z5752,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6853,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7846,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3776⟩,⟨⟨(R u4 Z973 4),Z6114,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1949,Z7115,Z1949,Z1949⟩,(R u53 Z2820 53),(R (R (R (R Z4943 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨Z1151,Z6392,Z1151,Z1151⟩,⟨Z2216,Z7339,Z2216,Z2216⟩,(R u64 Z3071 64),(R (R Z5079 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5196 u26 26) u90 90),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R (R Z1208 u32 32) u56 56),Z6478,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2273,Z7412,Z2273,Z2273⟩,Z3158⟩,⟨⟨(R u65 Z421 65),Z5453,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1496,Z6749,Z1496,Z1496⟩,⟨Z2406,Z7603,Z2406,Z2406⟩,Z3582⟩,⟨⟨(R u14 Z660 14),Z5852,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1799,Z6934,Z1799,Z1799⟩,(R u120 Z2697 120),Z3861⟩,⟨⟨Z1023,Z6202,Z1023,Z1023⟩,⟨(R u104 Z2007 104),Z7168,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u57 Z2922 57),(R (R Z4971 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5290,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),Z6570,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2319,Z7448,Z2319,Z2319⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z517 u3 3),Z5570,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1566,Z6782,Z1566,Z1566⟩,⟨Z2441,Z7700,Z2441,Z2441⟩,Z3649⟩,⟨⟨(R u96 Z804 96),Z5998,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z7049,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,(R u117 Z2740 117),Z3889⟩,⟨⟨Z1087,Z6280,Z1087,Z1087⟩,⟨(R u104 Z2071 104),Z7244,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u121 Z2943 121),(R (R Z5009 u15 15) u79 79)⟩⟩,⟨⟨⟨Z281,(R (R Z5326 u26 26) u90 90),Z281,Z281⟩,⟨Z1384,Z6640,Z1384,Z1384⟩,⟨Z2351,Z7483,Z2351,Z2351⟩,Z3355⟩,⟨⟨(R u4 Z561 4),Z5720,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1634 96),Z6825,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u64 Z2473 64),Z7773,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3729⟩,⟨⟨(R Z938 u3 3),Z6068,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u117 Z1907 117),Z7075,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2761 53),(R (R Z4926 u15 15) u79 79)⟩,⟨⟨Z1124,Z6336,Z1124,Z1124⟩,⟨(R u42 Z2151 42),Z7299,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u121 Z3027 121),(R (R Z5049 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R Z5392 u26 26) u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1430,Z6719,Z1430,Z1430⟩,⟨(R u42 (R u14 Z2367 14) 42),Z7537,(R u42 (R u14 Z2367 14) 42),(R u42 (R u14 Z2367 14) 42)⟩,Z3489⟩,⟨⟨(R u14 Z609 14),Z5795,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1698 65),Z6865,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u50 Z2579 50),Z3786⟩,⟨⟨(R u4 Z982 4),Z6134,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1957,Z7125,Z1957,Z1957⟩,(R u120 (R u117 Z2834 117) 120),(R (R (R (R Z4949 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨Z1161,Z6408,Z1161,Z1161⟩,⟨Z2228,Z7353,Z2228,Z2228⟩,Z3098,(R (R Z5085 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22057 ok22057)
