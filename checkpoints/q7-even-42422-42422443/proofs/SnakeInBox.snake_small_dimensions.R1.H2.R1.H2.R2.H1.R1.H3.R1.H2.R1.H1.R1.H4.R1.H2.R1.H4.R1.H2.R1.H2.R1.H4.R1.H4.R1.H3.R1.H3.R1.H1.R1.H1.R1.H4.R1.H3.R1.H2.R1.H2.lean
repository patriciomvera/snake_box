import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s18526 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116559910174766) (lf 286725) (lf 286725)) (node (lf 12550774955) (lf 1153018272367902752) (lf 12550774955) (lf 12550774955)) (lf 8707854109071898083468) (lf 141304224522429)) (node (node (lf 2885787659) (lf 16107159664) (lf 2885787659) (lf 2885787659)) (node (lf 1080961228892078224) (lf 1153035866970128452) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14161633435) (lf 3375413)) (node (node (lf 14161207443) (lf 140749300326448) (lf 14161207443) (lf 14161207443)) (lf 855787295844221098) (lf 13282160193960348811304) (lf 3457393)) (node (node (lf 10551816850933027094542) (lf 1153025967741452302) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 97926090784102505085681668) (lf 141303419314353) (lf 954857687928700972))) (node (node (node (lf 1335435) (lf 138550545711156) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307602444) (lf 8117540257918819696672) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1745107) (lf 3383707)) (node (node (lf 112711552868493) (lf 1080958476085739564) (lf 112711552868493) (lf 112711552868493)) (lf 33538661720085) (lf 2105565) (lf 3440961)) (node (node (lf 1237015) (lf 7231799293808627335180) (lf 1237015) (lf 1237015)) (lf 139100906021037) (lf 614443) (lf 3391869)) (node (node (lf 95119098552483) (lf 6493947550754970746902) (lf 95119098552483) (lf 95119098552483)) (lf 1035937878814244998) (lf 111830139851395718072385586) (lf 1135006070465789957))) (node (node (node (lf 188423) (lf 131953878499386) (lf 188423) (lf 188423)) (node (lf 97318524510351) (lf 1153025970023153712) (lf 97318524510351) (lf 97318524510351)) (lf 102762974708232082422267924) (lf 3178773)) (node (node (lf 1187857) (lf 138546787303478) (lf 1187857) (lf 1187857)) (lf 34638441930775) (lf 843875) (lf 3457359)) (node (node (lf 2214797333) (lf 1153002877996924942) (lf 2214797333) (lf 2214797333)) (lf 8523341871) (lf 16980517101) (lf 11677319173)) (node (node (lf 1035920284480454790) (lf 6936804516513626652694) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 14564270279) (lf 16980549845) (lf 11543085086))) (node (node (node (lf 1253511) (lf 1032270) (lf 1253511) (lf 1253511)) (node (lf 3288719405) (lf 1153029269363392572) (lf 3288719405) (lf 3288719405)) (lf 48934106603593) (lf 3277089)) (node (node (lf 11879456909) (lf 131949851967574) (lf 11879456909) (lf 11879456909)) (lf 8120639529) (lf 135805726957799) (lf 3244381)) (node (node (lf 1270031589404983306) (lf 6789122473134578204686) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 4094107681) (lf 7449731119) (lf 1106006)) (node (node (lf 12416524455) (lf 6493974574551758274586) (lf 12416524455) (lf 12416524455)) (lf 51132727140421) (lf 66527500640313) (lf 11543167020)))) (node (node (node (node (lf 155659) (lf 11677925422) (lf 155659) (lf 155659)) (node (lf 12550758563) (lf 7969840204539308245024) (lf 12550758563) (lf 12550758563)) (lf 12322920480632667160590) (lf 1139544861982818492)) (node (node (lf 10403029131) (lf 810743593928343582) (lf 10403029131) (lf 10403029131)) (node (lf 3959873587) (lf 1153040265150922822) (lf 3959873587) (lf 3959873587)) (lf 191321265045580) (lf 3408183)) (node (node (lf 46732801155093) (lf 140749837197368) (lf 46732801155093) (lf 46732801155093)) (lf 4094124085) (lf 15638257833) (lf 3424627)) (node (node (lf 1297054836638023696) (lf 1153040261392826382) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 117111747289283) (lf 9445818464107209818288) (lf 94566926450732))) (node (node (node (lf 1597603) (lf 639030) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 1153018272636338212) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1728659) (lf 3260681)) (node (node (lf 918828891447050372) (lf 95665967775790) (lf 918828891447050372) (lf 918828891447050372)) (lf 93091568025198314593222676) (lf 1777825) (lf 3457347)) (node (node (lf 47832447049751) (lf 7969714092754625363980) (lf 47832447049751) (lf 47832447049751)) (lf 138551150198964) (lf 1941675) (lf 3539325)) (node (node (lf 12148056227) (lf 7969687076654419230742) (lf 12148056227) (lf 12148056227)) (lf 4899528773) (lf 2023635) (lf 8926462006))) (node (node (node (lf 1237127) (lf 13690847308) (lf 1237127) (lf 1237127)) (node (lf 131404458762415) (lf 1153040263674527792) (lf 131404458762415) (lf 131404458762415)) (lf 121510330671253) (lf 3326229)) (node (node (lf 5435957263) (lf 9298077849736501100602) (lf 5435957263) (lf 5435957263)) (lf 93696104730989123407855638) (lf 16443580581) (lf 3260753)) (node (node (lf 5973155865) (lf 6789077437138304417806) (lf 5973155865) (lf 5973155865)) (lf 69823216672815) (lf 1941709) (lf 12080685108)) (node (node (lf 2751782949) (lf 7305766419586253045782) (lf 2751782949) (lf 2751782949)) (lf 15638012101) (lf 16443416757) (lf 12482723870))) (node (node (node (lf 1253509) (lf 138552693194836) (lf 1253509) (lf 1253509)) (node (lf 3288703017) (lf 1153042463503122492) (lf 3288703017) (lf 3288703017)) (lf 66526426865737) (lf 3260709)) (node (node (lf 14027202705) (lf 936825694951440396) (lf 14027202705) (lf 14027202705)) (lf 12416614552) (lf 128108608413863) (lf 3424615)) (node (node (lf 18144022454295) (lf 7969714093854136991758) (lf 18144022454295) (lf 18144022454295)) (lf 1441185969646010400) (lf 1974385) (lf 16107044871)) (node (node (lf 15637749925) (lf 7969714100451206758426) (lf 15637749925) (lf 15637749925)) (lf 59929625468941) (lf 13872496543862660726840) (lf 116559775957036)))) (node (node (node (node (lf 548883) (lf 102266661453876) (lf 548883) (lf 548883)) (node (lf 33538124898317) (lf 7674701306558673305632) (lf 33538124898317) (lf 33538124898317)) (lf 62127843434513) (lf 1720444884832075838)) (node (node (lf 11476787339) (lf 8053506078) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 1153042464845299792) (lf 12148170899) (lf 12148170899)) (lf 2072797) (lf 3359035)) (node (node (lf 10182981059645284720644) (lf 936852083230507068) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 68723570860085) (lf 1007725) (lf 3408249)) (node (node (lf 11208532131) (lf 1153022669609173012) (lf 11208532131) (lf 11208532131)) (lf 7822338331541218279556) (lf 958563) (lf 95666438078510))) (node (node (node (lf 172037) (lf 983094) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 1153018272770555942) (lf 1433647) (lf 1433647)) (lf 51132995624981) (lf 3244301)) (node (node (lf 43432789794827) (lf 1080962874132250676) (lf 43432789794827) (lf 43432789794827)) (lf 103916265447573) (lf 14832836817) (lf 3260741)) (node (node (lf 83573018345606) (lf 7231952416195958210572) (lf 83573018345606) (lf 83573018345606)) (lf 4228341815) (lf 130857723052202) (lf 3441023)) (node (node (lf 1368103) (lf 7010483406417541988374) (lf 1368103) (lf 1368103)) (lf 5436416069) (lf 2007157) (lf 1080976069681348684))) (node (node (node (lf 335879) (lf 13691191372) (lf 335879) (lf 335879)) (node (lf 131404458745999) (lf 1153024871048380472) (lf 131404458745999) (lf 131404458745999)) (lf 9003002017000365523092) (lf 3277079)) (node (node (lf 3288604689) (lf 954875279242330188) (lf 3288604689) (lf 3288604689)) (lf 3825655861) (lf 134156258181284) (lf 3359063)) (node (node (lf 14563877015) (lf 1153003977508569102) (lf 14563877015) (lf 14563877015)) (lf 1564858) (lf 15906480301) (lf 442375)) (node (node (lf 3288670245) (lf 7674728322658879438870) (lf 3288670245) (lf 3288670245)) (lf 1663051) (lf 8121147447) (lf 704542))) (node (node (node (lf 1646737) (lf 16912449622) (lf 1646737) (lf 1646737)) (node (lf 7583703057) (lf 1153040264614051902) (lf 7583703057) (lf 7583703057)) (lf 12691900403601361141784) (lf 3227943)) (node (node (lf 1812111379) (lf 846759199962005526) (lf 1812111379) (lf 1812111379)) (lf 1531963) (lf 1071984270166769830) (lf 3342697)) (node (node (lf 34636831121431) (lf 1153012773601722382) (lf 34636831121431) (lf 34636831121431)) (lf 97322144410151951708749891) (lf 13577312605488510795824) (lf 16912449541)) (node (node (lf 1400875) (lf 1153024869035114522) (lf 1400875) (lf 1400875)) (lf 112713566560397) (lf 2072701) (lf 11543707692)))) (node (node (node (node (lf 1597573) (lf 12080300084) (lf 1597573) (lf 1597573)) (node (lf 33538124849165) (lf 7969885240535582031904) (lf 33538124849165) (lf 33538124849165)) (lf 16174948553) (lf 3162371)) (node (node (lf 9887652990688889487364) (lf 918828890037256236) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 31339638579221) (lf 14832804045) (lf 3522875)) (node (node (lf 954846693886673028) (lf 140750105632828) (lf 954846693886673028) (lf 954846693886673028)) (lf 8389107757) (lf 909355) (lf 3539321)) (node (node (lf 10773096719422698307588) (lf 1153040261795479572) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 98530627489893313900199942) (lf 974931) (lf 1080962874132037637))) (node (node (node (lf 1220741) (lf 12482887738) (lf 1220741) (lf 1220741)) (node (lf 34637770711055) (lf 1153049059096592422) (lf 34637770711055) (lf 34637770711055)) (lf 48933972254741) (lf 3211535)) (node (node (lf 783705509597364358) (lf 98964503199796) (lf 783705509597364358) (lf 783705509597364358)) (lf 9002857885867424759956) (lf 17248755921) (lf 3260743)) (node (node (lf 1677910037) (lf 1153030365653811212) (lf 1677910037) (lf 1677910037)) (lf 4228309039) (lf 7584194605) (lf 245765)) (node (node (lf 88859811120682653817520134) (lf 8117288050842128351254) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 7047094345) (lf 8389566549) (lf 116557159006292))) (node (node (node (lf 598057) (lf 704590) (lf 598057) (lf 598057)) (node (lf 8781505959783715651726) (lf 1153029269094957112) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12618104419557713788998) (lf 3522847)) (node (node (lf 10805715087) (lf 138546787303502) (lf 10805715087) (lf 10805715087)) (lf 8120639543) (lf 1892455) (lf 3227993)) (node (node (lf 12416458905) (lf 7010456380421731205134) (lf 12416458905) (lf 12416458905)) (lf 4228358193) (lf 7449927759) (lf 13691314252)) (node (node (lf 7046832169) (lf 1153035863883120662) (lf 7046832169) (lf 7046832169)) (lf 1663171) (lf 7986798679) (lf 16912449566))) (node (node (node (lf 7379454317793767374980) (lf 138553901154406) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030833297) (lf 7674737355146901635140) (lf 132503030833297) (lf 132503030833297)) (lf 1810643) (lf 3457325)) (node (node (lf 12013707411) (lf 846767996055027750) (lf 12013707411) (lf 12013707411)) (lf 94905178124558541550600218) (lf 66527500755017) (lf 3285391)) (node (node (lf 34636696870927) (lf 1153022669206519822) (lf 34636696870927) (lf 34636696870927)) (lf 13624729795) (lf 141303419347177) (lf 1089662)) (node (node (lf 3959775267) (lf 1153040262198132762) (lf 3959775267) (lf 3959775267)) (lf 121509793800333) (lf 14020088513050138345532) (lf 11677384750))))) (node (node (node (node (node (lf 90119) (lf 11677646894) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 7010591498306157215776) (lf 11611234443) (lf 11611234443)) (lf 44535523106831) (lf 1153060609204256988)) (node (node (lf 5033271307) (lf 16912449656) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 1153040265016705092) (lf 1466419) (lf 1466419)) (lf 120960373571738) (lf 3391797)) (node (node (lf 12013756563) (lf 140749300523056) (lf 12013756563) (lf 12013756563)) (lf 846779546229620890) (lf 13282196222757367775272) (lf 3482023)) (node (node (lf 1318945) (lf 1153029266276384782) (lf 1318945) (lf 1318945)) (lf 11953832472922519257092) (lf 9445818464107210014928) (lf 1035922481221517356))) (node (node (node (lf 1597579) (lf 12080627764) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 1153040262600785952) (lf 95119232770189) (lf 95119232770189)) (lf 14295916739) (lf 3178761)) (node (node (lf 774698310208405636) (lf 1080958476085805100) (lf 774698310208405636) (lf 774698310208405636)) (lf 93091568025198314593337380) (lf 1810593) (lf 3473729)) (node (node (lf 47830836387863) (lf 7674521151578461880332) (lf 47830836387863) (lf 47830836387863)) (lf 139100905971885) (lf 109412288176133264657432618) (lf 3416479)) (node (node (lf 11342749859) (lf 6789095455934860443670) (lf 11342749859) (lf 11342749859)) (lf 1035937878814244998) (lf 2023669) (lf 102263507337270))) (node (node (node (lf 319495) (lf 12483231802) (lf 319495) (lf 319495)) (node (lf 105015240155303) (lf 1153029268558086192) (lf 105015240155303) (lf 105015240155303)) (lf 119311307530389) (lf 3195157)) (node (node (lf 1140973581) (lf 131949851967542) (lf 1140973581) (lf 1140973581)) (lf 31339772698647) (lf 811075) (lf 3490127)) (node (node (lf 5972893717) (lf 5682272792713718054926) (lf 5972893717) (lf 5972893717)) (lf 8523341855) (lf 16175177933) (lf 11678031918)) (node (node (lf 1035923583082487942) (lf 7010591492808599076886) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 15638012103) (lf 16980549813) (lf 11677319198))) (node (node (node (lf 1384583) (lf 14227783764) (lf 1384583) (lf 1384583)) (node (lf 3288719401) (lf 1153030368875036732) (lf 3288719401) (lf 3288719401)) (lf 66526426882133) (lf 3326241)) (node (node (lf 14026940557) (lf 1135033558257041510) (lf 14026940557) (lf 14026940557)) (lf 8120639513) (lf 131407277777095) (lf 3277149)) (node (node (lf 12550627475) (lf 7010483402019495477262) (lf 12550627475) (lf 12550627475)) (lf 4094042145) (lf 16175194343) (lf 15436144742)) (node (node (lf 15637749927) (lf 6789122479731647971354) (lf 15637749927) (lf 15637749927)) (lf 44535388872717) (lf 13872496543863466164312) (lf 102266124582956)))) (node (node (node (node (lf 286731) (lf 138550143057966) (lf 286731) (lf 286731)) (node (lf 12550758539) (lf 8560136014899087638560) (lf 12550758539) (lf 12550758539)) (lf 1712209) (lf 1720444884832141422)) (node (node (lf 11476770955) (lf 95665967710238) (lf 11476770955) (lf 11476770955)) (node (lf 3691405347) (lf 1153042464174211142) (lf 3691405347) (lf 3691405347)) (lf 1567320846287667276) (lf 3424567)) (node (node (lf 10182836929063844724740) (lf 855787289937690684) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 4094124077) (lf 1080992019110232232) (lf 3539315)) (node (node (lf 10805772432) (lf 1153042460416114702) (lf 10805772432) (lf 10805772432)) (lf 14295802051) (lf 9445818464106941382832) (lf 95666437537838))) (node (node (node (lf 7158066364012550996100) (lf 14227767350) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 7231952429390097743908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1744981) (lf 3293449)) (node (node (lf 918828891648401540) (lf 9298077843139431333934) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716973740197) (lf 2105553) (lf 3178821)) (node (node (lf 84022336846697872777953286) (lf 1153009474932572172) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 138551150198956) (lf 1958091) (lf 3359103)) (node (node (lf 11611218085) (lf 1153006177068728342) (lf 11611218085) (lf 11611218085)) (lf 5436416071) (lf 2023603) (lf 138546787041285))) (node (node (node (lf 1368199) (lf 116561923440716) (lf 1368199) (lf 1368199)) (node (lf 131403519221903) (lf 1153042462697816112) (lf 131403519221903) (lf 131403519221903)) (lf 9003002018649834406084) (lf 3162391)) (node (node (lf 2214731789) (lf 1135009369000951866) (lf 2214731789) (lf 2214731789)) (lf 93696104730989123407757334) (lf 15637979301) (lf 3342673)) (node (node (lf 10268893333) (lf 7010438366023221690382) (lf 10268893333) (lf 10268893333)) (lf 69823216672799) (lf 1941677) (lf 12080701492)) (node (node (lf 3288670247) (lf 7674701301061115166742) (lf 3288670247) (lf 3288670247)) (lf 14564335817) (lf 8523817079) (lf 13690830878))) (node (node (node (lf 1384581) (lf 14228111444) (lf 1384581) (lf 1384581)) (node (lf 3288702993) (lf 1153049060572987452) (lf 3288702993) (lf 3288702993)) (lf 66526426865689) (lf 3309861)) (node (node (lf 7674638256168252850316) (lf 140746884407308) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101716906541208) (lf 135805189808295) (lf 3457383)) (node (node (lf 18144022454287) (lf 1153009475066789902) (lf 18144022454287) (lf 18144022454287)) (lf 1441185969645944864) (lf 62129454063665) (lf 16107233392)) (node (node (lf 12416589993) (lf 1153009475872096282) (lf 12416589993) (lf 12416589993)) (lf 100344827939109294114947140) (lf 1024123) (lf 11543429164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112162266251316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350181) (lf 7969849211738563002400) (lf 33538393350181) (lf 33538393350181)) (lf 12396576851988690042896) (lf 14093884496544902529086)) (node (node (lf 13624270987) (lf 8456159262) (lf 13624270987) (lf 13624270987)) (node (lf 12550824099) (lf 1153042465382170712) (lf 12550824099) (lf 12550824099)) (lf 14832804045) (lf 3391803)) (node (node (lf 117110136283283) (lf 972880880249536572) (lf 117110136283283) (lf 117110136283283)) (lf 68723570860077) (lf 893003) (lf 3424633)) (node (node (lf 11476983971) (lf 1153024868632461332) (lf 11476983971) (lf 11476983971)) (lf 1630279) (lf 958547) (lf 98964972421172))) (node (node (node (lf 303109) (lf 16912449590) (lf 303109) (lf 303109)) (node (lf 34637904994343) (lf 1153022670817132582) (lf 34637904994343) (lf 34637904994343)) (lf 46734814781461) (lf 3260685)) (node (node (lf 43433863667727) (lf 954862085505450036) (lf 43433863667727) (lf 43433863667727)) (lf 101716973625493) (lf 17248788697) (lf 3293509)) (node (node (lf 10201784454) (lf 1153022669072302092) (lf 10201784454) (lf 10201784454)) (lf 4228341807) (lf 1941613) (lf 3473791)) (node (node (lf 56628540203047) (lf 7305631311597431685142) (lf 56628540203047) (lf 56628540203047)) (lf 5973286981) (lf 8389599349) (lf 112159112495180))) (node (node (node (lf 598023) (lf 138552156323916) (lf 598023) (lf 598023)) (node (lf 7010555477762724118670) (lf 7674701319752812838968) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9003002018649834291348) (lf 3162395)) (node (node (lf 5436088337) (lf 1135019264605880396) (lf 5436088337) (lf 5436088337)) (lf 31339772813353) (lf 129757942939812) (lf 3424599)) (node (node (lf 10805780629) (lf 5903651735997144842254) (lf 10805780629) (lf 10805780629)) (lf 12819316910) (lf 8523751535) (lf 1105974)) (node (node (lf 3825541157) (lf 8117450180428713984022) (lf 3825541157) (lf 3825541157)) (lf 5302231115) (lf 8523800679) (lf 15435874334))) (node (node (node (lf 1384601) (lf 1032278) (lf 1384601) (lf 1384601)) (node (lf 91882494582086001678942224) (lf 8560280146579838173246) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14564368585) (lf 3260711)) (node (node (lf 1812127763) (lf 846761398985261082) (lf 1812127763) (lf 1812127763)) (lf 32439015923739) (lf 1908841) (lf 3359083)) (node (node (lf 34636831121423) (lf 7010555459613533536270) (lf 34636831121423) (lf 34636831121423)) (lf 13356277955) (lf 141303419363561) (lf 16912523388)) (node (node (lf 3154485291) (lf 7969849208440028119066) (lf 3154485291) (lf 3154485291)) (lf 114912724033677) (lf 14020088513050675347548) (lf 138550008840236)))) (node (node (node (node (lf 1138823) (lf 126455917625396) (lf 1138823) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 8117459193125526880288) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 16174948497) (lf 3416479)) (node (node (lf 9887797105876965343236) (lf 9298077842039919706156) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 29140480991253) (lf 16980353237) (lf 3350935)) (node (node (lf 7822230218758660702340) (lf 140750105829436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 68723570810925) (lf 811083) (lf 3187075)) (node (node (lf 10773132748219717271556) (lf 1153042460818767892) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 98531217785703672605851654) (lf 974899) (lf 1080962875541815348))) (node (node (node (lf 1351813) (lf 116560715481146) (lf 1351813) (lf 1351813)) (node (lf 91277957943850287122169870) (lf 7231952435987167510576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 51132995510293) (lf 3244303)) (node (node (lf 79174434898054) (lf 1135006070600597556) (lf 79174434898054) (lf 79174434898054)) (lf 9002839869819446395028) (lf 14564335777) (lf 3342663)) (node (node (lf 2214797335) (lf 1153035863212032012) (lf 2214797335) (lf 2214797335)) (lf 4228309023) (lf 8389501005) (lf 245767)) (node (node (lf 127005338427555) (lf 1153009475603660822) (lf 127005338427555) (lf 127005338427555)) (lf 7047159881) (lf 8389566517) (lf 116556286296071))) (node (node (node (lf 79791760605869320014184452) (lf 16107044942) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715618958) (lf 1153035866164822072) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12618104419557713788950) (lf 3178785)) (node (node (lf 11879456911) (lf 138546787582030) (lf 11879456911) (lf 11879456911)) (lf 66524279136297) (lf 108203214782563847118798918) (lf 3277145)) (node (node (lf 14563942553) (lf 7305604285601620901902) (lf 14563942553) (lf 14563942553)) (lf 4228325425) (lf 7449927727) (lf 1105998)) (node (node (lf 7046897705) (lf 1153040261929697302) (lf 7046897705) (lf 7046897705)) (lf 1663115) (lf 7986798647) (lf 1032222))) (node (node (node (lf 1138699) (lf 15436071014) (lf 1138699) (lf 1138699)) (node (lf 797232803100295312) (lf 8560181070686570725444) (lf 797232803100295312) (lf 797232803100295312)) (lf 1810587) (lf 3457327)) (node (node (lf 14161191059) (lf 828759095103651888) (lf 14161191059) (lf 14161191059)) (lf 105016045559963) (lf 66527500754985) (lf 3375473)) (node (node (lf 34636696838159) (lf 1153024868229808142) (lf 34636696838159) (lf 34636696838159)) (lf 14161600707) (lf 132507057856721) (lf 1106046)) (node (node (lf 3959775243) (lf 1153042461221421082) (lf 3959775243) (lf 3959775243)) (lf 8707854109071898132676) (lf 14020088509751603462204) (lf 102266258800686))))) (node (node (node (node (node (lf 155655) (lf 126455514972206) (lf 155655) (lf 155655)) (node (lf 11745452195) (lf 1153022670414479392) (lf 11745452195) (lf 11745452195)) (lf 12322920481182758551622) (lf 1153060609204256956)) (node (node (lf 1812062219) (lf 1032312) (lf 1812062219) (lf 1812062219)) (node (lf 3691421747) (lf 1153042464039993412) (lf 3691421747) (lf 3691421747)) (lf 1810525) (lf 3424565)) (node (node (lf 14161240211) (lf 846777891659677752) (lf 14161240211) (lf 14161240211)) (lf 855786745484361882) (lf 108807751488355205487591464) (lf 3359091)) (node (node (lf 2214846489) (lf 1153030365788028942) (lf 2214846489) (lf 2214846489)) (lf 11953868501719538221060) (lf 9445818464107210014896) (lf 1080958476085460997))) (node (node (node (lf 1335443) (lf 12482723894) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 1153042461624074272) (lf 97318390243469) (lf 97318390243469)) (lf 14295916691) (lf 3211529)) (node (node (lf 918813498284261508) (lf 94566456410156) (lf 918813498284261508) (lf 918813498284261508)) (lf 93091568025198314593337364) (lf 1777873) (lf 3522881)) (node (node (lf 30238650327059) (lf 8117243009348296425484) (lf 30238650327059) (lf 30238650327059)) (lf 103916332548268) (lf 1958125) (lf 3441021)) (node (node (lf 99517413499043) (lf 7010456384819777716246) (lf 99517413499043) (lf 99517413499043)) (lf 126457260597382) (lf 2007251) (lf 116557158711350))) (node (node (node (lf 581639) (lf 138550948364346) (lf 581639) (lf 581639)) (node (lf 97318524477583) (lf 1153030368069730352) (lf 97318524477583) (lf 97318524477583)) (lf 119311307415701) (lf 3277077)) (node (node (lf 2214731791) (lf 138546787582006) (lf 2214731791) (lf 2214731791)) (lf 34638307581975) (lf 811043) (lf 3211601)) (node (node (lf 3825475609) (lf 5903633721598635327502) (lf 3825475609) (lf 3825475609)) (lf 69823216705591) (lf 16175177901) (lf 11677319175)) (node (node (lf 1035923583015338118) (lf 1153022669743390742) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14027399365) (lf 2007253) (lf 12080021534))) (node (node (node (lf 1646727) (lf 131955623329876) (lf 1646727) (lf 1646727)) (node (lf 3288719377) (lf 1153035866433257532) (lf 3288719377) (lf 3288719377)) (lf 48934106603545) (lf 3178789)) (node (node (lf 11879587985) (lf 131949852033136) (lf 11879587985) (lf 11879587985)) (lf 94300641405253634983526424) (lf 131407277777063) (lf 3318163)) (node (node (lf 12550627467) (lf 7305631307199385174030) (lf 12550627467) (lf 12550627467)) (lf 3825606689) (lf 16175194287) (lf 16107044869)) (node (node (lf 11879653541) (lf 7010483408616565243930) (lf 11879653541) (lf 11879653541)) (lf 51132727140365) (lf 13872496543863466164280) (lf 112161729380396)))) (node (node (node (node (lf 548875) (lf 11677974574) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 1153024869437767712) (lf 1417261) (lf 1417261)) (lf 62127843434573) (lf 14093884496544902529086)) (node (node (lf 13624254603) (lf 98959670804510) (lf 13624254603) (lf 13624254603)) (node (lf 12550840499) (lf 8117540284307098763344) (lf 12550840499) (lf 12550840499)) (lf 1810645) (lf 3522871)) (node (node (lf 10182981044251920580612) (lf 882808887701962812) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 8389107771) (lf 909421) (lf 3252619)) (node (node (lf 2617548835) (lf 1153049057485979662) (lf 2617548835) (lf 2617548835)) (lf 14295834821) (lf 9445818463007429755056) (lf 918829990421299246))) (node (node (node (lf 1089541) (lf 704566) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 1153022670682914852) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 51133264076883) (lf 3326217)) (node (node (lf 1171471) (lf 1135006070465806388) (lf 1171471) (lf 1171471)) (lf 101716973740181) (lf 1712289) (lf 3195205)) (node (node (lf 84023517438318590189256710) (lf 1153011673955860492) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 138551150149804) (lf 1958059) (lf 3383707)) (node (node (lf 12148121765) (lf 6493974572352735019030) (lf 12148121765) (lf 12148121765)) (lf 5973286983) (lf 1728691) (lf 102263507845178))) (node (node (node (lf 1630343) (lf 13690912844) (lf 1630343) (lf 1630343)) (node (lf 105015105904783) (lf 1153049059767681072) (lf 105015105904783) (lf 105015105904783)) (lf 8117540287063797563540) (lf 3211543)) (node (node (lf 3288473613) (lf 1080966173606936634) (lf 3288473613) (lf 3288473613)) (lf 93696104730988573316399126) (lf 16443285669) (lf 3391829)) (node (node (lf 10805780631) (lf 7305586271203111387150) (lf 10805780631) (lf 10805780631)) (lf 69823216607263) (lf 16980484301) (lf 442373)) (node (node (lf 3825541159) (lf 7969849206241004863510) (lf 3825541159) (lf 3825541159)) (lf 15638077641) (lf 8121147495) (lf 639006))) (node (node (node (lf 1253521) (lf 16107044950) (lf 1253521) (lf 1253521)) (node (lf 7583703085) (lf 1153030369009254462) (lf 7583703085) (lf 7583703085)) (lf 12691760790363645214744) (lf 3162407)) (node (node (lf 1204243) (lf 846754801915494414) (lf 1204243) (lf 1204243)) (lf 12416516248) (lf 1108016365787996358) (lf 3260777)) (node (node (lf 34636831121435) (lf 1153011674090078222) (lf 34636831121435) (lf 34636831121435)) (lf 1597507) (lf 13577312605488510992464) (lf 983047)) (node (node (lf 15637815465) (lf 1153018271965249562) (lf 15637815465) (lf 15637815465)) (lf 100344827885064449117683724) (lf 1040507) (lf 126455380754476)))) (node (node (node (node (lf 1138821) (lf 12080234548) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 1153025968949411872) (lf 26941055082509) (lf 26941055082509)) (lf 12396716465226405969936) (lf 17249050865)) (node (node (lf 13624369291) (lf 131949851967518) (lf 13624369291) (lf 13624369291)) (node (lf 12550824083) (lf 1153049062452035672) (lf 12550824083) (lf 12550824083)) (lf 16980353237) (lf 3440955)) (node (node (lf 117110136316053) (lf 990895278759051324) (lf 117110136316053) (lf 117110136316053)) (lf 4094074925) (lf 892971) (lf 3449251)) (node (node (lf 801734203301724323) (lf 1153029266679037972) (lf 801734203301724323) (lf 801734203301724323)) (lf 47834058006599) (lf 958515) (lf 837768495663366196))) (node (node (node (lf 565253) (lf 1032246) (lf 565253) (lf 565253)) (node (lf 26941189316623) (lf 1153024869840420902) (lf 26941189316623) (lf 26941189316623)) (lf 51133264076869) (lf 3326221)) (node (node (lf 81604190059559036492267526) (lf 1080962875072053300) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 6936804533563976614036) (lf 14832836769) (lf 3342661)) (node (node (lf 10134634630) (lf 1153024868095590412) (lf 10134634630) (lf 10134634630)) (lf 4228341791) (lf 8389533805) (lf 3506559)) (node (node (lf 88858040197222780681601030) (lf 7674566193072293806102) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7047028805) (lf 8121131093) (lf 1035944471454072916))) (node (node (node (lf 335889) (lf 13691240524) (lf 335889) (lf 335889)) (node (lf 8781505959783715651750) (lf 8117423177522647384120) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48934106587159) (lf 3244315)) (node (node (lf 5436219409) (lf 1135019264740130892) (lf 5436219409) (lf 5436219409)) (lf 66524279136309) (lf 134155989450916) (lf 3178841)) (node (node (lf 12416393365) (lf 6493947546356924235790) (lf 12416393365) (lf 12416393365)) (lf 1564846) (lf 7584211023) (lf 12483354682)) (node (node (lf 7046766629) (lf 1153029266813255702) (lf 7046766629) (lf 7046766629)) (lf 13758980291) (lf 8523800663) (lf 16107044894))) (node (node (node (lf 1646745) (lf 131956831289446) (lf 1646745) (lf 1646745)) (node (lf 132503030849709) (lf 1153042463637340222) (lf 132503030849709) (lf 132503030849709)) (lf 14564368537) (lf 3309863)) (node (node (lf 10134659219) (lf 846764697520144416) (lf 10134659219) (lf 10134659219)) (lf 94905178124558541550665770) (lf 66528037642343) (lf 3457387)) (node (node (lf 17044242358287) (lf 1153018271159943182) (lf 17044242358287) (lf 17044242358287)) (lf 13624713411) (lf 132507192074417) (lf 16912539772)) (node (node (lf 3959791659) (lf 1153025968546758682) (lf 3959791659) (lf 3959791659)) (lf 121510062301325) (lf 14020088513050675347516) (lf 11543756844)))) (node (node (node (node (lf 1204359) (lf 131953475846196) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 7969930276531855818784) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1728595) (lf 3514795)) (node (node (lf 9887797121270329483268) (lf 918828890439909420) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538930286613) (lf 1810649) (lf 3375425)) (node (node (lf 954862087049461892) (lf 140751984681048) (lf 954862087049461892) (lf 954862087049461892)) (lf 103916399665325) (lf 811051) (lf 3219847)) (node (node (lf 10773132750418740527108) (lf 1153049057888632852) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 98531217821732469624815622) (lf 811059) (lf 98964972961844))) (node (node (node (lf 1613957) (lf 12482953274) (lf 1613957) (lf 1613957)) (node (lf 97318524510375) (lf 1153022671488221232) (lf 97318524510375) (lf 97318524510375)) (lf 102762974726248130400632900) (lf 3260687)) (node (node (lf 95667176464518) (lf 1135019264605519926) (lf 95667176464518) (lf 95667176464518)) (lf 9002857884217955877012) (lf 17248755873) (lf 3457357)) (node (node (lf 3825410071) (lf 1153040261258608652) (lf 3825410071) (lf 3825410071)) (lf 8523341879) (lf 8389500973) (lf 1105950)) (node (node (lf 783718705347707014) (lf 7010555464011580047382) (lf 783718705347707014) (lf 783718705347707014)) (lf 13490512069) (lf 7852433461) (lf 138546787581957))) (node (node (node (lf 1106053) (lf 983118) (lf 1106053) (lf 1106053)) (node (lf 8781505959233624260750) (lf 7969849227131725791292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12618104419007622332438) (lf 3211553)) (node (node (lf 14026940559) (lf 1135023662652391508) (lf 14026940559) (lf 14026940559)) (lf 8120639541) (lf 108203214782563847118798886) (lf 3293529)) (node (node (lf 14564139161) (lf 1153006176531857422) (lf 14564139161) (lf 14564139161)) (lf 4228325409) (lf 8523735119) (lf 14228168788)) (node (node (lf 11342766245) (lf 1153042460952985622) (lf 11342766245) (lf 11342766245)) (lf 1679437) (lf 7986667575) (lf 95669054717996))) (node (node (node (lf 1006739467) (lf 16107110512) (lf 1006739467) (lf 1006739467)) (node (lf 1080961229026328744) (lf 1153030369411907652) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1728667) (lf 3260721)) (node (node (lf 10403111059) (lf 828759096714264624) (lf 10403111059) (lf 10403111059)) (lf 103916399648923) (lf 66528037642313) (lf 3408241)) (node (node (lf 10551816850933027127318) (lf 7674701296663068655630) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 945866985711370435) (lf 132507057856689) (lf 94566925910060)) (node (node (lf 11745468587) (lf 1153049058291286042) (lf 11745468587) (lf 11745468587)) (lf 8117504253868195217548) (lf 141304224719037) (lf 112161863598126))))) (node (node (node (node (node (lf 548871) (lf 131953073193006) (lf 548871) (lf 548871)) (node (lf 12550791339) (lf 7010609512704666730528) (lf 12550791339) (lf 12550791339)) (lf 12322920481182758551566) (lf 1153060609204125884)) (node (node (lf 9597722763) (lf 16912466044) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 8560226107782356140102) (lf 3959857203) (lf 3959857203)) (lf 68725718556749) (lf 3522869)) (node (node (lf 1220629) (lf 990893079735795768) (lf 1220629) (lf 1220629)) (lf 1548349) (lf 16175145191) (lf 3391859)) (node (node (lf 2214846481) (lf 1153035863346249742) (lf 2214846481) (lf 2214846481)) (lf 11953868503918762827780) (lf 8892402629997261095088) (lf 1080958477495304236))) (node (node (node (lf 1597587) (lf 13690830902) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 1153049058693939232) (lf 103915460010125) (lf 103915460010125)) (lf 1728707) (lf 3227913)) (node (node (lf 7527046280383705464964) (lf 1080958477025542188) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 93091568007182266614972436) (lf 2105561) (lf 3547567)) (node (node (lf 47830836371475) (lf 1153003977374351372) (lf 47830836371475) (lf 47830836371475)) (lf 1135011022429913260) (lf 1941707) (lf 3473789)) (node (node (lf 11611185315) (lf 7305604289999667413014) (lf 11611185315) (lf 11611185315)) (lf 1646665) (lf 2007219) (lf 131950321729590))) (node (node (node (lf 1171591) (lf 12483280954) (lf 1171591) (lf 1171591)) (node (lf 105015240155279) (lf 1153035865627951152) (lf 105015240155279) (lf 105015240155279)) (lf 134704738771093) (lf 3293461)) (node (node (lf 3288473615) (lf 8456699958) (lf 3288473615) (lf 3288473615)) (lf 93696104730989123407855654) (lf 15906709701) (lf 3244369)) (node (node (lf 5972959257) (lf 6493929531958414721038) (lf 5972959257) (lf 5972959257)) (lf 69823216705583) (lf 2072813) (lf 12080021509)) (node (node (lf 1384489) (lf 1153024868766679062) (lf 1384489) (lf 1384489)) (lf 14564270277) (lf 2007221) (lf 442398))) (node (node (node (lf 1187973) (lf 14228062292) (lf 1187973) (lf 1187973)) (node (lf 7583703087) (lf 1153040264479834172) (lf 7583703087) (lf 7583703087)) (lf 66526426882121) (lf 3195173)) (node (node (lf 14027071633) (lf 846753702403866636) (lf 14027071633) (lf 14027071633)) (lf 12416614568) (lf 135805324288167) (lf 3514795)) (node (node (lf 102264984453258) (lf 7674566188674247294990) (lf 102264984453258) (lf 102264984453258)) (lf 1441185969646010416) (lf 16040911023) (lf 16107217008)) (node (node (lf 12416524453) (lf 7305631313796454940698) (lf 12416524453) (lf 12416524453)) (lf 51132458639373) (lf 13872496543863466033208) (lf 11543363628)))) (node (node (node (node (lf 286739) (lf 12080037940) (lf 286739) (lf 286739)) (node (lf 33538393350187) (lf 7305766425083811184672) (lf 33538393350187) (lf 33538393350187)) (lf 44535523155985) (lf 1720444884832141374)) (node (node (lf 10403045515) (lf 98964099989534) (lf 10403045515) (lf 10403045515)) (node (lf 12148170915) (lf 1153040265822011472) (lf 12148170915) (lf 12148170915)) (lf 1810637) (lf 3277113)) (node (node (lf 83418980840614172431630340) (lf 891816086956720188) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 33539064504365) (lf 893027) (lf 3375481)) (node (node (lf 3422871587) (lf 1153018271562596372) (lf 3422871587) (lf 3422871587)) (lf 14295867589) (lf 974965) (lf 954858787440328750))) (node (node (node (lf 106501) (lf 16107044918) (lf 106501) (lf 106501)) (node (lf 8707709974640019669132) (lf 1153024869706203172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 48933972369429) (lf 3195149)) (node (node (lf 43432789811215) (lf 98964502659124) (lf 43432789811215) (lf 43432789811215)) (lf 99517816152213) (lf 2105505) (lf 3227973)) (node (node (lf 84023517546404981246148614) (lf 1153018271025725452) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1564735) (lf 1663147) (lf 3408255)) (node (node (lf 6641602578041397330052) (lf 6789122477532624715798) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7047028807) (lf 135256306499762) (lf 954875280114745420))) (node (node (node (lf 204807) (lf 131955086458956) (lf 204807) (lf 204807)) (node (lf 105015105872015) (lf 7010609525898806263864) (lf 105015105872015) (lf 105015105872015)) (lf 9003002018649834406036) (lf 3227927)) (node (node (lf 5435957261) (lf 1135009369135480890) (lf 5435957261) (lf 5435957261)) (lf 1515577) (lf 134156258181316) (lf 3424597)) (node (node (lf 12416393367) (lf 7674521152677973508110) (lf 12416393367) (lf 12416393367)) (lf 12819316910) (lf 16980484269) (lf 1089590)) (node (node (lf 7046766631) (lf 1153025968278323222) (lf 7046766631) (lf 7046766631)) (lf 15638143177) (lf 8121147479) (lf 14227767326))) (node (node (node (lf 1384593) (lf 983126) (lf 1384593) (lf 1384593)) (node (lf 7583703081) (lf 1153035866567475262) (lf 7583703081) (lf 7583703081)) (lf 12691900403601495359512) (lf 3211559)) (node (node (lf 1543675923) (lf 846758100450377748) (lf 1543675923) (lf 1543675923)) (lf 101716906541208) (lf 1108016365787996326) (lf 3309929)) (node (node (lf 18144022421519) (lf 7010510423617259749390) (lf 18144022421519) (lf 18144022421519)) (lf 4765294659) (lf 13577312605488510992432) (lf 1106040)) (node (node (lf 15637881001) (lf 1153022670011826202) (lf 15637881001) (lf 15637881001)) (lf 114912724082829) (lf 1007675) (lf 131952938975276)))) (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (node (lf 33538393350157) (lf 7969876233336327274528) (lf 33538393350157) (lf 33538393350157)) (lf 16174948557) (lf 17249042672)) (node (node (lf 1155085) (lf 6862999537914772619308) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1153049062720471132) (lf 1482805) (lf 1482805)) (lf 16980353229) (lf 3473723)) (node (node (lf 810731505810817156) (lf 1044938474623098940) (lf 810731505810817156) (lf 810731505810817156)) (lf 8389107765) (lf 909411) (lf 3473785)) (node (node (lf 1351717) (lf 1153035863748902932) (lf 1351717) (lf 1351717)) (lf 56630687948871) (lf 974947) (lf 954862085975212084))) (node (node (node (lf 1155205) (lf 112162668904506) (lf 1155205) (lf 1155205)) (node (lf 34637904994319) (lf 1153025969352065062) (lf 34637904994319) (lf 34637904994319)) (lf 51133264076821) (lf 3162383)) (node (node (lf 81605370651179753903570950) (lf 1135006070466347060) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 9002857885867424759972) (lf 14832771233) (lf 3162439)) (node (node (lf 1253401) (lf 1153029266142167052) (lf 1253401) (lf 1253401)) (lf 8523341883) (lf 7584194637) (lf 3539327)) (node (node (lf 88859811084653856798556166) (lf 7969714098252183502870) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5973352521) (lf 8121131061) (lf 1080980467727859796))) (node (node (node (lf 598033) (lf 14227767374) (lf 598033) (lf 598033)) (node (lf 8781442908838841073806) (lf 1153025970560024632) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 48934106488855) (lf 3490079)) (node (node (lf 9731956877) (lf 131948912230478) (lf 9731956877) (lf 9731956877)) (lf 3825655833) (lf 134156257886372) (lf 3211609)) (node (node (lf 14563877013) (lf 6789095451536813932558) (lf 14563877013) (lf 14563877013)) (lf 4228358201) (lf 8523735143) (lf 13691297868)) (node (node (lf 3825606697) (lf 8117504223624242528278) (lf 3825606697) (lf 3825606697)) (lf 1679563) (lf 8523800631) (lf 983070))) (node (node (node (lf 1646761) (lf 15436021862) (lf 1646761) (lf 1646761)) (node (lf 132503030833321) (lf 1153049060707205182) (lf 132503030833321) (lf 132503030833321)) (lf 119311240331416) (lf 3375405)) (node (node (lf 10403094675) (lf 846766896543399972) (lf 10403094675) (lf 10403094675)) (lf 94905178124558541550665754) (lf 62129454243913) (lf 3506539)) (node (node (lf 34636696870935) (lf 7010591488410552565774) (lf 34636696870935) (lf 34636696870935)) (lf 14161584323) (lf 132507191877809) (lf 1032197)) (node (node (lf 3959808043) (lf 1153035864151556122) (lf 3959808043) (lf 3959808043)) (lf 130306155323533) (lf 14020088513050675216444) (lf 98967723868206)))) (node (node (node (node (lf 1204363) (lf 12080578612) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 1153035864554209312) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 5839167571) (lf 3547567)) (node (node (lf 112711552835723) (lf 94563771990060) (lf 112711552835723) (lf 112711552835723)) (lf 31339638464533) (lf 1810641) (lf 3408193)) (node (node (lf 954862087250813060) (lf 1152999579327774732) (lf 954862087250813060) (lf 954862087250813060)) (lf 139100906021045) (lf 1007659) (lf 3375485)) (node (node (lf 10773132750418941878276) (lf 5903651740395191353366) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 109964519030918) (lf 679987) (lf 98964099989511))) (node (node (node (lf 122887) (lf 126456320278586) (lf 122887) (lf 122887)) (node (lf 105015240155307) (lf 1153024870511509552) (lf 105015240155307) (lf 105015240155307)) (lf 102762974726248130400632852) (lf 3293455)) (node (node (lf 95667109314694) (lf 138546787237942) (lf 95667109314694) (lf 95667109314694)) (lf 9002857885867424645268) (lf 1153042465383121056) (lf 3440975)) (node (node (lf 5972893719) (lf 1153042460281896972) (lf 5972893719) (lf 5972893719)) (lf 4228243487) (lf 1974509) (lf 11543830572)) (node (node (lf 8486285992611741450374) (lf 1153018271696814102) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14027399367) (lf 2072821) (lf 138546787581959))) (node (node (node (lf 1187975) (lf 16912449614) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 1153025970828460092) (lf 1450033) (lf 1450033)) (lf 1777753) (lf 3244321)) (node (node (lf 10805715085) (lf 116556689244244) (lf 10805715085) (lf 10805715085)) (lf 66524279119913) (lf 108203214782563297027211302) (lf 3342681)) (node (node (lf 1269787) (lf 6493974567954688507918) (lf 1269787) (lf 1269787)) (lf 4094107697) (lf 8523735087) (lf 14228185172)) (node (node (lf 11879653543) (lf 1153049058022850582) (lf 11879653543) (lf 11879653543)) (lf 44535388921869) (lf 2023654) (lf 98967589650476))) (node (node (node (lf 1812045835) (lf 138554572243056) (lf 1812045835) (lf 1812045835)) (node (lf 1080961229026328720) (lf 8560226106682844512324) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1663131) (lf 3309873)) (node (node (lf 12013723795) (lf 846773493613166640) (lf 12013723795) (lf 12013723795)) (lf 105015911211163) (lf 66528037642281) (lf 3441009)) (node (node (lf 10551816850933027127310) (lf 7969849201842958352398) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 1613893) (lf 132507057660081) (lf 918828890909671468)) (node (node (lf 11611234467) (lf 7010555469509138186272) (lf 11611234467) (lf 11611234467)) (lf 8707854109071898132620) (lf 141304224653501) (lf 11677581358))))))
set_option maxRecDepth 524288 in
private def p18526 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc638183708ddf1c0c38046cf8e2a1c4a342c7150d091ad638a86ce8d371a6c35a46e58d361bc236fc69b0dbd1b2e34d86ca8d771a6c35d46ad8dca1bba33fc6e50cfd19d637286748cd71b9433546a98e3a1ab2009c71b002519b638d866c8b431c2c2d0462d8e0a1682291c6f70a450dc6354837080b718b402d462b8c56016a312c62500b5188e311805a8d331a64353873716252cc62f68b3085eb17bc17a42f78bde0bda2f9c5eb0be517e62f585f8954f17ac5534abf809a2afa51bc047146d2bd60248af4968f011c5a34b878a862e425acc1fd16b12bee0ee8afa965701245954b198aba2c621bcc04d06f12b8601c8ae095db078c5764ae580722b920dec04b037906fe02581be8383012c0e041c5809607121d0c04d07410e7e026839e874b01341d241c38096070a054c0370151029601b80a4823b00e408e41198072046208bc039022d02fe02380be826b012409a4133809204ca05ec047017902e602380b88177011c05d40a7806e029a055c0370155046e01c811a82630124098411f8072047a0d7c03b035d0e4601e8390956717ac559492d808e2e5a30cc545170d084e10b82131259004e30c8012973302e404880930a611b0e02d810b0c86189230eca0d14a20d9451f46138bda157420386130c3a1b0a5cbc0dd146f024c05d4a0f930208d451b45db941e258c2018a1089bb13042ad85db09b92e56279858489bb06cc26e460d8bd618322fac5eb0be919e63818678972728bc4c9829f14a12e4601b803d082e10025c7c68b0e492bfe19e83410f152a8e55183688bef17ac2fb4aab83ee2aaa306c5f515fe1832360c7030d812e36394861f06cd2c962f58b250be92e2e14382a2971307d41858b48970f00dc01d827503fa08aa5c2c28505a20b1a5c1c52d0b112dd602d8b75013913be2b184ee97032af434e4b7f8aae136a313c70d0c4e016a331c6cb03121a6c3314b7d848606fa36ac6d50c971c6c32547078e461c1c2d04b6b83122dac3274b7b8dae190e38e864296f30a1c1524b77876611c25bacb670c492dce077812c95eb0544098462f95ea18ba5b8c2c90e621a2e38a868a8e131c5438485a08d071c8c34146d98e1a1b625b7c65b0c6f1c6c31b4b6d8db22dae386865e96d31b145b3c71d0c5d2d9602d81990cce18925b1c471057f016c15f86da96bf016c20a8b5f0c4d2d8636c8b5f8e1a1b1a5aecaa306cd2d6e0ae807896b309d45abc56504b1114e09e814908b5113622685a508a50dee1bd837308952d5629e83190bf12d4e2f7834516591b4e38a86d296a31b9c3614b0781d201e2395c6a70d311bae38186ea8d2317bc1a28b068c1b1cac348859b8bda18342cd82f4969f1c7c5a6c72d0e56182a5a5cabd0e3d2d262f78331160d2c4629c8b10961313045844b3986862ce25a3c0db01752d161cb84da96872a640f582ee9683157c3084b3f879201e259ec3d70842124c2414b1f84160c0c54e8293163d194e38d865295370afc02d420b8a5e08241058a9a9677154c30546f58dea148a59cc5eb0baa183a390c4270055186e30d8720966f10342b84b35840e14c2593cb270da518462f686109667082c0b28302966315743084b2f8e421c8c34f4b2d8bae183a595c0fd026910962a984238bae182a13fc423084a00aa13ec27f00de09f2594c55f0bda175c1a4860c964f1c543984b2596162c8e2f685d30aae183226fc4c109bd17ee29d85b90bf51bce0f181dd09a1188631086f30a452c8623a8078963f0a541ed8b1e812b02540b18b1f87b200aa58ec26d0add2c6e37487309633175430546bd8e061af237ec7210e461bf258bcaa10df52ba62a88ae8962b154c589c5ed0c192c461368570961f16fc2a384d0961b152c5744b0b95fe1caa374c7150dd12c261cb84de960f0a2417a4b05883e1162580c5251601182e2f6860a9607126c2e08602960316fc2684aff8e5a1c7a33dc7030cf52bf633d87030e652bee02581bd0ace2b2a314c05b0d1e0afe37c8628856b0ad42d382be95f3012c0ef824303792bde3218af58e3a197207cc0fb01f216ba579c28d06012bc625784ad0b112bbe01c815500f12bb627483c307452bae0ef81dd04510de61bc839e95d308042984ae782ba0f3c57343a380960e8a573c04b03c201e2572c0f7022d2b8e23f853095c303dc0aa811695bf07f42a88add87ae14c21d1c1c100520e8a56dc15903152b6602683c300f12b5e513856b143d2b5611380a295a703dc159811695a315441144acf85f6059a566c0df0315028e01b80a28ccf1c743334acb83ba012c0c881c08d6f1c6c35b4ac98a8e16fc3024ac78bda175c1a58612958b0f3403c4ac38e3e1884348870505ea14742d04ac18a1e14542d082f50e121c5434a4abf87b20e8255ec72d0d212aee1688368957314a430446a587ae120a30fc61f0d4905f6094817c956f06b455ac38f09ad2ace2dd853d063617d2556c42109052aa62f68ab28d2717b455686210e3e2aa4349861b0e5e2ace30786110b1e14342fa4aa985ee16545544ab18e5e2abe3918692955b17b4348872b05ee166c3074aab850e0bd2554c2f90a2a17d2174c3c90a150b9e174807305cd2a9e2d9853b0be92a962db82dd0bcd2a8e34e8aa18e5a1caa54fc5c10c11187630e8734953b120c2d683029537120c213842900552a6603680730501) (ReplayFast.packedGroup 6 0x12442a38609060e14843fd831f06421fdc3ee82dd191232542798b1d192f179436786fe9913154c2e58c890e62182a644cc810d0a30c43fc4521860e154c2e58c81066e2c4c39987310e5e19e43428aaf192e13cc268819717161fdc1918c890fba14842898c9984da08725c5c2dd1715325e39886cf0e661bbc6408b1d0bca1f7416e8c96963b14e458e4c8999320c8c6444c99860e0cdc64682f50a720a1c3ee8c9786461fda179c51d05e61c1a64ac19709a1324e28385630b0532462838804991f306c5894bd798620a145eb4b558c2a2d52646c553066e1a5a642c39716321ccc3608404990332044064c8385b20cc45c48b8197020d9a640c5b1190a202c40485b51002151c64188090b6e1fdc642880b063e0c8c3fd8c810fb9322e0fa82f4991307d43ee4c8789e6097c2b74c858b662022641c4950c1132060fa83370b66202c2a385b5100216542d884950c120c1c17a872b0e6e302263fc55318fb172c3054ab78aa22ada0bec34b02f931ee0d6854b045130be617873098f31bbc2b74c778bae1fe263ac5bb062217d2639cb170c152f862a58be098e3040407f85ae880303bc08743fd8802149c1fe466381a6198c2094c6f82a60462636c54b09a131ae001809a98d3053c0f082ea98cf1894321810c98cb14a429783fe82370acc08d467f8b8e135a332c62b0cfe09ca27bc043031a13dc3324c638702318634d8634801f04ac00781b498bf0f0c1d24c5d8b4616a42274c5b8a4a14ac1ff4c598aa22fd262bc69b0c912d9634e836889ef00cc27b8b6498ab03f457a4c5395762cbc628c5350b760c5c2fa43f78a9e170c30443ef87de0fdc2984c4f83a600cc020813d153531361eb83fe8207040c2d74c4b81de0432157c2af022d31260ee81bc988f111408c4c4581ee0462621c4e90a153106605810c987f03c40864665836e19940cc4c3d81120292332c66d0cc9191e335864698770b0c0c681b88447152c298822309a130e61b983908cab03cc0b0812d0c9e195261bc08701ae02ea2cdcaa1157a166a34bc5ef0b3a1bc434b87330b3516762cb859d186b2c4c619cab105e930c614282d105452cfe01e8b3e985f1b3c2f24c2d8a1a2c4a615c0f3025530a604280b6984f093c1aa4c258abe07dc3064c2382aa0af2610c437021930760378c1c983f053c17648df8a7a16e42fa48b3916622e42de88de916716d42db88b2983b01b41764127877a049a60dc6cf0e6117e629e85f89833055c08f4c1781be02aa60ac14d0265304e06c80bc8c9b190c3264c118abe2c4a4b1c17512c5301e19d8c06981f075454d4c0d8b6617da5f3c41f17cd302e319864485ef0a1c18482f69813172c3074c078252177460146058a9e0c843024c058a7617e2601c2d118030a141644bff867e07cc11d4bfd8b962fb25fdc34b0dd92d061a68b4097f316e42fb4bf78b86181212cc1fd04b12fd60fe853097e702cc1cb840897e306b415e4abb862e2aea5f7c2d90bcd2e5e2e38b9697db17cc585860e8d9b1b343974beb816610225f4c53d0be523962eb85d111c92f9e0948be588c6116a21ec46308792f8e094839708b9052e0a5813097c306b42684ab78b8a2ada5efc5bb0bed08ee0598561047527360b4816d13992f76297822c97b70a2417b4bd982a204ca5ebc6870b412f5617f853097a717142274bd184c20d9a5e7c15905d92f3614682b8974f107c5d34bcb835a152c26b4bc9863e18225e3c30b03ea0be25e2c2fb06a12f0e14685ae85331ad43678709087e0a642f34bc18e5e186c2f94091812202fa5dfc20115e52ee62e58bb8977b0d0c598437786ee0e425ddc53d063217d25dcc3430c1d2c9e593845a89db13cc1c984ec96ff0f5c2a4838f16fe12941fd45e388be178a5dbc62b0d5a14025dac42108952ece58585f497630dcc1cf4baf82d2116a5d6c169139d2eae0f181bc97530e0434d805a974f118c22c4ba58a8e16fc3014ba3811e02e25d0c61b0e212e7e07e814f02612e7624d844e9737096412d820503812e6604780be972f06b415b4a71939e115c5384b91893212fa5bfc42109260e3c2254b7d8b8a133a5bac5bf16e7151c5aac4910c052d160478b46965b023c05d4ad38a7617ca560c5490b8a0e3c2674aab8a8e2c0a396c0dd01791c8e4b5817112a11c7607e81308e3707b4285471581b602f2093c3730741048e09181270026188a389c4630bc51c360178b748e17011c5cc45118a222b02382c5d916891c0e2f78aaa8e0301045b946f989822dfa37bc04b16f91bd62f58b548ddb17b459646e782aa2b4a17cc5ef05f1042e018810a89b7130426d419d806606720ccc0330331066e019819a870700d41c14381806a0e021c2c035070902660178098813700bc04d409d805e0272097c041025d04b6020812c82570104095410f8062043a05ac03f016902de01f80b6836f010c0db41b9808606e20dac043036904460188110870f00d41c3419f8066067a086c03102190e6e022839a873b01141ce4399808a0e62307c5ed0c1d1b3639186cc8c5b1cb431646d18e5a1b42358c6f90d6119ce37c86728cd31be433446338df218ca364c6f90dd919f637c867c8c7b1be431e46b98df21b22357c6f90d711a9e38686ae8ce31c34338464f8e1a193a346c6a70d191a1e35386868cb31a9c32c46578dce195a378c7030de9)) (q (ReplayFast.packedGroup 6 0x32425f3c13b1991147e2ae8c8485e7147c179447988f2326a2cec5170b392dfe2ee8be6893312645bf4cf98512340a2c5c5530b1513960f184e4981f04fc6074cdf87b2337a675c141021932a60708cf899270f0c6754ab9863e2ae2623c157188d1eee0f787ba8383078c0e0411b82aa046a63bc55919511fee29f8c928e0304e438046f98ba61be237bc1df0ded1b9e01c86e6816302c43fd425b8c2a096a043c08718ed013e0a98c44807f00fc02747ff81ae1ffa5e5c5c717952afe1df8abe95f7064457d4699868a1a643484d0383ea0d1417a47038612099c3814bc19782162a147c291051d340616c85e4971716dc5c54b8198b20fc41154b7b82862dea381c33317021c0a67fcabd05e92fde1918bf699fb143428a8c3496b707ac5ad4cfb8ace13c267cc1e5044a0a0267bc1e5035d0e961df83a498c3033c1f1838718c2027267ac041027e189a679c0dd165930860788143184133c62a28586800f00d43538627000e0e02677c0e119b933b621d8af68dc718cc37142298a4a14b4114498583da2612675c4e30741333e0718cce851f0a3c0154c4983223122674c3b1086a0f8426ac4d50701320e1858c8299cf090406d870a87d70f4c1f546fd84da2eec37e857099cb054c0c54ce3889a112c2e48ae484b71504581425384b614b412944cd8a8e133255ccaf30b862ae232cc72f155e2f6a0bec17d0cb21cdc5634ce181b22cb2080c1010e3a120a07dc1530232311407d848299bf008c013842702ce120a66ec0890145336e2d9818e989704e4625410596ce2daa081c105020533661f28cd780fa335a55ac5491569335e061809a99ab01cc037818a87df0fbc052465582d21952317c0cb00fe18bc04d4cd3878201e2668c3bf073d333e1f980a4999b2a6c33081889997037405d4cc982d206220b0c17502c1139627281bf0aca142a26ac4d508d9070627481c0998f05741764cc582ba330e1e784769983037c0524cbf86e60ef41c84cbd819e0f8c04d4b6b80fe026a096c13b02d22dac0964cbb83de01e265cc3c1073d32de0778af6996b021c06b80a4996707a456c4cb196ce1aa4657c3e70702003404d4cad81f20462655c3e701351d060a08c3e85630ac4570408b8116023429841dd83ba1d02648c175046a02d2640c1751851319e0188c66988f03dc6234c7781ae028a638c03701be01e2381c30906661c0a634c5b30be9310e19b81f50b35308e2eb833d05a22d7458943f786460fda120c241049614c2607c4570259088603980751885086e10d851504412db60c48b6d08d92f86019813f00820eec6074bb1827603cc0b48b6b02552dee0868b7b08d904060808130969f07240c6819a969b07bc0f384d095ef062457b810c958b0ef45d8498581d22b124c1c03507662a6a4b6c08501692506114822f01c20292405c13901de04aa403c03b006e08ba402c2e718460bb2401cc1b164520060f582ec8fff021c05c47fd80de01b4177411f82a6047a36ac12d0daa11b23eec0f7023918be31781888f87007c05247bb82ba0bba08bc01f022d1e7e0f4822a8c571ab431547498e921d2c03c46db80b61a6c1c344eb8cda188a266c5bf0c110afe2a985cb1625053e2e38be0809f0104027895080a70afc236404f808625c40228985029e13ac2668c71009e2bd44c4404f809e010c4b88c6912f201144c2814f09d6133463884e9131a136402980510bc2140c36486db0f7604c21d1c54b099d053e0218971008a26140a781c1004a0e8c09844cd8b8a13320a7c045130a01dc03983a1004e04c2027c04312e201144c2804f0f3e053c0a883a312f2262427485e11319013e266829708560014027879f022a1eec4a086d70c86043a3cfc79f099a17240218971008a1f744c247bb899a10ac027805302a211c44c440f581ea04c23cfc4cd00ee01d42e487c289ab1ac436d44cd8ffa26240228985008625c4576898d026a135407a89410b8e1354021897118d225e42f087bb0f3e10e414f8983099a25b23fec045130a05443fbc3c108ed1f76098802718e213ac1d047c3808625c43e181c1004a04c23e1c04312e201144c284eb18e204c226ac4d5008a2614021897109d61d16638813489ab010c4b88045130a049c5658aed09a90e8e03a80730745052e07a814a8e8306440d7430185260824180470589ae07a4267458d8aa208ba2c5c5d7162514865a6870e86e315745a740b1900602c43e1418f9766182a091c58d0a4a162a058cc77100e02c42798123101a1ffc2ea860b0e661bac6548c90816302c4091c80d0aba1ffa058c7ff0a42202c2f58c77100e32043a28741101a175430587330e621cbc36086eb0da6186c5dd87dd0a8a1fdc28785130a761ff41eb848f082e2b0458683fb1002158c1bf841f100a1c241cb8705190a137c204845d06e20ee40e7818f015e02c409147f78e5e186c64087f6995313043824ca78b5a11e423e820b0609329614285dd0c5913de0ea84f698ef31dc4064ca3829e04ca650c61b0be9326e23e8b1e98ef148440585350aa6320463b860b0e5e186c3fbc5f50e5e0c5c64d87f6993f125c3044ab58b8a2ad264dc28d0c36326c6408bbb0fba080464ec3550601326e640831d17761f72290c5bf0a413226589851905e92dce34286cf0e120a9421785e68a4332044048b730c2a203440385cb0aa6) (ReplayFast.packedGroup 6 0x80404f8a9d09062ba411385a50ae6134204fc68d091e29542a2841707ae0ffc04f80a1017204242dc80b110e61f6c59b886116d2118c05984a712fd2e063468a55021216e445b88c7051a0c745b482cf172d2da638d887310c23424387841f08c6173c2b186d108b20e5c43d468d94aa04242a2868d0b5a1a345b48b810e4a1b3c38288729717121c42a4b81954e2152346c20108560c74346421f8a7a2eec13081f3043e1c9a44ecbbb154e227219cc33917a12dbe2b2835496d30c5c41144cf997e133a5a5c2d91a020d9c279825f0b0d2b0e18685eb06620a242ee8511158617d259bc7db067e02c252ac109120f17c430b48e589e60dfc26748e186321fd2467cb4b177523361e986f083f70c342dc88cd03f6145463448cd861a16e416c85d105122d240fd869518d21b3c288842d0bcd18a631482e48ce719cc33048c3861a16e40fd46558a5e08aa0dac1b50ce61942235c2d90ba20a2419881a30e0a0da41b382c904e204b20fdc7290c3e1c7c55e87250d9e1a2c16c85d10512068c5a4870506d2179c16481fb08d6195245dc2d90e0922d62e8828516e5229e2e38bc2914b0cfc11d489596d2104a275c54b09a50a2e16482cb0516010c27581b68b9b2dbc0c4442f89ea17342f241098212221217cc33303ee0be2084c1090922221a0d1c33117b504260d18109114a229c45a88870c2a0c2414382dd0bde230c17388e5066222ec34a8bdb085e225245dc5b50d0a1b3c5b982a50bce10dc48348a78346042445288870c2a0fdc45388c305b22e2434a86cf0e0a238245ac8bb0c2a22d2452c8cf0c2a233238cc5b50e311c162da8704887b107c21e46878aaa1a1a400c30917151c662e78712843f19e410f4687881a15b2084c8350ba20b6408485690c2e16d412e83070d0e17bc1448bf1114a107c23185e70e222abc641870685e70d4452a42e995322002084c8350e320ba4343820d166e0c1c41182f30d2a2d24084841f10e52cde2b4825d0c2d250618488228e3315a445c86168d1b06b459b802312811a1e0d188468d0713cc0a7443f88c610fa179c331061232541b382710e060a1c2da868282130cc41848c9506ce09c434685d10e060a1c2f785b50a3a0bcc2d08bd70d121c4434381088d1b1c0c18482870b6a0cc464a8bdb06ce1a5413886838d0a1a2c3678b8b02130a940848b80885f0c2414382dd066a16d42e88c9506d205a416486890d1a2abc341871916920a942f3842f05e532562e88309050e0b742f786a10d3e2dcc5578c838a3a2d225b9c5b516e52e062e88d0109ee2e121bac1fd06ea15440fe8bcb035a2e021bac54b17960dd459b4bf184da320a1efc3df0ae12c0633f8b0109a12f9618587f2977f008c01381669737173c5f24b379796053c580c3c907212bee2e38bf095bb150c56e48fd80e601b413d41a5845e069404a8bd4814f038405341a38346185444348fb82aa3112463c201051a0c7418148b7863a2efa459c555166d22b645688b705a22312456c2d91159068e0d188b3110d22e624883f691671244457c321099908be4a08089045d0dd61ba85308347068c12e8886835306a4015489383520652445c3750721180641183150fe9068e0d1831f110d068e0d186008e4301c403a818a8e37221443987058b9e118c2f346f389e63252300c3070de6180444046f38b5a097c1b386a10da6221441a87db16fe21ca300c5ad05ce10ac45988230fea20d4439828504da107c1b388fb11fa1a7431685d1110916b617488b905a2231a2d5c07708ed139620583fc89032a64213c0e50315068e0d1861685d30b7416c88ae84b308b465a82588347068c12ec4910999068e2a385bf065e10ac300831f0642222c10381a30b560c140b282e904ba095403880771a360a0405d8b9a85d3159c2ef41a3840e0c8418f85470b7e068c03880771a2e0a040108293060a16bc24085310ace02ec1298afb05d22c020d1c20706420c7c2a385bf04ba14ac2b385ad060a16bc213870509ca1bcc0ca81a30e36094c654828101d2316a38dc087165a037462d46f38a8e16fc57d86f3112513962b382070a8e16fc68784e50e3600f412980470e4116b62d682fd09051c8618285af02060594390425d8a620f5c1ed83d904aa0e440ee84d684ab09545a3825c9a37077427384d08e3716fc2a38d170e3633dc58048a9804602ea449c50b1601222e445833f067622a2445c88b0672224a382c3910e0a142c26744e583ba13945804d179a1e01dc1e48d169a331bcc0df4d17835e134268ac539043d22b616e88ac85d30ba426b4d1385da0aea688c0db0501343e26b8705035d343604480a88c432c7431086fa9a1715142c44af3840e2bca28cc5d715422af45898519169134261eb854317a90b5e39b861f0e621a2c16b836902760b22683c5cb0b661a7c34e861b154230b42fa4d018ba23402574c3d715d1341640282b6985f30bc15f4d038aa60c541368c2299ff0c342fa871f157a0cdc2eb8b490a322eca676c71f0a3233fa66dc1fd0a8a14c264bcb0b17f5322e64b856e83ff00840ff894097672ecc589430f850e0c3c6454cc985aa17442f24bc18a6a2f0265bc14119d913561d984d4996304ec65b4af782822bda34cc5d70d3131861d88c608dfb14d437e4c438616310a096c0f30259326e2e58cda9923032c6584c85810a))) (q (q (ReplayFast.packedGroup 6 0x12662e284988ba717545b944df8ba6137a36ac5b917ad0a662db82988d23153c54f45c98282319a1bac56504ea0dd22d5c3c708ed0bae231841f0b6a10ac175452f90e2121c42642eb8e0a1c443838909123a05742d582ea8a3b143c63a44498a8e227216bc50709a5080e21a899483f70cc42da820303f60b5a101c00104060a42187c53711650bce000888085af00044438001056b027c5ba4203813e0c24185820285230c3444342038fea0bcc411400180022d4a0d8c27519e1014e25084cc8003014c000825c80a706c4186805283631cbc5578b890fe6080c0d887310d9e053c2798d010b6a21a2101c72f155e2e243f981b10b9200045e5854b071a00f43ba8421040630745a68aef091a1472147c6831a01080e0d68bcb0a962adc1c58b9703fe0ad4148828f089214bc101822f090506c639b861f0e5e2abc39886cf0d161ccc37583450ba20a2418782d905920b1c33e8bff0d222f6c1b382d706d207e40d8467d861220821d1c5c5074519b62798cfa8ccb154c2b646238a6e226a303c56715bd17a62b188e08bc71c44387861b15422fba1c7c5c515820e3c27985e30895170e09f86d4859b010c02082cc87db15b447283ec8a3b1714228844f071a2c82267c14f190e31ea24ac53b119911ae094894a88d3170c303442f8b6e3322216c6cf0b390c8e2b184ce85e7153c5fb42738776189a12ac2d9059100061838345051217442ce86cf0dd21a2c0298bff000210b442f855d0d322c4c0fc872f0e6e2abc30f8bdb05b20d9c1b482d705920b1c0d8c0d101e605a412a40538ba216cc59b4001868a0b6418385190d3a0d9c1b480d1051217442ce868b059204ec1638001064611a402986cf0dd22ffc0d8872f155e2f6c34880f302d207e412ac273031107c627a8c7683630afc589855d114100061798053000216dc1838345051217442ce868b17fe0bc4458872f0e6e2abc30f8bdb0d22057c0f882d906d20b24163816903620952139c1cb0cb61984325866d0cfa06dc13984f50df2303c2f44255892a1084241852b07b60d4412a888885e711a4179851d000216dc235434f85b20da2029c541000216c45aa4001869e0c1c2e88345051216842ce86cf0d162ffc179862308d20b6428c871b1a020b24163869d0776073c0208455027e0d9c1b480d10cca0c8c23680530dba000421787848ccb0d14144862305b20c1c28c869d06ce0da406885d10b3a1a2c16386cf0e360b2409f85a108aa010468081cf07762ffc179846d00a61b740008799085f19d421781b68c47096c1a7846905e611ac28ec3230fd111ae179881688d30c1c216ccf90e561cdc5a9434f860e17441a282890b421674367868b0d0a0bcc16a8cc9054a179c16480ef077611545bd42f3860e0d142e8828905e216d417982d90a32167428e869d0e1e1a2c1b483670e363404164813b01a211a4279832b051217441a2859d0d160b2402082c703962ffc641820d069e188c332866d0aa610bc34c81f9036d0d3e0a787a085e70d3c2da8307068a174414482d90a3216845ff859d0d3a1c3c20f868b06d20d9c38d82c9058e04ec0e580d108d210b4020849105e60c8c46b846b0e561cdc15f87850cc911ae23588a291af2fc40fa86990aba235a179c34505e20b9c179434f869e170c5cac54116a90d3e17385410b6a0c1c30a8325068a0bc416c851914ae1c3c1a78d010aca09d45ca432585e20c92458c2bf162615744584c838ba22cde1448345166d30062b184f0861f0d141878820916b0d2c45a4b8185aa300213dc20104f506a629f85c703512dfe67e8bb281ff03fc09a45858ac6161245acb7f0da62e0222cc56308b110fe2da843e8bdf14d42f944cf8a7e141c267451d85aa0d1414485cb0bde167428e88b4899f133c27845858a7e1612626c553178130d60fe8c7a985b02246604bff868e157c0fb8c348b0b141c2c2422d8a5a08b25fac54504552fbe61685f28aaf2a8455e8c8889db157430544df8aae137a22cc5cf08c6107c36986cf08b213b438c4bed81b202ea5ebc48715a52f465338a6b0bc22942297c52f07b20f6c403802a811b02a4686808d09052f0e1a18bec8cef310c33b41a9913a06a24ffc6b50e4a2b4a15ec03b00720af219ccb2f067126f61a08c1092e727fc4de816f12e52e6e1308bfe9337266c5498439150909660fe854504ea09625c0c7310dd915362a685c3063e327a5b9c55d16252da65508c088b4317b42d04b3799fa33fa4edca2313b605a44fc4b358aa614d45d94b018aca2b7a54ec3370b9617b416e8287061214745b9859d8d2a16722d0c51d0b421c24395859d8e62322228ec51d0b3929562b28b349417299c53084391325270e29e8319176525fe2b28cda91c3141c2c3433986320ce2461c54f17e91c0e16e8702913b00f401d84d6835306a4580471b8ba22fba084c16f1385027e4428109013e20d418685b9066207ee0fd88c30bed10fe20f843e8d1b178450545ad883e2e6a04fc84714aa027c2b2820715ba25fc08485b90b5a238444e87250d9e1c6a2d6ca55013e159456f868c843f105c2a1848f1899027e4238a55021216e404f85ad082e150c24783d707fe025c47080b1043e1fd22d6c5ad12ff0b6441a45ad821216e404f88e1113a1ca430f80b10fea0ce441a409f970216b452a868d082e123c2a283d707fe) (ReplayFast.packedGroup 6 0x1edc55a87b089bf314c3cb42ed8e9e1d9c016803b007a0bb43c8853f067a0b6448e878d090e16342f142d7807600f416b42ed85da2ca2219c5430a8a1dfa176c72f0c361b5401e891d0ead0af626f850285370cf41368b5d084901ae01d803d0a92135a034c5530add019e2a98b1c807301043c2402d8ef2225421980390b662eec394861f0e4a1b3c34583190a7a172c118802d00ce01a416c833d1a021c6c63c8b2506d20eec0a381d904d6140414586e50082016a034c03b007a1e9c29f84d30cfe13cc3c985e480cf01ac03482ed0ef2225421980390b662eec38f8aa1041a17c403385690aa609b421286170502310c51e87a3057a1e4a01cc895086616cc3bc803b007a13ac01c829b06ae13cc26985490efe1df42438619867a313214dc0390ef2225421985b3007600f43c3829b09a613cc283878310061df214dc0390a7e1e1a01cc54b0c321e243bc88950be2185c27584330b66172c2f68069007200ec01e806b09a62f2c27982ef0f360b744c885e512122964516829b0c591e260fe8779112a10cc2d98037007600f42a985350a9608ac403825f060e294c39386ef0ade163627984d289d710cc44a8c190ef200ec01e87810c321edc1ab84f309d510ce3bc889518321ee42dc858d0f122eec394861f0e4a1a1418c853d0bda01a403587a905da175c67f833d0f5a270c15e85170f3a30cc14282a506ce1c2412f84331261163644a8c190f7216e401b803b03fa186443e853514561b542fa87b3060e1632515c61910fa1de438f8aa1084a1ea2498c037007600f45158931042a28ea63ec421091a120a60cc5c5091a00e401e8c18857b0a3415e4c79867a0b641b34c53807600f42e2853f09ad30ce3c9879d05a21ea23c9c2d905ba1e4a60cc42108a119f6186867c93630cec629496393ca258c4d84b05872e2c1244ac4490ee518b638784330c5911262df8448822f335c2018894814701bc03981170145111e60c85c71959110e22184470b5d307660e85bf1089307642188470b8e204416e85c510761f2441e8b3918361c122f1c5cb0b72178c2f241b9831a015c02a86750cd61ab40dc8b4f05aa140a05cc247017106d60da812a96772d9c3218b3b0135302e6058b6a981305bc6584bff87562a6a5d1c3af1535189606d8ba2820b04143124bf781e2319a5b0c3b708262d842364bef82d22fba5f8c82d000220f25f7c0f30b852f960f78aee8eab1d543b780010ea51e1609c87848c7f19d431f4bdb81be33925ebc14d0e392d060738b409747091c5d14ba787ca02725cec07d01312dfe0788b7e972f05642134b8981a60622021c043039e18925c2c00b01311b0e07786c296ff05040854b73866220d25aac0d919c92d4e2dd85f4969b22145a4c8350346211a0dfc1e3037d2d060a6818a967700246754b378b822e721adc53d18d10d662ae8c7c86af16cc29a85530b960d6c59b835706b2322a59bc35b0b6614d42a985cb057e30bc399835f18f10d6e29a85b306b631a2590c03b19651b8e371848895eb0f0457a8027073d2c262eb833d170907fe2a581a703fd2c0e05280ab0a8a022a57dc2c3037118260268cd28a9f153c3044adf8db211c22c7c55f0b1d2b761738a5695a30c7c5794abd8baa2c4a54fc5950be915662ec85588c4314e4310460d866e163e306858f0b2a30ca2c7cb130b1e18321a2c3450b15294e29a85f4900b0a4c104830483c307844024a4f938e05bc4bd48fb871611422acc5591611167e18e88c7051a2bec5cb8ab711f5069618e81a48b33167c2cc8593061a286619b8cfd16fe33b42fa42918522211a15ec5c700d600ec01c80691a2506962e3828d057a06924dec969080628624cac201063a2b424a0c979138a05bc5024707861a1c1a2adc16906d106960d288c689b7156c26d491d8a86105c1fdc3d7091e0fea0d2c1a5116d23962e78ba690070cf44018d0086b7154c2e587270e4a1c7c37786cf154215bc2f2835b057d238600088bc91af183c467c343067a1f1a466c34d06921f1a459c001106522c62a883fa8ddb0cf4376461196161842451c4a309052226444886691431ccc5a042298a8a08a42c4489d8aa61842444c48710a10ce619c8bba8f43159456e41a585fe06922bec57d0a61137e022804309bd18ae2a18a5485f326f455882f88a0b18ac282479982e6262a395c267061d1c0e1a18aa318111bce1e68cba8d2b0b742db85e48d23175459d467196161b5227bc343108d003e3278671001d126e03e80b4885f29244c7843914850bae2db86850d9e30c4379842e858f0c8434842b582a62b92147c645021d096e15a82d90ba2027c4398823050a221c2f582ea83470b64198800105e20a3c173894103460ca41a88a4e83471e6412d87a100020a3c0d185b71045068e3cc854f1606083412d8001051e250417382d906620a24178882311021c0c16381a302be2cf44308855095610341a88a52858f0b642e88695157a1a1434586cf0d3a0a8c15282c71a020da41b3814104e213da147c7990002126c147872b0b66221a395c0010fea1cac443428f8f32126c00088870b661be4388828e8937126c12d83f70f4300044408bf10fe91e6600081fb10d51e160778c668df30c3437c472b919e2e22383c5b30e361c4437ccaaf0c362d2428a85f48dd30c345f246dd818e32122f4c53f0bd1)) (q (ReplayFast.packedGroup 6 0x23ee0ab8c4489af01744928ccc862301c4036847683db07b43be42af9106210c188881e81f3171422284d702ae03e415783988a4b149c5ee422d8a4a08b20fec27f11f502fe0fe80908127024c05f48fb8b8a23ec01549378b8a31b232ac5270ca924961da83af14f1188e29a85390c451e760a08bf68f372a1c1d48a7e89bb05c40b7897c800f0f9c00343a38f3a1e6a0eec3a303b911264a784491395017606981890cbe198431384dd00b91e6e4b1879b12a605ec4cf4007800e2494498c0350c4e18c41f38cab001a2ea2492c63118d500ce01983b50db5248602581df00f124264ba89ed02ea26fa461ca0112ea05bc4df48a9940205a44df45e38bc6260450a816f139d22561f18cbd0c621a9c1c3483d935205c44f9480787620e123bec0470ef91e763cd879d02e605c44a147b98f72259a401c9eb12d605d44dd47b9889228423dbc98702de2762061c13b0185035e02380d700f11ed63da8a28857707940f582ba8f6b2d3c518436384be0d8c30e47b393ee287c0b489d886c70d8c1af8a04877b01341de8078825f03bc09747b193be05bc4c647af808a2e8a3d6c24f1891030e0b780c28c9b1c043268c4a8f5300d45d441b587620dbc0da40a7844a029a3d3ca33039628f23d2c19115f108ae62b822a8f4709140ef81bc869317541a4479d934a27940b789588f371e6c0bc816d02ee25123cdc96302d605a44a5400b846a002a126c24d01211e5e3cb879b127e0f8449b479b87c60f945424797950224ec1f38a908ba724f41f18a82842725d42018a4480070ec4001402d805a084c2e94795906a068c442479385b20a6a141c28d10860a3441288470bae1e4c14187c9107a183c09487310d1609523c9c793066a0cc43e34793851a13dc3e442ad855a2b8217ac31303ea14f454f82f48f23056407383fc8f1f07f43c6c54b0a610a762b388c2833f04fc22b846e821f04f4077829d021d067601d86450c6619a40cf819d00aa2e123c5c0d911520e7a3c4c14716d91e1e06e804702ba0ff2269c287061216ec26947858b8e2f223c1c45306d204ec0a3845a8f0325544f0816f1341177620f85dd17c51dfe1db84708efb036c03c41e38096078c03c46138166184a3bcc9ed13ee15ac4fe4773849a24b42984697882e2e4232cc3d907b600aa1a2c65906890f7e2a981f504da0cdc1858c430cee1a5c37d83de8c1b0c640fa860c83df07a40f782ba85ef0cdc5898ab105ed0fbe5e983908117022c1f74767819e2daa2e6c33d15461bb20daccbd07c6318a0b0c0f302c1003e083844e8017072c007863b016a002400581b48187030c2e6849a8ebb079415b467783ea154c13686771a291d5e08382cf05711d3e2738aca8e870e2c089802a87ab03dc0448ae500c201b40158c3d07aa0df210dc02f006609b410d4609924e24f422b89388b3f31dc58d8b18869304a45938ac683670d240d9422f8a96080418e88c7035a167c11743a181ee059a0e2c6450075070e0e181c500ee00a41d04015802a1822391c01516b51bce00a89848dcb00546534479802a11e2105c01504151abe00a8b1e812b005404a427f802a09fa33fc01515cd18f600a8ad8805700540154079802a01e22acc3e3124906ce0d985588ba724d410a8a2e8ab3156458d85d28b4b16a42d287448c231844529462d802a0f2c58345e38e4605ec0b989ba825704f4095458f827e115c2018b6089bb011426e458d81962cea223c157088d09562e88254887b16d421e403b827200ea1adc31906b502e606d80b88937030c24d456f8b8e2f3215bc5c7056d0ae62e382b88a3317545d74501819632ba24ac5eb092913ae29c8c9889cb172c617448b867a146201dc0ef0215000e1f180070c62026c001800d0075046e245842b0235137e1128cee89bb034c5ff431b8636208a1aeca0d06ba2942269c5d51431124e4ee898b02de2892224c17302f626d2221c31f0999103e0a381450bcd02be1e9840f015e101a219c92107ca274215dc5c705750ff600a86f28733055c2218446820b00bc08242ed862e0c643ef42d78c7a1abc05b800d073108ae1b783a90709086616e8110835301c4037850a80d7319462d83fd0456132c678405d87620ee453d403d8582202a01dc03507c60ec45d4403782e605ec4d6402d947e24bc10c8a28802b00543bc40199542227200ac4490ee600b43a1874f003200ec00a8267006d00ee2d8806a806f006400a85350aa600dc01e8b2906921ccc62686ef090a13942b8401980760d0400c403b802a00b43c68c190f1e1b5438f8aa1084a1e2a00cc75718321d7400a85530b72121c5e0874e802f0d1c2b740158ece00ec29d82ed005a0b5c00a849318a6137c3dc878f0f020c6c2e5855f17660d243d2401580760f7402e8017002a006462981a885af0b5c01e8bca85af00ec29d82ed05ae10cc24984d3061a3092269c54509a60c1c4038201062e1e52269c2ed092610cc2af82d7007614ec5d985cb0bae1ea2249c5bb09bd10ce176802d18a61e3a16bc02d15fd00ee17684eb0a0200ec62987ae807700ec249802d06821e3a01dc433005a00ec01e8c530f1e134c16b84f30f6a2c8c39986eb09ba1e92249c493170d15be0fb858e89d70bb401d856f09d6314c2e3806b0f5d15be176802d0a02314c3c787970abe0c6c1308c230f491406176803b09d7) (q (ReplayFast.packedGroup 6 0xafa309c823093f301c41a4299893e0a62308c34d0c25162e2c585ed8d2220b22dac5350cc90a6624782988afb21ac464886686e30d0c30842998b6a123414c837110e2220c434885f0fb2107c231855d0bd90dc64c3837f090a15f41b8884d10a21f2c21e86cd177116d614c848d06fe21ac42a8873110a16d4443848513fe10f2338c8270002214230cc1350be704cc00f806d01750aee15d8d10836315940d8458b8696162a2e9c97712de0b0c4a54299853218621b8c5b90a761b541b889888afb1f3c425857d10cd0a662e9848d090a128423d829910d221c43ec885f0baa15741a18b130e621b4c3fd88830d1221e22f6c34910650a662f686710b9616cc4b089970daa2fa42f9884d10921f9428784ed083e118c5e587310532204a4cbc7250e3e1b4c550835910b21f3420f8463144614644fc49619096215c2768b0b15a519c642888670fae19c44b0498990b21f342ea8bc28ba721cc42a848d10d6128423d87db110a118c51189f9151e05ac2e98cb513110a2642382891069261629e853b0fc923466068bf9180a23424c0c545116e2dbc0d24619891a1862120c71501b609024b5cbc50bc5232641580011075186625084850c3221f4440884f10fe1f542bec53b0af9186630c88c9110a21cc42a886b10c2118c2068a8e9193261c2a988cf16261cbc30d88c9110621a443888b5106525864378883167222124aec3371049252658a8abd130923863e283170fb118663e787d90fb61f1c2dc8618919317bc2dc85b310cd1e362b3878c912b0cd4449c3370f9122462dc8b3484a309441a9488f813e21aa160c32f058117661dc85d88aaf0c242ab41ab835632fa13cc30904f119de1858676840b159c102488d8762225210cc1410431163e064858e8fdb0f8420a43cb81d20f2c3914313907e1fb41898878907b1f6418687c8856f10d45bb41e983d20ada048c091012515f61a189808aeb15d42be47a791221e9a160c2c102e605b44ae4525845a14945864093812614c23eec83d111a0b64447427784ee1f744b08175135d1f760b58169129106be29f8588804300840d747079192235237cc5cb191e179a11cca8f0ad62a52119c233148228c411c89748a5314a45c146a5875a0ecc53e41bf89d206fa019c1d50065022e071808a8bb315ac20a4221844213a40d44423867a175c5b8842288df0edc237444f8842113a12cc56504b1155e2e582dd050e0cdc2ab8b6488531764582411d8fba047421486a48bf317e46068c051131180e17587308a83150430a8602866306ec4494205840a2382144c3310b660a22344c39711c911561ac8b0b181910762e58c1085130a243838ac30df211543448254801f107400782a48f43081c3d0459f89e6167a13dc20704f50d762b282751a150a4e190854e84130d7452f419584120a4c0ca40c789160b445b2400b818e002a2c1c5270a56160a27bc4f7148122460e681d7146108861e1822103c520f616e82d111211b963728482835706ac1de4177907a27a45098177136d0896496857f0aee339a011cccb00463342053c0a7044a008467b42c193d625ac0bc8a1482570b04095483d939a20f24c8c43b1331263654989dd08ae2a2a2d4c5a90895262e5f8886e930f17544c2c5d710591bc60718c3c8103020c04086f091c306ec12b48c991922384469442d908a10b444149818b662ff2290c5cb0a4217924bec7c11a061f1a4b9c341067e1f6a4b8c9b91436115c51049578b72294a306c53d0c190bd6557861b05e907ee0fd88849167149c295858885e70bcc43e45cd85b21732179c84105e620ba216c8b3110d07ee435884703f620d213cc5cb066e0a1c2168aa484ef268c4ab816f13c5092e1e783cb0245092613b827900f1090651b8240847f092c38a4237847e09242984233941e08cc11b897092a325cc4be817702f225424bec95d02f626aa4b9c981139e05d44fa495b90c2217441c8001105125361b783a9073919463288965136605d44f346518ca2256c0b789a68ca305ac0b4894c85af1c0416b865092cf1f5c3ed87c900021f1a001c0cf000518462a98610822f0eac08b495f819e2e9a0cfc3ad033d0f7e29b83de8743023c1d04947839230ea200c13908011f0e06f87c2825f04e409743ed8a6e0fb2035c54b00d504160658104822f033c08b461d931628940b589fa806f25cc01b894702e2257a27bc61d14dd0cd619a84f692c71fc43f180010fc1070e27481c282c302140b0479f819e302a284cb15162e01a2093c509024d06ae0d5893681d703ac3cf46598cb22ab24accc730ae125566288ba115491f0e3e18c6e8ee7032406a89748e171dcc3854953819a033c523479f8f3e01e24a7ca4f1419040e2e281028f631ec451347b7937e05c4520479b849e2e6226bc7b7143d017602e8ccd09ae1e6a374c6e90fc60c6442247b393be26fc2b589d88c3b15ac53b4363848e1c521b0c3630c3a28041b08a3c8ef30c9c3bc81690f6622a42b589de928b25144fa8171135525160b68bac9287263c4ce856b132d24fe0b58980927b2a44525856b152d24ee525898f0876290a401c803127625740b789aa927705ac0b489508f031e0449d816b02d2251a49dc95f02ea26b2454c8a913d90c9e56b8a00827b0a5c193400b827a002a49cc2ed0fe60c54410492585f60caa005c2c30015) (ReplayFast.packedGroup 6 0x24bc03d809a80ef12b40418a4b09522924010898f00660fe4006ca47076e04fc4f680f3024210d467485c308da003448486d7186e2d9c4978953195500ce52389ed08ae2914019892f00fe2b145218435111900ce22b8a4502a6037c61b877300660f741f080ab011e290a019c457148a0edc09f815300822b14521843500ee18f45268033145202740ed81cf147a28c415981dd023d0276020813f006a0edc36d407780ee071c1cf836d0f510086525810b010627b4525813901e612b4523810d0c8a18cc2548a49076e2dec22b8a45158a290c1f08767125e037c61b877300420e1a047c3bd024e06aa041c4ad148e046c67089750946292c041809d131d020e2518a4b19c225d408d8083148612b45238c4714922f6c49783e50b1e023a04ec13901de027208dc42b009e263c2518a4b021710dc07bc4a91491020e1bf808301ee10bc25a893a81ef12b45238083131e04e40778ce112ea128c525809d810e24bc0108acc810f310466c408386fe013c15a85c7094612a45da402d9402020c252802d149203dc5214083821612fa016c035140204ec04080411496129452484350766021c4ba80c5181206243c48ccd131e197432f8457038e020c36c8a45125e2ddc02683bf01c600b457789ed147a0b6c5d84087894a29245008cf313da02745f7892f08ae1ffc52283a5077e159c1bc8cb518b2021a085ca0101762804040815f140204ec52584a5148e2e2432d865313da122c497816100e503de1e280f7125e0fcc01689ed158a29141d6845717de10ac1bb888b090503de04e80bb805a27b204eca4b028e020406581890cba020c52186430cb6192c610898f029626fc0798c0f011f2b145224083876610d4648402d8106023c04087c50b8e00b44c782b10dce0ab404e8081011e1f14041802d131e0ac423487d9147e1b9c0878b890312291c18c80cb107a1f0449789950de100b6041808f005a2e7c4df8081021e00ec321865d17121294523409d8cba199c0f087b4805b02744df8a49028e023c041808103061cf425f8cf312ea03140c4865d0cc22d9c321803b131e055415886e714522f8452683fd01c624bc0168b9c813b328c041408f852e0b9c041c081147a1f1c16c87d68103060c11388a908f60e8409e8183044e22a4461859d137e33cc5238401011e02ec02087b7021e292c07b898f01022a6c322803b165a0a5c3fe4081844e26fc087818311521edc4618041011e02ec09e83a1149603dc4c780ef125e16841678cf3148e10040b889031202163452683c901060c1c17d8367177e11fc351808108560e442a483fe8107089c3db8183118604f42c689bf021e22a4020808f01760e8407b898f01de24bc6798a4707ca10044818901147e0274041864519d503de4978cf3148e0f942ce840101ee0ac43738a3f1452042c0e48c271461042e313870d0dc200b418c811a813b16345268a3f131e03bc497890312020a8408586450106175c514802d0339020e31986b9013a104c20a809b0422155404186208baf0f8c2658a428b1b07540e785d714510a8651f898f054228a42c68a4d039e175e3d68a308b1b28fc4c782a114520a5c3dd84cb085d02061f2858d19d61b143228413082a18cc2aa895f013614e404045a1890a263c0c18227118626fc4548cf3148e10040878a4312760d1432286330d6214021d0c227030630dc461413d8306089c461850f044e26fc0c188c3115216741b087b705f60e844c7847b149633cc5238401011e02ec020810f07ca168454d870d0c8a083401d8ba5027916863cd87a68b3b00bc287cc37125d10061d583b1148a0fe65628a4285af032c0628073125d089e1138134851f0ecc1d68a43148a0dcc668422781fa27b40b585f312e902ee06080ba821f04ec0a089bf00eb052c4c74073986e25d2010c021095a291a010c07500e605344df815b1492054c4c78159026e037c4ba8773076e0084522821308ae0b5c48484a3185a292c1ee850e804329244c78021085610dc2178a4b07f230e2010c3b70ee600c451e89bf007e0a3c51480210c821914324859d0c962a6c36f83dd0efe30f416d890910150086200810f052e28fc56a8227004116761db8a3d0c8a1ae454d84150f4e076c2b4822114990a3e0778c4f053e0a3a1c3c13901de00e408681c70c8a0ef435883871485156e52c8a5b18c224ca287c4370b1d121e24385fa84af0d545b7825689d70c54176882089170f94317443182521b32207c40f05c60da2211c70518362ee21a2c0ef08760432185c4070d822282082c3df02090c26186895685930d941644279850e0c2419b855305a2122c1a284230d3a156a082c5530a720c2c0fa867704da2f1c27583670ae20dac0e983b9028a0412007c27908be0a1c184859d0d0a16dc16e800f0b4106362d985cb166904961a585d70bd616ec142831705a21a7c64b8bbb0bea17dc286850f1626108c3988737024a1a1434587090c3e30c41528b09157607440c681990862191c675469f85a20c5c2dd8c2306ce1434650869e81631fe4058880d0002202231fc63f093525be29e85f492c3129c555494b8b6e232616e86f890f3261c43985cf110921265b98846904f127414c45898b8e341211bc2370b111b362e88b808d23068c40746718ce220da344c87d0fe220c4681881e8533124414c42bf96ba))))) (q (q (q (ReplayFast.packedGroup 6 0x9b403480190df5007629c826d0b9602ac00e8509067a0d0418580b0815702ac14d8793015613cc2e5853904da154c5878197057e257458987330cf208740fa8824857f02ac13682e90426058446782be85d302ac14dc3071592014c055c26d041a15a430b80ab000a2a641ab8315067a0b6414d82e914ae0c1c27582470ade003c213814b12810d5e10686e90f2625740c68832862b09b42b48617000a08341ab831509d60cb45a1816114a10d5e19788330632063218ac20d0ad2185c0558af3060e20cc467818c86170d5c41988250a7209b42e58509065e2b4429c826d0b9601a437f86cf0d2a203a163c4a10c2a223c5a68213110a208c16e85c111020b1c3fa826d062a151c41a82eb0d420d9c19d800e85df249c48f816f12550b7e4c5887283172ba40c542d782ca00aa167c35b0fe90ac618b869517422a9a156c4b705310a863a28bd9029631720b0c1611062058416e880e851f23f421342819006003a13fc14b17b216945e9427796162ee2055c56904da02aa139c961166d092606e870a8457209c25f401d8aa60072113c317180e2e3c553406b916e2b72007c00f0fb21f6c035871f15421bb43e3400f8922003c3ea819d8c2a2e92007c7db033a1f144be84910fae13343ed85cb033a1f1419087c911262a7400787ce833b067445c87c0833b171c5ca819d0f961f6c3ea83df0f92084e18f844309422b220cec54d12cd01ae0358213033901ae03587cb0a7617c43e288e116a5084e03587cb0be208bc41e8aa70fad01ae035819d8f820c64109896e80d7067411384850fb617c411787c511c216ec62885f50faa143420b87d70fba08ac19788cd016209d45ac8c3700d508ae3ed85cb0b761ce439d88c91a0e0da45898367028e0344398825f0d9e17a42f287d309f213ec666419d8fb617c43e48893107a16640ce87c104561f142dd8c75050e14442e587d6833b1f6c0ce87cc845717c441e87db11261f2455b814f0f9e13cc2dc85f50a2a14342cd87d70fa221e43878712844f17c437a82270f822adc11787cf107a2fe2113c5f10f8a23845ef42138b661f5a00dc01b1301084600d83ca8417006c3c841fd80361b920f0c01b0491077600d865881d7006c07541c9803607f20d5c01b0e85069600d862c833f006c5f2418b803606920b3c01b0e45042600d8c70812b006c37940798036082a033c01b0d5d019600d809480c7006c13f406180362bba015c01b0055017e00d8078809b006c23c404b8aa62562007c5c1001d012651a82c314a1011e537840314d900de201816f1391007662186fb00cd006e0cf80370eea006c564801b006e014c3ba401b8096007400d8acf0ede1dec01b87750e7a011c18f8754808f018402f80470092018c032874905de0b7413b404b8096007400d819f02ce011c02483a30e79012e39e80370eea018402f804b008e01240318065033e0e8c23d8ab90e921dbc17782dd0ea60cec2e98109140500de030805f003a006c023804900c61dec026876b0e7a062c1a1889d0e5e186c628874b03560e8c0b388b70e7e0a04136803683570d44026876b0ef61cf41a1889d0e5e186c628874b0e661bbc02f80610316154c29a80470092072417d82ff0356253c18c84cf0e7d0726026876b0ef61cf41a1889d0e5e186c628874b00be01840c580470092018c463873f050209b43c041ab920e0136026819f80c2017c0c5404d8e7a1dec00e801b033e059c23f847b08fa1d6c3b0804d0ec62ce43b787310d9e1b4c39986c1072e1dec2ea855d0b6623943af853f071e29543ac80b107a62faa026c77b0aba01340258c0109e61dbc2d9875305b214820cfc77b008e01241d1832f03561d8c0cf876f16d21c3a0d5c1ab0ec20e5c3ad41ab809a011c0248650833f01340258c0109e61dbc2d98d010ea506762ae860c82c30b64168881e827b0d9c5978aa6826f09843f7412784ce02c208dc30d1049045e2af8abc82232114087c317061a2042085c55d01660c2a082c577045903de251882681eb1ee426e84488177285449f89f4815709f4002409d8b96003a047c553066e041458e40838b4616a2040c22b021901de07785c880eb093c0c88baa80e7138c62f4021858604ec615400d828e09ca002c00d137e001409b80211492050c07a898e80430014254810f140100160108075140202ec0028a49094a008403a8a01010200145248a4b001a26fc523848b125e01cc0a88131186e009c65c821280e7008403a8a010102292c5238b890cb618dc245892f01a630a4039407581ee001600689bf000a01d2019c3cd03c5001600689bf194600845258077184227b4002800d17ae26fa002c077147a008452584370062117c50084bf010233ac16b828f022200140198ccd0cbe0b7c56f40778c86197403b8a0105ae00ca03bc00d182a26fa019c081031100b60ed87ae804300cc22f84a305310036006802d004200ce24e8a4880430034016845f0531003625184ad148e00343b989530a1d00362568083149612a45248021131e00cc0068a43148e0edc0a989ed00ee2914047842b013a2134055892f005e01fc08b809b12ea18c431a804701b21b6467a86cb033e071c20a84ff167e2932055c42b07e203ea04ec3dd07ca1f0c497408f876e04fc4f680f30242170c484808f07ca143a047c3b708da1b5c5b38c3717da) (ReplayFast.packedGroup 6 0x74448288f9122e23dc3dd8191099233143a782ab00c616ba03ac0ab11e2010404b816902de05c447988ed1216189447f80d100b6072c0ec81d111f2245c03a88f6801302e447a869b0c9202ac478800911de03bc21c8cea8013130405588f10d561adc0ad890f006a1a6c05c88f5010a23cc32586370d661ab43358041012e03f40368155120a050448b813f00b6074c0e681d711ee23e447f819109d206fc37b8231048a242c47681710256002405a415b88ae253209fc4c500aa034406588ff11ce337426f820d033223da07ec0350d56021407e88f3027e245401a86ab010a11ec479413f88be0dfc242842119c503f662288f2802b1a6c35980ab11e2010404b84c1078200540e3805b0192035447688ff03da24840b381e5122e23e448281b911ed00ce05588f109820ecc1d883b50752244c4888917121e056c073803304162c8447c8905128e23da042c0ab11e2010426284c301e6004c042807f11da30dc47340b9895e2462055cc1511ea02ac0a588ef017224341d98439027e1a6c3248741165623ca05ccc15165623cc0a588ef017223fc47a80fd0c8a2dfc1b2829705ce241207ecbd9122619a4364814b11de02e447f8ca3120a075c0a0814301fa245a0e0c4bb11e9064e1b98c93098e07042748193157e14c20b6c365120904d6255891881fb132c47b40b9982a23d407e88ed026a2cac00f88f3017205b207ec13511ea03f4479816b001d05b6485816d001d05f61d9813e8287131414f819a828313042f081db0776140a09fc4c308720e12063c0d301a2244447f81df0349025e04b88f5027623c40a0814b11dd025e04b88ef027223c40a180ab97b2244a04bc097029623c204bc13f122612f448c403984ee0d6a00ec0c7043615541098537012e221c44185cb003a10ac00c808f0fe61ccc39886ef0d0a1a2c2b6857109e613fc27e8271126e053c0cb8821106622b42db8285067a300c01c82a6803b031c04b88871106086c109853710d202ac00e87f28157221c04788871106155439987310dde1b3c2b684f3029e20842e58aa508c621c204bc21304e6025c055817d011e1ccc39786ef0c3616d436a84f3029e087440b417d811e1cbc30d86d5003a1fa2055c09704e602ac433409784e6031c10d8555042614dc04b8205103e16ec246887910de182c025818f0e620c1c157868b00ce003c0af8831069605f41428129059108161398097040a086c10987f10aaa21e414d860a840b0064139409784e6025c10282a50e5e186c1768aa6840b025c13985b30842031c10d83d30aaa084c29b83dd054a1ccc39786c10dde186c2da8571154e2b4c27a825f060e121404682bd040a258c10b820f092a23ac25588e8840b108414680671666003c0b1810b016210142038393015a0814032802b039206ac1be42bd8bbe229c18942a586b2086a04bc2730436084c04b835905371ccc37786830b69025e139821b0aaa14dc64d830704e6172c10d83d30aaa084c29b835900961ccc12f86bd0dde087440780010b8a152c40883ed012e1492139c27310d622142d9821b0aaa084c29b829b0d0e1bfc3678d0110690a6e44285b30dfa1fd427985c50a96053c4118c51062e1c94175883484e722142d9821b0aaa084c29b83dd17161b5439386bd07d60dfc37e87f5106a2f2c12d40ab81561b52133c8a706a1097600c87f0818f09742df8491018d07e600c87e8818f0c1c10d821304ce22141e985370032023c3f8873311720a4c377881f10861cac1878c8d04de09c40fc80c710ee147c43740c7866e023c398868b09b2261c4188b09180609e406381b7027619cc0c44267860e086c2aa82130a6e099c1788273011e000439987310dde1a14187856d04de09c427e8751053622e440785cb0b6e0b741438557153a0bdc3ce82a4853700644b1426784ce09ce1638ba484cf0c1c00c808f0e62151c13387e3063e1f7c17587e084cf151c45c829310220bac412421b90ba218410d826710be218445c82731029099e42e85b3042614dc43085530b96012c0c78019043a097c13383070fce205461a80b0842710341098860843b02ac62842138426103442e840d043a217a139c5cb0032023c3f387310d0a1b3c34a84f30b7e31b40cb8801107218142508292843b10344308273043a2052139c40d04e6215c430849100322a743f388af107109ce43084910b8210841398107053620542db8019011e0b743f387310526153c3428839060e2de214dc861043b22e410dc01d0fcd084e20680ab18a2205400c87e7045e256a055c71f1542023e21285ec8033003c2a9834300321a74550894880330d0c04780ab10e200642798553130e162c109873310c61bbc5608b11109a103442c40ab8686175410d8d03043a084c055421d811e0074441421b811e006400e88330686154c55e872f0c361ccc37586790a7209b42ea804b07720c64628836b06ce086c0c2818703b60b9434786c9057a2a6a109c319112107d60ed81cf059502ae1a18553157a1ccc33c80190a7209b42ea804b0772007418c8b3506d60d9c10d85930b2a06140c381db01561d4431440ab957a1cc434585d506920b345b1408f803a0d0c2a9898716261ccc377876d0cf21cbc557808f108608342b482130d1101a65de8afd1735006629c826d00d21bec550842500320d0c3e340198a72)) (q (ReplayFast.packedGroup 6 0x29945348025097e111453083e108e6055c50680430856000c4e3813b0082009c1b6836f073e298a013c3b107021ea435481c70d8a017c20a80e104de0012008ca0d008600942158003138e04ec2528a67004e04b44f88c3701121bc44a78ccf07ba298426a83b30022170a013c4a514ce009400189c708ae298c1df839f0b8a0dea012c003138e283409d8041004a299c01389f102d2010c0968bb10312115c32e865f0cc2298c07b8b670d521b6453484bf158a0efc53083b3086a0adc280898305b624d40e38a5101c60182013c0250532000c01284bf19e6253c007402582ae00942d58a60804b1294532849d14d20f841d8803506fe283402181570006271c09d8041023223ec01289f119861fdc0b48a6b00ba298c33181d9039e100c013403d968a28fa019c003138e33145768048804f25ec51f87a31469002e0e58a3480072f64001800b004e24d40678b4114c9009e0058003186e0086256897b01922992005ca67001624d40a58003094629a44c9843700b627c44c980f100aa29440a4802114c601141d68c6700660204530402180b627c4078800301be01545288149029a30dc01e803f18ce071c0ed863d14d5002e02a8a5114ce052402d89f1000605340288a63007a04c40a5802701da264c6688a6500ea002c1f18a61004200cc6334075958a282a028c05b13e200bc02a8a5114ce05240018045075a014454d86450296264c6108063894629a2028c05b13e201fc02a8a51000605340eb81db029600cc51f8a6b00a20254532405b97ae000a02ac003183e01bc56d405194c2282c0da40039946016c5318a0d008629440a2806314ce00f403a8ac5004630dc0a58a611416299449a805500a2000a03ac05b14c6018c533803d141a010c01f814b00a9018e02d8af514c5016e5ec814b14ce0eb450680450086328c02a403394a2074c019405594ce264c02a8057886e0a645344055941a00c45288365147e051c02a8a9b16c6191410c405594a207340e98a35145e064457c8208806700cc51740438196031449a8c3712f500f61db801319a22992019ca5103b6132c5354021808a2b14531401f8066008400f4033894a29941dc8cc514d5007e00f89c680430f1c0a88476803f0f1c00f815708ed007e1e384a9141a007c010815d08ed00864c9819714a22e4c62781c4803f034c00ac4a514c9004e1d683b314c60dcc530400b8f3e30fa004c1350012244c25389188013002405c88f48013244405588f1002a05a40b788f311da11ec48a8c3711ce002c004890d0156004c478400b815623c40b8890b02d223cc0b788ed0c4a23fc06983b7012e165c28b851b0b2200bc1f2807506ca1b2c35d86df08261764005846f0812179436786be802b0054488401388ae004a00ac0d3076e002448680ab11e2025c0c4865b0d6e002c009cac5121d002e26184c108ae0e72004c4c30012002c48983b302fa0e0c1c288ef07ba10ac21a8915002624441f188e70f860a62009c00b1226130c00483b3070a10d415689148017005448881c1002a244405588f1001623bc07780090986004c2588915087632dc02b8384802702ac00988f0802b130c004800b11de201c21d891509662462005c0090986055c0058917076a0e0c1c283dd0856005448883e311ce046400f83110149005625c89188017130c004800b070a10ac0ab8cc280170f3c0ab84c500b20ec41d48911121e025447f800b11ea00cc073866f00be2c8433388f70336066414b820d042a028c473400b815623c4005801382d205bc4798cf311d9002e0ab809511fe002c476878702d9002e0ab809511fe0f3c05588f10026067c0f18905001623e2009c4c50982038c4738aed11f208d431f81b6801300d405588f10d661aac34d86750c6e192405c88f500120e9c02c83b307620ed41d489131222245c487801511fe004c477803d01ba038c47688e702de126c1188235038623e2009c64b015623c402084c5098603bc010801302de01ec66588ec807b02ac47884c50982055c0cf81e3120a2bec47c4021815623c4405803b052e0b443dd8904802b00241da8917076224441d989130d36192405588f1012e02540ab88ef068a12c448a4009817223d4355864b0d6619ac34d8035015623c4004891300ea00f44778157002a030406880d3018e04fc47f891111f223cc10880211209005601e88ef006a1a6c0048913015623c4020809700b6005447f81d7039607640e8890511f2245c47b867f05661ff200ac0ab11e2010404b869b006a016c0e38009122600f447781570d520694488801511da1df41e789170086075447c88f7048a312200ac009122600f447781570d4e18c435586b7006a0154487801501c2239c03e8cbc80ab130c26080a6807b00d434d80b911ea01d400489130d521974355864b0d6e02ac4788041012e131426184c101de004c03d805500b6021403188ed11fe01f447380e1007a2414108816712220f0448780a788060e6a01ec0ab11e2074c0e6803d11ee23e43d2890a80ab02e447a869b0c921acc33580ab11e2025c02a80d10196034c47f88e71222084401d8345120a0a5c48a814307ea029c47b4085815623c403a8041012e016c03188ff010a242c3128be711e5021606d80ab11e2202c077812b058a241447c82450cfe312448b81d511ed018e0eb81cb03b2) (ReplayFast.packedGroup 6 0x14c194407980f220140fe830507b20f6c14a802a812b30dc11f822c810f014c374402d804a00b2042c2870bd61cc439787090c361472040c053065901fe3968c13097d01f66798ce1097d0126029804880b725a422b8964808b016c3f24041808a010422e407180e221f203dc86110f60e5c4394077803a212a012c0251336264454140758aca08da009c01d0025018e0fc886480a72dd416380630c2a21f4029825c80e30074428405380c6185425083f710fa014c190881f1062210c13c800e80c712842668063094217fc3c288b900e2258a031c5fd094201d40d1833700ee018c54e809d105501de19280758bfa01c430a84a100ea210414987ee80eb17fc2fe830700e2128403b82930fbe01d43f040778bfe17f41838071104a01d4031889680eb180c21240718c2a00640388053060e17f42ff831f105e005417587310dd901c630a801905e501965ae860e80931ba4024406391720052030c35104b101762b2853f0b0d016e24c87e880af15cc2bc853080a3015c146805500a2048c125805b02ae01740378cc700a20d8202ec05f033e07a2018c1390061016e146805500a2048c0f78cc70571014602b8051051a01541cc87fb0bbd014614682b900a2331c02bc22b00ab0a3402b85770afe0154571830280af12ac14685c70b0a177c02b4059925a037452a80bc80af01342d74055851a03a413d805183d61d72025ccd5179d01261958002808722544244031808200c4361403f84a608cc058403d858202ea01dc1d9039628e201ac1e11a15007e18b801e80671a34504402f8ce22152012c025133500b63cb884a804f0bec4014025886e080a010cb8b110d007e30b8002802b0054409801f1042007440e84910339005600f8821102a208c1eb84971032207c00a881d18fe008439988110dd607c440d80190fbe0a4c1008321053a169c64e4015803e208440f8497102a00542a040218d22207a00fc819102a008440b8499104620542ae88130a76007c010881707a6207c64d830716321ccc360848d021e0bb403385450402003c0ff806515c625fc2b180b117e6206a010c823103e0d6439886cf02c21c1200fc823102a15743a3881d003a14d4409848f1032175458c87310e5e1ad436986cf0c36207c2d98c9b0bde008440b811d083e1c6423185ad11ca1c142298549003e110401d8645005a10441af804a803f0dfc21d83fb0956007a010c4991025007e4cc8441094a0dfc1fd40159046171440b85a306b21cc400a881b08b2206200ac54307ae203c00a800114aa204200ac0b1101e06cc40c40138fca006442a401184fa00140588127026d002e3528a8307522a22004c0f9088d000e001800900862832004c003004230dc0018935019e009a001c00914ce00444c9800b000610dc53484a3002200240018a6700ae264a001c00914ce000c4e38011132603bc09c8b7b021a19341db83b307760eb4009864114ca29845358a63098e192c649812f032628d416282c314be2944124820b129d002e0048a670006271c008899301de04e4020845714c6005408686450016260c01a400b8006271c008899301de04e400a810d0c921b7c32286b90012299c22b8a6300b211c40058a0d003e29445e881d7039a0f0c51f8a3506f2070c110823d0ae9007e02c81c702b2007c53581d909fe28fc07283bd095a128c5308a650fda29a200fc1590006271c008899301de04e410583c314ca1e2c084897b126a021c031400b802a000c4e38011132603bc57b81830006271c4a7816902e227c452f800b173100560048a670022264c21b80f714d1002600189c70022264c0778139123600242548a0d0086007c00a8af7031210ac32d865d0c96190c380880b0076107c2de828505a632945288681198a0a8c0ea8a6a802b007c2548a0d0086000c4e38011132604e40188041199a005400f84a9141a010c00189c70022264c077813907560ee45318a6b15ee0624215865b0c9600cc405401f895228340218003138e00444c98139006201044a7816902e227c452f80250c4a1274532800514d200bc01e83650c4e2a6c03b8a510d8e1914215843b02ba00ec5308297078e007c3dd8a2f14d6079c2ec80d707ca24d201ec4a9141a000c4e3816913e2009453283ab076200fa017c1cb03a228d43d68a2e804b000c679894e802300440128027895a2992012c02713e200f4060801101ca001406c897b01be24d4017804914ce0edc02880710806298c1cf80290006271c0ba806f004a25b436e8231037a28d2012c011007a037c49a802713e218e45b3802480a3000c4e3817501e6320431d864f19ea303c0ec81cb14c629ac5768a34809312a4008400b86c6093c0058004804f009c01ecce50021009e008847b14d2013c15a85c700e2036406f897b126a0f94254842b0006271c533858f14c60dec1cf402580fe12b42518a6514d20f94067809a802300942158003138e283409d80410086209c5348011126a009c22284a514c21e5c53283b11262324432e86c5031210540b4894f04de00f44f8402794d228340218003138e04ec53384bf0816009c67989f102d204b4317845707ce00fe5318035958a2982013c003138e283409d891b001225ec4a780c300fa062432d865d0c6e2d9c05b8cd701320f4c2b083e903e6148c5a88405075a115c3c440118022))) (q (q (ReplayFast.packedGroup 6 0x142a09dc50700c103be2b480ee8273160403041338af60182097c56500c1049e2a28060824714fc030411d8ad22a6208dc41b00c1045e20c80608223048c030410b8b6616ec40f410986b604ea022c2ed008902ee0218c6880c321f441780610176003c42d87650ed222045fd87370c3e1cbc30d87310d9e0d2c2e8804305b2173463c800d830e0032074c2d703b901864368061001e220405d85b916721cc439786d30c362eec36a80e9109e181c42d88750bba20ba030c0b110da003c42d80b31102003c1a681170e5e186c05d86d5083e16e442d85d5069a045c39886d300821cdc30f87330d8219ec2af80bb0eca010c3c1818f0a2a144c11d80610c2103a603180ba814f032409480ca813b027405383491099035607b8066818f29c4536403d8bc6315401e409f825e10cc1f383e11245025e1ad80628123010c00140878086294a042c133050101c6435809f10e500362ae85b30df2179422a8aa703b20034370848880c7018c3f484990fea010c4c287f1193615743f340638fea010c0078063090e01c44268899116a1f82038c00f0686010c03185b90bea144c28a8a5307ae2aa439987310cf61ad436986cf0fde1fac01787e7123a107c31587f106fe02c421184630e3216b4452810b04c60b7422083b901aa00c2031c7f50e3e2a84007834316622ce444f406184c6099420483ab16bd013607488a7010101160408002808700bc0218317045e0052021c0f706321fac3fa800f16721cc436780450086018c3f888bb0fc101161838319005e0c5c00a830d05061fd400787eb16721cc4367872f0c361ad402680450b721b543f2891d0fe20dfc084404d894e12a40284045860e00bc0268317005e00542e383190fd22ed4562844f061a0a0c1838b3303560c643f885b3062e00bc00a88a70fea1fac0078b390e621b3c18383010fc20d542ef8d01037619b2021c42b0fde0074022402f823a005e0218071010a172c19b830d031a16cc00b806105e6256c2ae8bb30a762c040174085969201c60308043110a021404b887d011e1cbc30d830910ce2adc038408580c2010c442885d05be134c00a814f0a0e024200bc0430f2a018402180b106660c3400b81390e1e021c20e85b30b32172c042801505f2057c16f80c70a7619c459e857c818f1a0c38c408780860c340588087008502462cf8876810f07dc2af86991061018600780610fea0cd4021830d05be2ce4397861b009203a41a887f1094e2a9c52e846300890186007804900860cd417a872f00362ce416f40439072031c0308841108616cc0218a530e3e2a8416f8b19108d01860078843108e172c41c84ed0e5e186c39986c10aba031c2d98c1d022220dc1e986d5154e2b4c41d8307090a0b7c44a80870a8a01840588353016610241cb883f0ac6024441282a108d50446423883905be087c1eb80c7108616cc60e8b190e621cbc36986cf0c3604444b787e3093220ec2318719085213cc41f85630445044641c82df10862c6439886cf0d6a0c1c0888283018e16cc48e837f027a04262318705083e1d5c22040438236021c2d98127002a0b6402181090d061392093c297024d04f624c883a812f00540778097024e000a010c02110d504ee559881e827307dc1a3855f0b3504de512879914e904d609482d5138904c652b897902f62712083c08100a6000a03dc01b110a02e40838015062e0b740018081012e022c058800f067e01ea083c8851692060c00d8005017222142d9828d020e0c1c18e87f51776098439480b10c3e081c098810d19c22d5a098c207060a0cbc1a78834820f006c05c800300aa0c642948c7b0fe901ee05c88850b66041c3fa807b10e5041e5dd831904c22e3200dc88f0932223c21080ef017222142d9877710aa20d42e881a305b221cc423800f0676089c0948015114e006c2ef87f509b22eec18c83390e4a1ca409e868b0d9e187c13582690bce103c233828a813f10ac44280b9106a07ec45d825b0e220c7430d82ce80f7152c05c88850b66173c03d809f002a0c5c16e84210932215455382b10e4a13cc34286cf126e2df45528197071a0e2c22f82a9091a041c1f7409f910a02e4117828880f722142e780b910d6027c00a822f029e211c27987190e2e1c44375861b061222041ba8507016221ec03d84da813f22144358463013e173c05c8317154a2554388870f1102186c368848710aa105c43087fb085221ea045c8350f4215942a281310a8a02e442a853b04ea159410085bb062e17d439287290d0a1b3c30f8c31032e2fd465a808b16b20cbc5a588848263062c00a40838ac613bc2788ac5010504be4eb855913a504b651b8b2d18f9049e0938317018d04ae00c80ce80a7014c49c401f80a6007a010c053004104460298110824f014c33e411d80a610b208cc0530e0d043e0298622821b014c492410980a60a4207ec0530a5d03e602987bc81e7014c3df40f180a61dc2077c0530c2d03b602987aa81d3014c19540e780a62302071c05311b1037e029888281bb014c46940d980a6236a06bc0531195033e02987f28197014c41940c980a621c2063c0531089031602988688187014c42f40c180a6214a05dc05310fd02e60298886816f014c45f40b580a6238a055c0531189029e02988d48147014c455409d80a622f204dc0531135026602988dc812f) (ReplayFast.packedGroup 6 0x32a010c421158a112c22685c7029602c409780c10042027c03681548067037c014802b001e0d0c25384a1095e0134017800d0102014c0338a070e0600cc23f82ff00ad013605684a7094212bc25585c7176a2b142ed80318842099c1aa85df0062139c121805c80630d541a88207031a04e4030402b8062037c018802b0189010650e83e507c224a450b8c37158a26f2015c02b01fa00a44c3800f00620d0c30787310da61ccc360841f0846010417082e301861b3c38c86d311ca0ebc231841f116a1574214809d01da02bc5db40318052261c25384af0956003c1a180430c1e1cc439786d30d9e186c01880bb012e2a9c299800d1096213441b841f08c616b447287190d2604841c984f302be14640ba805b031e05dc1268251012500c6444802b8052261c00783430c1e1cbc30d802b00862342015c029130e003c1a1860f0e621b4c34587330d82129c25084af095600c4062800f0686183c39886cf0da61ad406488b50056157405b40318686261c06e886f0132036407980ab01f2107c2ae81290692177460380af08ca118405a881f0b8e00c40fa85048063048c0a6813b029213443d28a7280570d0c231843d087e16b438c870514422a344a583b505c2034c018402980360072010c02f15ca00340408066803b007407b800f005600a425f804902362cb42f1813702960084227802f001a00b62e381068053007401480f700be171c2278153084e01ea015c02d00521084256801d01ee00bc05c887310aa00343fa808d0f2e2b140158c7d009a03940b3402b97ae0bec30480030636085c0158004809b00a42108ce517a500b600e80f7097e00bc006802d009a048c02c404d801e1874401827f004100b602a82fb0c02000a00ec4a50952129c07b800f005a04bc00e803d00922d140be404980f200ba00ec4a7094a00b400e8037024601d201fc05f00920434028401d894e129401681870952003c02f801d009100b625284a9094e003c01f8167009600b401e404b973202f463e8310805b129c25284a9001e00b402f403f801e1c5402f803d005b0d4c00ecbd900a201f44014013895e12b425484a30052004c0278bd7185a00fc0168ac5001a062c0878005009613cc026898d003a2132026c02100ee154c07e86090baa182c39987310dde1b3c332871907ca222406e404b927a064411c843700ed00fe39084af095a12a42518013185a013c0168cdf0721004e390804b0052128c25484af001e305401f811f16aa25441a888c7002500fe0128076805300a4251802f095212b400684af007e1c8460b802d00970ddc44588a2807f054c07d842702cd00a625780830052013c02f804b0add00a625784ad0952128c23e80830e42003423f8c2d009e338403e804d0b4600b41f78029024605040a28d19051e00fa041c4a319be11f402784a30952020c39083ee810730b402784a9095a128c257802c80fb043417d818706a501ce0078835167220b200cc02f0032087400a831d00c501ae041806280bf017c01740378a4e090401b406580c6033a02fc00d020d00de4968166803f102c01b85da801b08bc00a800f003e006c03588cf130e183c397861b0e621b3c345816100be10c406588290ea21d34021870300ca1c14006406b81be0494418405f905a0494064401f80be02c4117816105ce03dc007801500e6059423f8b2b02862714053807d00d62f1400f407d99962cb403e8009062101ce117816105ce017c058800f01aa27bc1838073140a05ac0b489790c322712039c16105ce003c00a84ad182a061c4e280a702160dc44428835026a21ca035c97914ae04c40bc817313de2f5c502405f845e0584118897306aa01aa01ac12704020bec57186f1020900ae5cb842702a615ba004c48d0842129c2398475012a064c0548009006a0574088814f0a5a01cc2658c7b0b8a069c1ea8450801302540c9808908fe02a461b84a908ea11cc253800f091a002401e80a1116215441c4805f005e058c17f802b15d606840ca40958952129c007848d0856083405f847f18aa02940688b99012a1e3a068c4d705de124c1f286e312bd02fe25484a7001e0344253847308ea31f4295803507b610ac106812d168e01bc32a80bf0996331c0d681610ab502fe25484a7001e2f643bc40a5815212a423a8473094e003c23f8c5501c202940968b99168a02fc07587b3064e05c45e284f681d701bc3c6813c814b029400740e1806a049c0a1815d022214b45cc80ea815312a4253800f186e064c052cc5512d5002661b84a7001e12a401e819318aa135c044847f091a02a405280e1000a15ac3d88157178a152c0ff800909c22f541a84009820600240e44193986e12a4253800f01a32f6440140cd819a0344495405585f601520c8c9430221020e136818b00090186041806080f701ec030408b811601820c7c1b100c1017602e806080ab0154030405780ae01820c6c25700c10146028806080b30164030401f8ad2007a01ac03500c100462b48010831715a42404105820a018203ac07500c106262b482ba830f0d74030417d835e01820bdc58300c105b6112806082cf22cc030415d83c201820adc69700c10566315806082af15a40d44155960601820a7c22900c105362f4806082930c8c030414594aa01820a1c97f00c105063fd8060827f2bc4030413d8ad2)) (q (ReplayFast.packedGroup 5 0x5e009800f002e005462887250e3e1a2c5508c0700e5005e017800f01de22dc008806500d6081c1368305000a047438e85e301b604b2009c873000f03bc003400d801a00ba005c069018600e442e40098fd201a442b400780320242000c001001e03dc0048013000e1294006800b007a005c01f8802802f054423b8101079e05ea005c0370096048c0a240078012004c00f80f70002003c25f8117002e30dc679803700fe01640b6802300f2120c1278133000a0ddc30c803b019a002c4ed80a7137627744ea8927028e10d400340178002002407b8013097e00ac0a58001003e002407b8013097e045c59585a50906222c01280c480130004014800f00120d0c01040098952129400480170006014402940178952003c00b82fb17b231f401b8026802f129425480f7001e012401e8b45002e0442010c421003e03dc0008029001e00c40c184ad130e183c39a8657005a339403780e500be059c08885c711462ed40af8ac5099605fc01982fb0042011c0714033851a1622016c00d01ee0004016844e806303dc00084bf023604b413f802b8002003c40185e3006a00fa00fc0010052007c0218003001e0d0c07b8987001a183c03187310e5e00e429e86d30c3621bc2fa81090b62164c010845f0952129422d8121004e04b400b80db0221009e013803c8043003c2278bb50296045456280c705f631f4293852b006e200c213813e803f010c00780290686261c006860f00c61cbc01c861b111217e200bc473094a11d401b81ed009604bc0be4001800200ac0148987094e128400783430086183c397861b003e005c006806300d225bc08485b1089e2ed40898421114e0a34058838b040e03a419885de803f000400f800d002d007e0148987001e0d0c307872f0c36000404b885c8003030c014800f000201a4017800d019d0006010802901be007c06b800101cd007e01080290aba003c4c384ed0e661b0400f802b0e5e2abc1a18033081204641c980df0e6a195c39886cf0d16129c25084af095609fc018403387a20f4c63e80a3106e057c0a18bc701350086014801f01be261c27687330d82157401584a7094212bc25580210b8e113c5da814b158a00cc20483d3018100ce064800f068613b439a86570e621b3c34587330d8215740608031872e0e5400780af0062061407880a701960b6412a828b059616540e78d008063003c0c0897108ae0102010c00d001e00ac250827f02c20b9c0408053014e270200fc00f0052261c27687310d1600ac25384a1095602cc019816f004209fc0078173015a129c25084af0956007c00780c90062013200fc0ad003e03d2026c015180e) (q (ReplayFast.packedGroup 3 0x237c0044007801a0192001c005000e00bc00188b701160d52001c00f000a20d419d80650036010c00180110e4a1ca4367861f110a01c42d9871b05b2117c1b4818302b60072008c53d01762212003c00d00360112002c0050172023c398868b001e0324026802f000a02e4117812a800b00bc0778091002e0bec003831d00220194035826d000a04741238084800f001c009800f002a3144392868b093d005e077802f000e02440078017051a03fc17e8015106a25144d84017805e003c0778017003222dc008806500d6081c1368305000a0474622871d0312178a00cc0070026005c43585b9010e1c943458613001d) (ReplayFast.packedGroup 1 0x1e000c05c802f001a033c002800b00020f5c0ac80b08007010c003820d001e00bc0018005130e000446b849907ae1cbc0ac861b0162))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18526 : (runProg 6 (evenMask 217) (s18526,get4 s18526 0) p18526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h91 h96 h109 h111 h112 h114 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u107 := (R u112 (R u111 (R u109 Z2428 109) 111) 112)
  have u103 := (R u112 (R u111 (R u109 Z2429 109) 111) 112)
  have u127 := (R u112 (R u111 (R u109 Z2430 109) 111) 112)
  have u79 := (R u112 (R u111 (R u109 Z2431 109) 111) 112)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s18526 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4774 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1058 117),(R Z7433 u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1976,Z3200⟩,⟨⟨(R u1 Z181 1),(R (R (R Z4900 u14 14) u78 78) u127 127),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1234 u96 96),(R Z7807 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u109 Z2339 109),Z3563⟩,⟨⟨(R u65 Z428 65),(R Z6489 u64 64),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1495 u125 125),(R Z2689 u50 50),Z3829⟩,⟨⟨(R Z730 u47 47),(R Z7008 u64 64),(R Z730 u47 47),(R Z730 u47 47)⟩,Z1734,Z2903,Z4150⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4797 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1102,Z7479,Z1102,Z1102⟩,(R u121 (R u109 Z2115 109) 121),Z3341⟩,⟨⟨Z270,(R Z5144 u103 103),Z270,Z270⟩,Z1305,(R u112 (R u111 Z2483 111) 112),Z3616⟩,⟨⟨Z493,Z6756,Z493,Z493⟩,Z1535,(R u53 Z2735 53),Z3874⟩,⟨⟨Z891,Z7176,Z891,Z891⟩,(R Z1814 u103 103),(R u57 Z2929 57),Z4305⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4822 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,(R Z7659 u64 64),Z1158,Z1158⟩,Z2160,Z3412⟩,⟨⟨Z334,(R (R Z5479 u91 91) u107 107),Z334,Z334⟩,Z1347,(R u57 (R u53 Z2518 53) 57),Z3684⟩,⟨⟨(R u4 Z557 4),(R Z6900 u64 64),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u32 Z1562 32),(R u117 Z2781 117),(R (R Z3981 u14 14) u78 78)⟩,⟨⟨(R Z967 u91 91),Z7238,(R Z967 u91 91),(R Z967 u91 91)⟩,(R u68 Z1853 68),(R u121 Z2978 121),(R (R (R Z4733 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R (R Z4858 u14 14) u78 78) u103 103) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1184 32),(R Z7747 u64 64),(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2244,Z3472⟩,⟨⟨(R u68 Z372 68),(R (R Z5813 u107 107) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u32 Z1412 32),Z2644,Z3745⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z6935,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,(R u32 Z1618 32),(R u53 Z2822 53),(R (R (R Z4016 u14 14) u78 78) u107 107)⟩,⟨⟨(R u68 Z1004 68),Z7295,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1935,Z3072,(R (R (R Z4753 u14 14) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1067 117),Z7448,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2003 u47 47),(R Z3209 u125 125)⟩,⟨⟨(R u65 Z206 65),(R Z4921 u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1248 57),(R Z7826 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2370 u14 14) u45 45) u48 48),Z3574⟩,⟨⟨Z456,(R Z6529 u64 64),Z456,Z456⟩,(R u32 Z1501 32),(R u114 Z2696 114),Z3837⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z7030 u64 64),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,Z1743,Z2909,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4802 u14 14) u78 78) u91 91) u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,(R Z7511 u64 64),Z1124,Z1124⟩,(R u121 (R u109 Z2128 109) 121),Z3355⟩,⟨⟨(R Z279 u78 78),(R (R Z5221 u91 91) u127 127),(R Z279 u78 78),(R Z279 u78 78)⟩,Z1314,(R u112 (R u111 Z2487 111) 112),Z3627⟩,⟨⟨Z512,Z6788,Z512,Z512⟩,(R (R Z1549 u78 78) u96 96),(R u117 Z2741 117),Z3879⟩,⟨⟨(R u114 Z899 114),Z7183,(R u114 Z899 114),(R u114 Z899 114)⟩,(R u4 Z1822 4),(R u121 Z2937 121),(R (R Z4358 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4838 u14 14) u78 78) u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1164,(R Z7681 u64 64),Z1164,Z1164⟩,Z2180,Z3420⟩,⟨⟨(R u4 Z341 4),Z5530,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1364,(R u114 Z2601 114),Z3692⟩,⟨⟨(R u4 Z566 4),Z6906,(R u4 Z566 4),(R u4 Z566 4)⟩,Z1571,(R u117 (R u114 Z2785 114) 117),(R (R Z3986 u14 14) u78 78)⟩,⟨⟨(R u4 Z973 4),Z7258,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u68 Z1860 68),(R u121 Z2982 121),(R (R (R Z4737 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4866 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1193 32),(R Z7765 u64 64),(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2256,Z3493⟩,⟨⟨(R u68 Z379 68),Z6005,(R u68 Z379 68),(R u68 Z379 68)⟩,(R (R (R Z1443 u91 91) u96 96) u124 124),Z2649,Z3787⟩,⟨⟨Z706,Z6941,Z706,Z706⟩,(R (R u32 Z1629 32) u64 64),Z2859,(R (R Z4035 u14 14) u78 78)⟩,⟨⟨(R u68 Z1012 68),Z7302,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z1944,(R Z3077 u64 64),(R (R Z4758 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4785 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1084,Z7455,Z1084,Z1084⟩,Z2040,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4963 u79 79) u91 91) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1271 121),(R Z7839 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u112 (R u109 Z2377 109) 112),Z3589⟩,⟨⟨(R Z466 u14 14),Z6545,(R Z466 u14 14),(R Z466 u14 14)⟩,Z1507,(R u53 Z2723 53),Z3859⟩,⟨⟨(R u65 Z840 65),(R Z7127 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1760,(R u57 Z2916 57),(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,(R Z7577 u64 64),Z1129,Z1129⟩,Z2143,Z3375⟩,⟨⟨Z296,(R Z5369 u103 103),Z296,Z296⟩,Z1326,(R u112 Z2491 112),Z3637⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z6831,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,(R u32 Z1554 32),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3883⟩,⟨⟨Z917,Z7193,Z917,Z917⟩,(R u4 Z1831 4),Z2946,Z4498⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z4846 u14 14) u78 78) u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1175,(R Z7696 u64 64),Z1175,Z1175⟩,Z2187,Z3427⟩,⟨⟨(R u4 Z351 4),(R Z5669 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u32 Z1395 32),(R u114 (R Z2608 u113 113) 114),Z3716⟩,⟨⟨(R u68 Z581 68),(R Z6916 u64 64),(R u68 Z581 68),(R u68 Z581 68)⟩,(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R u117 Z2789 117),(R (R (R Z3991 u14 14) u78 78) u91 91)⟩,⟨⟨(R u4 Z982 4),Z7266,(R u4 Z982 4),(R u4 Z982 4)⟩,Z1871,(R u57 Z3003 57),(R (R (R (R Z4742 u14 14) u78 78) u79 79) u107 107)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4874 u14 14) u78 78) u107 107),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1202 32),(R Z7790 u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R Z2268 u48 48),Z3501⟩,⟨⟨(R u1 Z392 1),Z6193,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1447,(R Z2662 u113 113),Z3800⟩,⟨⟨Z711,(R Z6970 u64 64),Z711,Z711⟩,Z1680,(R Z2883 u64 64),(R (R Z4041 u14 14) u78 78)⟩,⟨⟨Z1023,(R Z7361 u64 64),Z1023,Z1023⟩,Z1957,Z3158,(R (R (R Z4765 u14 14) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4790 u14 14) u78 78) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,Z7469,Z1093,Z1093⟩,(R u112 Z2073 112),Z3317⟩,⟨⟨(R Z249 u14 14),(R Z5135 u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,Z1291,(R u112 Z2385 112),Z3596⟩,⟨⟨(R Z488 u78 78),(R Z6565 u64 64),(R Z488 u78 78),(R Z488 u78 78)⟩,(R u32 Z1515 32),(R u53 Z2729 53),Z3864⟩,⟨⟨(R Z887 u50 50),(R Z7166 u64 64),(R Z887 u50 50),(R Z887 u50 50)⟩,Z1787,(R u57 Z2921 57),Z4297⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4815 u14 14) u78 78) u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1146,(R Z7632 u64 64),Z1146,Z1146⟩,Z2151,Z3384⟩,⟨⟨(R Z328 u79 79),(R (R Z5416 u124 124) u127 127),(R Z328 u79 79),(R Z328 u79 79)⟩,Z1337,(R u112 Z2497 112),Z3647⟩,⟨⟨(R u4 Z548 4),(R Z6868 u64 64),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u32 Z1558 32),(R u53 Z2757 53),(R (R (R Z3973 u14 14) u78 78) u79 79)⟩,⟨⟨Z941,Z7198,Z941,Z941⟩,(R u4 Z1837 4),(R u57 Z2952 57),(R Z4578 u124 124)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R (R Z4850 u14 14) u78 78) u103 103) u107 107),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1179,(R Z7711 u64 64),Z1179,Z1179⟩,(R Z2210 u47 47),Z3467⟩,⟨⟨(R u68 Z365 68),(R (R Z5723 u103 103) u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u32 Z1401 32),Z2613,Z3727⟩,⟨⟨(R u68 Z589 68),Z6923,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u32 Z1608 32),(R u53 Z2818 53),(R (R Z4004 u14 14) u78 78)⟩,⟨⟨(R u4 Z989 4),(R Z7282 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u117 (R u109 Z1914 109) 117),(R u57 Z3013 57),(R (R (R Z4749 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4896 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1224,Z7797,Z1224,Z1224⟩,(R u111 (R u109 Z2322 109) 111),Z3531⟩,⟨⟨(R u65 Z421 65),Z6409,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1471,Z2674,Z3823⟩,⟨⟨Z719,(R Z6991 u64 64),Z719,Z719⟩,(R u65 Z1698 65),Z2896,(R (R (R Z4046 u14 14) u78 78) u127 127)⟩,⟨⟨(R u53 Z1041 53),(R Z7391 u64 64),(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z1968,(R Z3182 u64 64),(R (R (R Z4769 u14 14) u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4775 u14 14) u78 78) u107 107),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1059 117),Z7435,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z1984,(R Z3205 u125 125)⟩,⟨⟨(R u1 Z182 1),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1235,(R Z7811 u64 64),Z1235,Z1235⟩,(R (R u109 Z2346 109) u125 125),Z3564⟩,⟨⟨(R u65 Z430 65),(R Z6491 u64 64),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1498 u125 125),(R Z2690 u50 50),Z3830⟩,⟨⟨Z758,(R Z7015 u64 64),Z758,Z758⟩,(R Z1735 u50 50),Z2906,Z4170⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4798 u14 14) u78 78) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R Z7482 u64 64),Z1108,Z1108⟩,(R u121 Z2117 121),Z3351⟩,⟨⟨(R Z275 u78 78),(R Z5161 u107 107),(R Z275 u78 78),(R Z275 u78 78)⟩,Z1310,(R u112 (R u111 Z2484 111) 112),Z3617⟩,⟨⟨Z500,Z6758,Z500,Z500⟩,Z1544,(R u53 Z2736 53),Z3875⟩,⟨⟨(R u114 Z894 114),Z7177,(R u114 Z894 114),(R u114 Z894 114)⟩,(R Z1815 u107 107),(R u121 Z2930 121),(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1160,(R Z7666 u64 64),Z1160,Z1160⟩,Z2166,Z3413⟩,⟨⟨(R u4 Z335 4),(R (R Z5505 u91 91) u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1349,(R u57 (R u53 Z2524 53) 57),Z3686⟩,⟨⟨(R u4 Z561 4),Z6901,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u32 Z1563 32),(R u117 Z2782 117),(R (R Z3982 u14 14) u78 78)⟩,⟨⟨(R Z968 u91 91),Z7239,(R Z968 u91 91),(R Z968 u91 91)⟩,(R u68 Z1854 68),(R u121 Z2979 121),(R (R (R Z4734 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4859 u14 14) u78 78) u107 107),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1187 32),(R Z7753 u64 64),(R u32 Z1187 32),(R u32 Z1187 32)⟩,Z2245,Z3475⟩,⟨⟨(R u68 Z373 68),(R Z5866 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u32 Z1413 32),Z2645,Z3746⟩,⟨⟨(R u109 Z644 109),Z6937,(R u109 Z644 109),(R u109 Z644 109)⟩,(R u32 Z1620 32),(R u117 Z2833 117),(R (R Z4032 u14 14) u78 78)⟩,⟨⟨(R u68 Z1006 68),Z7296,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z1937,(R Z3073 u64 64),(R (R Z4754 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4782 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1069 117),Z7451,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2030,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u65 Z207 65),(R (R Z4936 u79 79) u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1250 57),(R Z7829 u64 64),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R Z2374 u14 14) u48 48),Z3575⟩,⟨⟨(R Z461 u14 14),Z6533,(R Z461 u14 14),(R Z461 u14 14)⟩,(R u32 Z1502 32),(R Z2717 u124 124),Z3841⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z7033 u64 64),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,(R u114 Z1746 114),Z2910,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,Z7514,Z1125,Z1125⟩,Z2136,Z3357⟩,⟨⟨(R Z280 u78 78),Z5256,(R Z280 u78 78),(R Z280 u78 78)⟩,Z1316,(R u112 (R u111 Z2488 111) 112),Z3632⟩,⟨⟨Z514,(R Z6792 u64 64),Z514,Z514⟩,(R (R Z1550 u78 78) u96 96),(R u117 Z2744 117),Z3880⟩,⟨⟨(R u114 Z903 114),(R Z7187 u64 64),(R u114 Z903 114),(R u114 Z903 114)⟩,(R u4 Z1825 4),(R u121 Z2938 121),(R Z4361 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4839 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1165,(R Z7684 u64 64),Z1165,Z1165⟩,Z2183,Z3422⟩,⟨⟨(R u4 Z345 4),(R Z5557 u107 107),(R u4 Z345 4),(R u4 Z345 4)⟩,Z1366,(R u114 Z2602 114),Z3696⟩,⟨⟨(R u68 Z574 68),Z6908,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1572,(R u117 (R u114 Z2786 114) 117),(R (R Z3988 u14 14) u78 78)⟩,⟨⟨(R u4 Z976 4),Z7259,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u68 Z1862 68),(R u57 Z3000 57),(R (R (R Z4739 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4867 u14 14) u78 78) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1196 32),(R Z7768 u64 64),(R u32 Z1196 32),(R u32 Z1196 32)⟩,Z2258,Z3495⟩,⟨⟨Z384,(R Z6025 u64 64),Z384,Z384⟩,(R (R Z1444 u91 91) u124 124),Z2659,Z3789⟩,⟨⟨Z707,(R Z6945 u64 64),Z707,Z707⟩,(R (R u32 Z1630 32) u64 64),Z2878,(R (R Z4036 u14 14) u78 78)⟩,⟨⟨(R u68 Z1013 68),(R Z7306 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z1945,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4759 u14 14) u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4787 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1087,Z7456,Z1087,Z1087⟩,(R Z2052 u48 48),(R Z3237 u47 47)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4965 u79 79) u91 91) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1279 121),(R Z7845 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u109 Z2379 109),Z3591⟩,⟨⟨Z476,Z6549,Z476,Z476⟩,Z1509,(R u53 Z2724 53),Z3860⟩,⟨⟨(R u65 Z849 65),(R Z7136 u64 64),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1765,(R u57 Z2917 57),(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1134,(R Z7587 u64 64),Z1134,Z1134⟩,Z2145,Z3376⟩,⟨⟨Z301,(R Z5381 u127 127),Z301,Z301⟩,Z1328,(R u112 Z2492 112),Z3639⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R Z6838 u64 64),(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,(R u32 Z1555 32),Z2753,Z3884⟩,⟨⟨Z935,Z7195,Z935,Z935⟩,(R u4 Z1833 4),(R u57 Z2947 57),(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4847 u14 14) u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1176,Z7699,Z1176,Z1176⟩,Z2188,Z3441⟩,⟨⟨(R u4 Z352 4),(R Z5705 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,Z1396,(R u114 (R Z2609 u113 113) 114),Z3719⟩,⟨⟨(R u68 Z583 68),Z6917,(R u68 Z583 68),(R u68 Z583 68)⟩,(R (R (R Z1603 u79 79) u96 96) u127 127),(R u53 Z2808 53),(R (R (R Z3992 u14 14) u78 78) u91 91)⟩,⟨⟨(R u4 Z984 4),Z7268,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u53 Z1874 53),(R u57 Z3010 57),(R (R (R Z4746 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R (R Z4875 u14 14) u78 78) u107 107) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1205,Z7792,Z1205,Z1205⟩,(R u112 Z2279 112),Z3503⟩,⟨⟨(R u1 Z398 1),Z6253,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1464,Z2666,Z3801⟩,⟨⟨Z713,Z6973,Z713,Z713⟩,(R u65 Z1689 65),Z2890,(R (R Z4042 u14 14) u78 78)⟩,⟨⟨(R u53 Z1027 53),Z7365,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z1963,(R Z3179 u64 64),(R (R Z4766 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4794 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1097,Z7470,Z1097,Z1097⟩,(R u112 Z2076 112),Z3331⟩,⟨⟨(R Z250 u14 14),Z5136,(R Z250 u14 14),(R Z250 u14 14)⟩,Z1296,(R u112 Z2386 112),Z3613⟩,⟨⟨Z490,(R Z6567 u64 64),Z490,Z490⟩,Z1518,(R u53 Z2731 53),Z3866⟩,⟨⟨(R Z888 u50 50),(R Z7169 u64 64),(R Z888 u50 50),(R Z888 u50 50)⟩,Z1788,(R u57 Z2922 57),Z4298⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4816 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1153,Z7635,Z1153,Z1153⟩,Z2154,Z3385⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z5417 u127 127),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,Z1338,(R u112 Z2498 112),Z3651⟩,⟨⟨(R u4 Z551 4),(R Z6873 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u32 Z1559 32),(R u53 Z2761 53),(R (R (R Z3975 u14 14) u78 78) u79 79)⟩,⟨⟨Z956,(R Z7201 u64 64),Z956,Z956⟩,(R u4 Z1838 4),(R u57 Z2953 57),(R Z4579 u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4855 u14 14) u78 78) u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1180,(R Z7722 u64 64),Z1180,Z1180⟩,(R Z2212 u47 47),Z3469⟩,⟨⟨(R u68 Z366 68),(R (R Z5750 u103 103) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1403,Z2634,Z3729⟩,⟨⟨(R u68 Z590 68),Z6925,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u32 Z1611 32),(R u53 Z2819 53),(R (R (R Z4008 u14 14) u78 78) u103 103)⟩,⟨⟨(R u4 Z990 4),(R Z7286 u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u117 (R u109 Z1917 109) 117),(R u57 Z3014 57),(R (R (R (R Z4750 u14 14) u78 78) u79 79) u127 127)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4897 u14 14) u78 78) u127 127),Z175,Z175⟩,⟨(R Z1229 u96 96),Z7801,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u111 (R u109 Z2325 109) 111),Z3540⟩,⟨⟨(R u65 Z422 65),Z6449,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1476,Z2675,Z3826⟩,⟨⟨Z722,(R Z7000 u64 64),Z722,Z722⟩,(R u65 Z1700 65),Z2897,(R (R (R Z4048 u14 14) u78 78) u127 127)⟩,⟨⟨(R u53 Z1043 53),(R Z7394 u64 64),(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z1971,(R Z3184 u64 64),(R (R Z4770 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4779 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1062 117),(R Z7443 u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z1998 u47 47),(R Z3206 u125 125)⟩,⟨⟨(R u1 Z186 1),(R (R (R (R Z4902 u14 14) u78 78) u124 124) u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1239 57),(R Z7814 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2348,Z3566⟩,⟨⟨(R u65 Z431 65),Z6493,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1499 u125 125),Z2691,Z3833⟩,⟨⟨(R u32 Z764 32),(R Z7021 u64 64),(R u32 Z764 32),(R u32 Z764 32)⟩,(R Z1736 u50 50),Z2907,Z4173⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z7485 u64 64),Z1114,Z1114⟩,(R u121 Z2119 121),Z3352⟩,⟨⟨(R Z276 u78 78),(R (R Z5164 u107 107) u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,Z1311,(R u112 (R u111 Z2485 111) 112),Z3619⟩,⟨⟨Z505,Z6760,Z505,Z505⟩,(R (R Z1547 u78 78) u96 96),(R u117 Z2737 117),Z3876⟩,⟨⟨Z895,Z7179,Z895,Z895⟩,(R (R Z1816 u103 103) u107 107),(R u121 Z2933 121),(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4824 u14 14) u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,(R Z7672 u64 64),Z1161,Z1161⟩,Z2177,Z3417⟩,⟨⟨(R u4 Z339 4),(R (R Z5506 u91 91) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1358,(R u57 (R u53 Z2525 53) 57),Z3690⟩,⟨⟨(R u4 Z563 4),Z6902,(R u4 Z563 4),(R u4 Z563 4)⟩,Z1566,(R u117 Z2783 117),(R (R Z3983 u14 14) u78 78)⟩,⟨⟨(R Z969 u91 91),(R Z7247 u64 64),(R Z969 u91 91),(R Z969 u91 91)⟩,(R u68 Z1857 68),(R u121 (R u114 Z2980 114) 121),(R (R (R Z4735 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4864 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1190 32),(R Z7758 u64 64),(R u32 Z1190 32),(R u32 Z1190 32)⟩,Z2246,Z3488⟩,⟨⟨(R u68 Z377 68),(R (R Z5870 u124 124) u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1418,Z2646,Z3756⟩,⟨⟨(R u109 Z645 109),Z6939,(R u109 Z645 109),(R u109 Z645 109)⟩,(R u32 Z1623 32),(R u117 Z2836 117),(R (R Z4033 u14 14) u78 78)⟩,⟨⟨(R u68 Z1008 68),Z7298,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z1939,(R Z3074 u64 64),(R (R Z4756 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4783 u14 14) u78 78) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,(R Z7452 u64 64),Z1076,Z1076⟩,Z2033,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z208 65),(R (R Z4937 u79 79) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1268 121),Z7833,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u112 (R u109 Z2375 109) 112),Z3579⟩,⟨⟨(R Z462 u14 14),Z6537,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u32 Z1504 32),(R u53 Z2721 53),Z3854⟩,⟨⟨(R u1 Z814 1),(R Z7036 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u114 Z1752 114),Z2911,Z4206⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z4804 u14 14) u78 78) u91 91) u107 107),Z35,Z35⟩,⟨Z1126,(R Z7521 u64 64),Z1126,Z1126⟩,Z2137,Z3359⟩,⟨⟨Z281,(R Z5325 u91 91),Z281,Z281⟩,Z1317,(R u112 (R u111 Z2489 111) 112),Z3633⟩,⟨⟨Z515,(R Z6805 u64 64),Z515,Z515⟩,(R (R Z1552 u78 78) u96 96),(R u117 Z2745 117),Z3881⟩,⟨⟨(R u114 Z908 114),Z7190,(R u114 Z908 114),(R u114 Z908 114)⟩,(R u4 Z1827 4),(R u121 Z2944 121),(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4840 u14 14) u78 78) u107 107),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1169,(R Z7687 u64 64),Z1169,Z1169⟩,Z2184,Z3424⟩,⟨⟨(R u4 Z346 4),(R Z5583 u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1367,(R u114 Z2606 114),Z3708⟩,⟨⟨(R u68 Z577 68),Z6910,(R u68 Z577 68),(R u68 Z577 68)⟩,Z1573,(R u117 Z2787 117),(R (R (R Z3989 u14 14) u78 78) u91 91)⟩,⟨⟨(R u4 Z978 4),Z7260,(R u4 Z978 4),(R u4 Z978 4)⟩,(R u68 Z1863 68),(R u57 Z3001 57),(R (R (R (R Z4740 u14 14) u78 78) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4872 u14 14) u78 78) u107 107),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1197 32),(R Z7781 u64 64),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R Z2264 u48 48),Z3498⟩,⟨⟨Z387,Z6061,Z387,Z387⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z2660 u113 113),Z3797⟩,⟨⟨Z708,(R Z6958 u64 64),Z708,Z708⟩,Z1659,(R Z2880 u64 64),(R (R (R Z4039 u14 14) u78 78) u124 124)⟩,⟨⟨(R u68 Z1015 68),(R Z7342 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z1947,(R u57 (R u53 Z3116 53) 57),(R (R Z4763 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4788 u14 14) u78 78) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R Z7460 u64 64),Z1088,Z1088⟩,(R Z2056 u48 48),(R u112 Z3304 112)⟩,⟨⟨(R u65 Z219 65),(R (R Z5053 u79 79) u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),(R Z7848 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u109 Z2380 109),Z3593⟩,⟨⟨Z482,Z6553,Z482,Z482⟩,(R u32 Z1511 32),(R u53 Z2725 53),Z3861⟩,⟨⟨(R Z859 u113 113),(R Z7151 u64 64),(R Z859 u113 113),(R Z859 u113 113)⟩,Z1770,(R u57 Z2918 57),Z4258⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R (R Z4812 u14 14) u78 78) u91 91) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,(R Z7596 u64 64),Z1135,Z1135⟩,Z2147,Z3380⟩,⟨⟨Z302,(R Z5414 u127 127),Z302,Z302⟩,Z1335,(R u112 Z2493 112),Z3641⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R Z6847 u64 64),(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,(R u32 Z1556 32),(R u53 Z2755 53),Z3885⟩,⟨⟨Z938,Z7196,Z938,Z938⟩,(R u4 Z1834 4),(R u57 Z2949 57),Z4570⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4848 u14 14) u78 78) u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1177,Z7701,Z1177,Z1177⟩,Z2193,Z3445⟩,⟨⟨(R u4 Z353 4),(R Z5707 u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1398,(R u114 (R Z2610 u113 113) 114),Z3725⟩,⟨⟨(R u68 Z586 68),Z6920,(R u68 Z586 68),(R u68 Z586 68)⟩,(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R u53 Z2809 53),(R (R Z3996 u14 14) u78 78)⟩,⟨⟨(R u4 Z986 4),(R Z7271 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u117 Z1903 117),(R u57 Z3011 57),(R (R (R Z4747 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4894 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1212,(R Z7793 u64 64),Z1212,Z1212⟩,(R u112 Z2281 112),Z3505⟩,⟨⟨(R u65 Z415 65),Z6309,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1469,Z2671,Z3806⟩,⟨⟨Z716,(R Z6981 u64 64),Z716,Z716⟩,(R u65 Z1692 65),Z2892,(R (R Z4044 u14 14) u78 78)⟩,⟨⟨(R u53 Z1032 53),(R Z7369 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z1965,(R Z3180 u64 64),(R (R (R Z4767 u14 14) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4795 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,Z7474,Z1098,Z1098⟩,Z2083,Z3337⟩,⟨⟨(R Z254 u14 14),(R Z5137 u127 127),(R Z254 u14 14),(R Z254 u14 14)⟩,Z1300,(R u112 (R u111 Z2481 111) 112),Z3614⟩,⟨⟨(R Z491 u78 78),(R Z6685 u64 64),(R Z491 u78 78),(R Z491 u78 78)⟩,Z1531,(R u53 Z2732 53),Z3868⟩,⟨⟨(R Z889 u50 50),(R Z7172 u64 64),(R Z889 u50 50),(R Z889 u50 50)⟩,Z1789,(R u57 Z2927 57),(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4817 u14 14) u78 78) u107 107),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1156,(R Z7642 u64 64),Z1156,Z1156⟩,Z2157,Z3386⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z5452 u91 91),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,Z1339,(R u112 Z2499 112),Z3675⟩,⟨⟨(R u4 Z554 4),(R Z6877 u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u32 Z1560 32),(R u53 Z2762 53),(R (R (R Z3976 u14 14) u78 78) u79 79)⟩,⟨⟨(R Z964 u91 91),Z7229,(R Z964 u91 91),(R Z964 u91 91)⟩,(R u68 Z1848 68),(R u57 Z2956 57),(R Z4721 u124 124)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R (R Z4856 u14 14) u78 78) u103 103) u124 124),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1181,Z7736,Z1181,Z1181⟩,(R Z2215 u47 47),Z3470⟩,⟨⟨(R u68 Z367 68),(R Z5786 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u32 Z1407 32),Z2635,Z3730⟩,⟨⟨(R u68 Z592 68),(R Z6931 u64 64),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u32 Z1612 32),(R u53 Z2820 53),(R (R Z4010 u14 14) u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z7289 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,Z1924,(R u57 Z3015 57),(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4898 u14 14) u78 78) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1230 u96 96),(R Z7802 u64 64),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u111 (R u109 Z2334 109) 111),Z3548⟩,⟨⟨(R u65 Z424 65),Z6451,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1479,Z2683,Z3827⟩,⟨⟨(R Z728 u47 47),Z7003,(R Z728 u47 47),(R Z728 u47 47)⟩,(R Z1706 u113 113),Z2898,(R Z4130 u91 91)⟩,⟨⟨(R u117 Z1053 117),(R Z7397 u64 64),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z1972,Z3197,(R (R Z4772 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4780 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1064 117),Z7444,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2001 u47 47),(R Z3207 u125 125)⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4903 u14 14) u78 78) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),Z7821,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2365,Z3570⟩,⟨⟨Z440,Z6517,Z440,Z440⟩,Z1500,(R u114 Z2693 114),Z3835⟩,⟨⟨(R u32 Z766 32),(R Z7026 u64 64),(R u32 Z766 32),(R u32 Z766 32)⟩,(R Z1738 u50 50),Z2908,Z4174⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,(R Z7488 u64 64),Z1119,Z1119⟩,(R u121 (R u109 Z2126 109) 121),Z3353⟩,⟨⟨Z277,(R Z5189 u127 127),Z277,Z277⟩,Z1312,(R u112 (R u111 Z2486 111) 112),Z3620⟩,⟨⟨Z506,(R Z6763 u64 64),Z506,Z506⟩,(R Z1548 u96 96),(R u117 Z2740 117),Z3877⟩,⟨⟨(R u114 Z897 114),Z7181,(R u114 Z897 114),(R u114 Z897 114)⟩,Z1818,(R u121 Z2934 121),(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4825 u14 14) u78 78) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1163,(R Z7677 u64 64),Z1163,Z1163⟩,Z2178,Z3418⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5507 u91 91) u124 124) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1363,(R u114 Z2598 114),Z3691⟩,⟨⟨(R u4 Z564 4),Z6905,(R u4 Z564 4),(R u4 Z564 4)⟩,Z1568,(R u117 (R u114 Z2784 114) 117),(R (R Z3985 u14 14) u78 78)⟩,⟨⟨Z970,(R Z7256 u64 64),Z970,Z970⟩,(R u68 Z1859 68),(R u121 (R u114 Z2981 114) 121),(R (R (R (R Z4736 u14 14) u78 78) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4865 u14 14) u78 78) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1191 32),(R Z7762 u64 64),(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2250,Z3489⟩,⟨⟨(R u68 Z378 68),Z5989,(R u68 Z378 68),(R u68 Z378 68)⟩,(R (R (R Z1442 u91 91) u96 96) u124 124),Z2648,Z3763⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6940,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R (R u32 Z1628 32) u64 64),(R u117 Z2845 117),(R (R Z4034 u14 14) u78 78)⟩,⟨⟨(R u68 Z1010 68),Z7300,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z1942,(R Z3075 u64 64),(R (R (R Z4757 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1078,Z7454,Z1078,Z1078⟩,Z2034,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u65 Z212 65),(R (R Z4949 u79 79) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),(R Z7836 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u112 (R u109 Z2376 109) 112),Z3585⟩,⟨⟨Z464,Z6541,Z464,Z464⟩,Z1505,(R u53 Z2722 53),Z3858⟩,⟨⟨(R u1 Z825 1),(R Z7117 u64 64),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u114 Z1755 114),(R u57 Z2914 57),Z4214⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1127,(R Z7530 u64 64),Z1127,Z1127⟩,Z2140,Z3373⟩,⟨⟨Z290,(R (R Z5326 u91 91) u127 127),Z290,Z290⟩,Z1322,(R u112 (R u111 Z2490 111) 112),Z3635⟩,⟨⟨Z517,(R Z6828 u64 64),Z517,Z517⟩,Z1553,(R u117 Z2751 117),Z3882⟩,⟨⟨Z911,Z7191,Z911,Z911⟩,(R u4 Z1828 4),(R (R u121 (R Z2945 u113 113) 121) u125 125),Z4474⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4845 u14 14) u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1172,Z7688,Z1172,Z1172⟩,Z2185,Z3425⟩,⟨⟨(R u4 Z347 4),(R Z5586 u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,Z1394,(R u114 (R Z2607 u113 113) 114),Z3710⟩,⟨⟨(R u68 Z580 68),Z6911,(R u68 Z580 68),(R u68 Z580 68)⟩,(R (R (R Z1601 u91 91) u96 96) u127 127),(R u117 Z2788 117),(R (R (R Z3990 u14 14) u78 78) u91 91)⟩,⟨⟨(R u4 Z980 4),(R Z7264 u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u68 Z1864 68),(R u57 Z3002 57),(R (R (R Z4741 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R (R Z4873 u14 14) u78 78) u107 107) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1200 32),(R Z7786 u64 64),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R Z2267 u48 48),Z3500⟩,⟨⟨(R u1 Z389 1),Z6129,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1446 u96 96) u124 124),(R Z2661 u113 113),Z3799⟩,⟨⟨Z710,Z6962,Z710,Z710⟩,(R u1 Z1663 1),(R Z2881 u64 64),(R (R (R Z4040 u14 14) u78 78) u124 124)⟩,⟨⟨(R u68 Z1016 68),(R Z7352 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z1954,(R u57 (R u53 Z3123 53) 57),(R (R Z4764 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4789 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1090,Z7463,Z1090,Z1090⟩,(R u112 Z2070 112),(R (R (R Z3312 u96 96) u124 124) u127 127)⟩,⟨⟨Z228,Z5074,Z228,Z228⟩,⟨Z1288,(R Z7851 u64 64),Z1288,Z1288⟩,(R u109 Z2382 109),Z3594⟩,⟨⟨(R Z487 u78 78),Z6561,(R Z487 u78 78),(R Z487 u78 78)⟩,(R u32 Z1513 32),(R u53 Z2726 53),Z3862⟩,⟨⟨Z864,(R Z7162 u64 64),Z864,Z864⟩,Z1782,(R u57 Z2920 57),Z4274⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4814 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1137,(R Z7604 u64 64),Z1137,Z1137⟩,Z2149,Z3382⟩,⟨⟨Z303,(R Z5415 u124 124),Z303,Z303⟩,Z1336,(R u112 Z2495 112),Z3642⟩,⟨⟨Z546,(R Z6862 u64 64),Z546,Z546⟩,(R u32 Z1557 32),(R u53 Z2756 53),Z3886⟩,⟨⟨Z940,Z7197,Z940,Z940⟩,(R u4 Z1836 4),(R u57 Z2950 57),Z4574⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4849 u14 14) u78 78) u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1178,(R Z7704 u64 64),Z1178,Z1178⟩,Z2198,Z3465⟩,⟨⟨(R u68 Z361 68),(R (R Z5721 u103 103) u107 107),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u32 Z1400 32),(R u114 (R Z2611 u113 113) 114),Z3726⟩,⟨⟨(R u68 Z587 68),Z6921,(R u68 Z587 68),(R u68 Z587 68)⟩,(R u32 Z1607 32),(R u53 Z2817 53),(R (R Z4002 u14 14) u78 78)⟩,⟨⟨(R u4 Z987 4),Z7279,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u117 (R u109 Z1905 109) 117),(R u57 Z3012 57),(R (R (R (R Z4748 u14 14) u78 78) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1221,(R Z7796 u64 64),Z1221,Z1221⟩,(R (R Z2292 u107 107) u124 124),Z3527⟩,⟨⟨(R u65 Z418 65),Z6361,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1470,Z2672,Z3808⟩,⟨⟨Z717,Z6983,Z717,Z717⟩,(R u65 Z1694 65),Z2895,(R (R (R Z4045 u14 14) u78 78) u127 127)⟩,⟨⟨(R u53 Z1038 53),(R Z7387 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z1966,(R Z3181 u64 64),(R (R Z4768 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1100,(R Z7478 u64 64),Z1100,Z1100⟩,(R u57 Z2086 57),Z3339⟩,⟨⟨Z264,(R (R Z5139 u103 103) u107 107),Z264,Z264⟩,Z1302,(R u112 (R u111 Z2482 111) 112),Z3615⟩,⟨⟨(R Z492 u78 78),(R Z6730 u64 64),(R Z492 u78 78),(R Z492 u78 78)⟩,Z1533,(R u53 Z2734 53),Z3873⟩,⟨⟨(R Z890 u50 50),Z7173,(R Z890 u50 50),(R Z890 u50 50)⟩,(R (R Z1813 u103 103) u107 107),(R u57 Z2928 57),(R Z4303 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4821 u14 14) u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1157,(R Z7651 u64 64),Z1157,Z1157⟩,Z2159,Z3388⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z5462 u91 91) u103 103),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,Z1340,(R u112 Z2506 112),Z3683⟩,⟨⟨(R u4 Z555 4),(R Z6880 u64 64),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u32 Z1561 32),(R u117 (R u114 Z2780 114) 117),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨Z966,(R Z7237 u64 64),Z966,Z966⟩,(R u68 Z1851 68),(R u121 (R u114 Z2977 114) 121),(R Z4723 u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4857 u14 14) u78 78) u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1182,(R Z7740 u64 64),Z1182,Z1182⟩,Z2242,Z3471⟩,⟨⟨(R u68 Z371 68),(R (R Z5787 u124 124) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,Z1409,Z2639,Z3732⟩,⟨⟨Z599,Z6934,Z599,Z599⟩,(R u32 Z1617 32),(R u53 Z2821 53),(R (R Z4012 u14 14) u78 78)⟩,⟨⟨(R u68 Z1002 68),(R Z7292 u64 64),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1928,(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127),(R (R Z4752 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4899 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1232 u96 96),Z7806,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u111 (R u109 Z2336 109) 111),Z3550⟩,⟨⟨(R u65 Z427 65),Z6453,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1487,Z2684,Z3828⟩,⟨⟨(R Z729 u47 47),Z7004,(R Z729 u47 47),(R Z729 u47 47)⟩,Z1712,Z2901,Z4142⟩,⟨⟨(R u117 Z1056 117),Z7425,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1974,Z3199,(R (R (R Z4773 u14 14) u78 78) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18526 ok18526)
